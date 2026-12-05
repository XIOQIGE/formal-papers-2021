module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Preliminaries on Doubling and Ahlfors Regular Metric Measure Spaces

This module formalizes the first part of Section 2 of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`), developing open-ball doubling metric measures, quantitative doubling and
reverse doubling estimates, and open-ball Ahlfors $Q$-regularity bridges in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2108_07209.IsOpenBallDoublingWith`,
  `Papers.arxiv_2108_07209.IsOpenBallDoubling`: open-ball global doubling metric measures,
  bridges to `MeasureTheory.IsDoublingMeasureWith` and
  `MeasureTheory.IsDoublingMetricMeasureWith`, topological/measure-theoretic consequences, and
  instantiations on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2108_07209.IsQuantDoublingWith`,
  `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.isQuantDoublingWith`: quantitative relative
  open-ball doubling $\mu(B(y, r)) / \mu(B(x, R)) \ge c_Q (r / R)^Q$ for $Q \ge \log_2 c_D$.
* `Papers.arxiv_2108_07209.IsReverseDoublingDecayWith`,
  `Papers.arxiv_2108_07209.IsReverseDoubling`,
  `Papers.arxiv_2108_07209.IsQuantReverseDoublingWith`,
  `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.isReverseDoublingDecayWith`,
  `Papers.arxiv_2108_07209.IsReverseDoublingDecayWith.isQuantReverseDoublingWith`: reverse
  doubling decay below $\mathrm{diam}(X) / 2$, derivation on connected doubling spaces, and
  iteration to quantitative reverse doubling below $2\,\mathrm{diam}(X)$ via `Metric.ediam
  Set.univ`.
* `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith`: open-ball Ahlfors $Q$-regularity,
  bridges to `MeasureTheory.IsAhlforsRegularWith`, derivation of doubling, reverse doubling, and
  exponent-$Q$ quantitative bounds on nontrivial metric spaces, and Euclidean volume instantiation.

## Source correspondence

* `main.tex`, Section 2 (`\label{s.preli}`, lines 518–637):
  * Standing assumptions and `\eqref{e.doubling}` (lines 553–574):
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith`,
    `Papers.arxiv_2108_07209.IsOpenBallDoubling`.
  * Quantitative doubling `\eqref{e.doubling_quant}` (lines 575–584):
    `Papers.arxiv_2108_07209.IsQuantDoublingWith`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.isQuantDoublingWith`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.exists_gt_mul_isQuantDoublingWith`.
  * Reverse doubling `\eqref{e.rev_dbl_decay}` and `\eqref{e.reverse_doubling}` (lines 586–609):
    `Papers.arxiv_2108_07209.IsReverseDoublingDecayWith`,
    `Papers.arxiv_2108_07209.IsReverseDoubling`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.isReverseDoublingDecayWith`,
    `Papers.arxiv_2108_07209.IsQuantReverseDoublingWith`,
    `Papers.arxiv_2108_07209.IsReverseDoublingDecayWith.isQuantReverseDoublingWith`.
  * Ahlfors $Q$-regularity remarks (lines 610–618):
    `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith`,
    `Papers.arxiv_2108_07209.IsAhlforsRegularWith.isOpenBallAhlforsRegularWith`,
    `Papers.arxiv_2108_07209.IsAhlforsRegularWith.isOpenBallDoubling`,
    `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith.isReverseDoubling`,
    `Papers.arxiv_2108_07209.IsAhlforsRegularWith.isQuantDoublingWith`,
    `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith.isQuantReverseDoublingWith`,
    `Papers.arxiv_2108_07209.isOpenBallAhlforsRegularWith_volume_euclideanSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 1. Open-Ball Doubling Metric Measures -/

section OpenBallDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *open-ball doubling with constant `c_D`* if
`1 ≤ c_D` and every open ball `Metric.ball x r` (`0 < r`) has strictly positive finite measure and
satisfies `μ (Metric.ball x (2 * r)) ≤ c_D * μ (Metric.ball x r)`. -/
def IsOpenBallDoublingWith (c_D : ℝ≥0) (μ : Measure X) : Prop :=
  1 ≤ c_D ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞ ∧
    μ (Metric.ball x (2 * r)) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x r)

theorem isOpenBallDoublingWith_def (c_D : ℝ≥0) (μ : Measure X) :
    IsOpenBallDoublingWith c_D μ = (1 ≤ c_D ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞ ∧
      μ (Metric.ball x (2 * r)) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x r)) := rfl
@[grind =]
theorem isOpenBallDoublingWith_iff {c_D : ℝ≥0} {μ : Measure X} :
    IsOpenBallDoublingWith c_D μ ↔ 1 ≤ c_D ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞ ∧
      μ (Metric.ball x (2 * r)) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x r) := Iff.rfl

/-- Typeclass asserting that `μ` is open-ball doubling for some constant `c_D : ℝ≥0`. -/
class IsOpenBallDoubling (μ : Measure X) : Prop where
  /-- Existence of an open-ball doubling constant `c_D : ℝ≥0` for `μ`. -/
  exists_isOpenBallDoublingWith : ∃ c_D : ℝ≥0, IsOpenBallDoublingWith c_D μ

@[grind =]
theorem isOpenBallDoubling_iff {μ : Measure X} :
    IsOpenBallDoubling μ ↔ ∃ c_D : ℝ≥0, IsOpenBallDoublingWith c_D μ :=
  ⟨fun h ↦ h.exists_isOpenBallDoublingWith, fun h ↦ ⟨h⟩⟩
/-- Chosen open-ball doubling constant of `[IsOpenBallDoubling μ]`. -/
noncomputable def openBallDoublingConstant (μ : Measure X) [IsOpenBallDoubling μ] : ℝ≥0 :=
  (IsOpenBallDoubling.exists_isOpenBallDoublingWith (μ := μ)).choose
theorem isOpenBallDoublingWith_openBallDoublingConstant (μ : Measure X) [IsOpenBallDoubling μ] :
    IsOpenBallDoublingWith (openBallDoublingConstant μ) μ :=
  (IsOpenBallDoubling.exists_isOpenBallDoublingWith (μ := μ)).choose_spec

namespace IsOpenBallDoublingWith
variable {c_D c₁ c₂ : ℝ≥0} {μ : Measure X}
theorem isOpenBallDoubling (h : IsOpenBallDoublingWith c_D μ) : IsOpenBallDoubling μ := ⟨⟨c_D, h⟩⟩
theorem one_le (h : IsOpenBallDoublingWith c_D μ) : 1 ≤ c_D := h.1
theorem pos (h : IsOpenBallDoublingWith c_D μ) : 0 < c_D := zero_lt_one.trans_le h.1
theorem measure_ball_pos (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball x r) := (h.2 x hr).1
theorem measure_ball_lt_top (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) < ∞ := (h.2 x hr).2.1
theorem measure_ball_ne_zero (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≠ 0 := (h.measure_ball_pos x hr).ne'
theorem measure_ball_ne_top (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≠ ∞ := (h.measure_ball_lt_top x hr).ne
theorem measure_ball_two_mul_le (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x (2 * r)) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x r) := (h.2 x hr).2.2
theorem mono (h : IsOpenBallDoublingWith c₁ μ) (hc : c₁ ≤ c₂) : IsOpenBallDoublingWith c₂ μ :=
  ⟨h.1.trans hc, fun x {_} hr ↦ ⟨h.measure_ball_pos x hr, h.measure_ball_lt_top x hr,
    (h.measure_ball_two_mul_le x hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hc) _)⟩⟩

/-- Dyadic iteration: `μ (ball x (2 ^ k * r)) ≤ c_D ^ k * μ (ball x r)` for `0 < r`. -/
theorem measure_ball_two_pow_mul_le (h : IsOpenBallDoublingWith c_D μ) (k : ℕ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ (Metric.ball x ((2 : ℝ) ^ k * r)) ≤ (c_D : ℝ≥0∞) ^ k * μ (Metric.ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (Metric.ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (Metric.ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x ((2 : ℝ) ^ k * r)) :=
        h.measure_ball_two_mul_le x (by positivity)
      _ ≤ (c_D : ℝ≥0∞) * ((c_D : ℝ≥0∞) ^ k * μ (Metric.ball x r)) := by gcongr
      _ = (c_D : ℝ≥0∞) ^ (k + 1) * μ (Metric.ball x r) := by rw [pow_succ', mul_assoc]
theorem measure_closedBall_le_mul_ball (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x r) :=
  (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans
    (h.measure_ball_two_mul_le x hr)
theorem measure_closedBall_lt_top (h : IsOpenBallDoublingWith c_D μ) (x : X) (r : ℝ) :
    μ (Metric.closedBall x r) < ∞ :=
  (measure_mono (Metric.closedBall_subset_ball (by linarith [le_max_left r 0]))).trans_lt
    (h.measure_ball_lt_top x (by positivity : 0 < max r 0 + 1))
theorem measure_closedBall_pos (h : IsOpenBallDoublingWith c_D μ) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.closedBall x r) :=
  (h.measure_ball_pos x hr).trans_le (measure_mono Metric.ball_subset_closedBall)
theorem isDoublingMeasureWith (h : IsOpenBallDoublingWith c_D μ) :
    IsDoublingMeasureWith (c_D ^ 2) μ :=
  isDoublingMeasureWith_of_ball_two_mul_le h.measure_ball_two_mul_le
theorem isDoublingMetricMeasureWith (h : IsOpenBallDoublingWith c_D μ) :
    IsDoublingMetricMeasureWith ((c_D : ℝ) ^ 2) μ := by
  have hc : (1 : ℝ) ≤ c_D := by exact_mod_cast h.one_le
  refine ⟨by nlinarith, fun x {r} hr ↦ ⟨h.measure_closedBall_pos x (by positivity), ?_,
    h.measure_closedBall_lt_top x r⟩⟩
  simpa [ENNReal.ofReal_pow c_D.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    h.isDoublingMeasureWith x hr
end IsOpenBallDoublingWith

/-- Converse bridge from `IsDoublingMeasureWith C μ` plus open-ball positivity and finiteness. -/
theorem IsDoublingMeasureWith.isOpenBallDoublingWith {C : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith C μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞) :
    IsOpenBallDoublingWith (max 1 (C ^ 2)) μ := by
  refine ⟨le_max_left _ _, fun x {r} hr ↦ ⟨(hball x hr).1, (hball x hr).2, ?_⟩⟩
  calc μ (Metric.ball x (2 * r))
    _ ≤ ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) := by
      simpa [ENNReal.coe_pow] using h.measure_ball_two_mul_le x hr
    _ ≤ ((max 1 (C ^ 2) : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) :=
      mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _
theorem IsDoublingMeasureWith.isOpenBallDoublingWith_sq {C : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith C μ) (hC : 1 ≤ C)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞) :
    IsOpenBallDoublingWith (C ^ 2) μ := by
  simpa [max_eq_right (one_le_pow₀ hC)] using IsDoublingMeasureWith.isOpenBallDoublingWith h hball
/-- Converse bridge from `IsDoublingMetricMeasureWith γ μ`. -/
theorem IsDoublingMetricMeasureWith.isOpenBallDoublingWith {γ : ℝ} {μ : Measure X}
    (h : IsDoublingMetricMeasureWith γ μ) : IsOpenBallDoublingWith (Real.toNNReal (γ ^ 2)) μ := by
  have hγ2 : 1 ≤ γ ^ 2 := one_le_pow₀ h.one_le
  have hc : (1 : ℝ≥0) ≤ Real.toNNReal (γ ^ 2) :=
    (Real.le_toNNReal_iff_coe_le (by positivity)).mpr hγ2
  refine ⟨hc, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (h.measure_closedBall_pos x (half_pos hr)).trans_le
      (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr)))
  · exact (measure_mono Metric.ball_subset_closedBall).trans_lt (h.measure_closedBall_lt_top x hr)
  · have hcb : μ (Metric.closedBall x r) ≤ ENNReal.ofReal γ * μ (Metric.ball x r) := calc
      μ (Metric.closedBall x r) = μ (Metric.closedBall x (2 * (r / 2))) := by
        rw [mul_div_cancel₀ r two_ne_zero]
      _ ≤ ENNReal.ofReal γ * μ (Metric.closedBall x (r / 2)) :=
        h.measure_closedBall_two_mul_le x (half_pos hr)
      _ ≤ ENNReal.ofReal γ * μ (Metric.ball x r) :=
        mul_le_mul_right (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr))) _
    calc μ (Metric.ball x (2 * r))
      _ ≤ μ (Metric.closedBall x (2 * r)) := measure_mono Metric.ball_subset_closedBall
      _ ≤ ENNReal.ofReal γ * μ (Metric.closedBall x r) := h.measure_closedBall_two_mul_le x hr
      _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal γ * μ (Metric.ball x r)) := mul_le_mul_right hcb _
      _ = ((Real.toNNReal (γ ^ 2) : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h.pos.le, ← sq, ENNReal.ofReal]
theorem IsDoublingMetricMeasure.toIsOpenBallDoubling (μ : Measure X) [IsDoublingMetricMeasure μ] :
    IsOpenBallDoubling μ :=
  let ⟨_, hγ⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  (IsDoublingMetricMeasureWith.isOpenBallDoublingWith hγ).isOpenBallDoubling

namespace IsOpenBallDoubling
instance toIsDoublingMetricMeasure (μ : Measure X) [IsOpenBallDoubling μ] :
    IsDoublingMetricMeasure μ :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ)
    |>.isDoublingMetricMeasureWith.isDoublingMetricMeasure
instance toIsDoublingMeasure (μ : Measure X) [IsOpenBallDoubling μ] : IsDoublingMeasure μ :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ).isDoublingMeasureWith.isDoublingMeasure
theorem measure_ball_pos (μ : Measure X) [IsOpenBallDoubling μ] (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball x r) :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ).measure_ball_pos x hr
theorem measure_ball_lt_top (μ : Measure X) [IsOpenBallDoubling μ] (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) < ∞ :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ).measure_ball_lt_top x hr
theorem toIsOpenPosMeasure (μ : Measure X) [IsOpenBallDoubling μ] : μ.IsOpenPosMeasure :=
  inferInstance
theorem toIsLocallyFiniteMeasure (μ : Measure X) [IsOpenBallDoubling μ] :
    IsLocallyFiniteMeasure μ := inferInstance
theorem toSigmaFinite (μ : Measure X) [IsOpenBallDoubling μ] : SigmaFinite μ := inferInstance
theorem toMetricIsDoubling [OpensMeasurableSpace X] (μ : Measure X) [IsOpenBallDoubling μ] :
    Metric.IsDoubling X := IsDoublingMetricMeasure.toMetricIsDoubling μ
theorem toSeparableSpace [OpensMeasurableSpace X] (μ : Measure X) [IsOpenBallDoubling μ] :
    TopologicalSpace.SeparableSpace X := IsDoublingMetricMeasure.toSeparableSpace μ
theorem toSecondCountableTopology [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] : SecondCountableTopology X :=
  IsDoublingMetricMeasure.toSecondCountableTopology μ
theorem toProperSpace [CompleteSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] : ProperSpace X := IsDoublingMetricMeasure.toProperSpace μ

end IsOpenBallDoubling

theorem isOpenBallDoubling_iff_isDoublingMetricMeasure {μ : Measure X} :
    IsOpenBallDoubling μ ↔ IsDoublingMetricMeasure μ :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ IsDoublingMetricMeasure.toIsOpenBallDoubling μ⟩

theorem isOpenBallDoublingWith_two_volume_real :
    IsOpenBallDoublingWith 2 (volume : Measure ℝ) := by
  refine ⟨one_le_two, fun x {r} hr ↦ ?_⟩
  rw [Real.volume_ball, Real.volume_ball]
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]

scoped instance instIsOpenBallDoublingVolumeReal : IsOpenBallDoubling (volume : Measure ℝ) :=
  isOpenBallDoublingWith_two_volume_real.isOpenBallDoubling

theorem nullSingletonClass_volume_real : NullSingletonClass (volume : Measure ℝ) := inferInstance

theorem isOpenBallDoublingWith_volume_euclideanSpace (n : ℕ) :
    IsOpenBallDoublingWith ((2 : ℝ≥0) ^ n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨one_le_pow₀ one_le_two, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
  · exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x r).measure_lt_top
  · rw [show (2 : ℝ) * r = r * 2 by ring, Measure.addHaar_ball_mul_of_pos volume x hr 2,
      Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
    have h2 : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) =
        (2 : ℝ≥0∞) ^ n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      simpa [finrank_euclideanSpace_fin, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        using Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
          zero_lt_two
    rw [h2, ENNReal.coe_pow, ENNReal.coe_ofNat]; ring_nf; exact le_rfl

scoped instance instIsOpenBallDoublingVolumeEuclideanSpace (n : ℕ) :
    IsOpenBallDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (isOpenBallDoublingWith_volume_euclideanSpace n).isOpenBallDoubling

theorem nullSingletonClass_volume_euclideanSpace (n : ℕ) [NeZero n] :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  infer_instance

end OpenBallDoubling

/-! ### 2. Quantitative Doubling Condition -/

section QuantDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Quantitative doubling condition with exponent `Q > 0` and constant `c_Q > 0`. -/
def IsQuantDoublingWith (Q : ℝ) (c_Q : ℝ≥0) (μ : Measure X) : Prop :=
  0 < Q ∧ 0 < c_Q ∧ ∀ {x y : X} {r R : ℝ}, y ∈ Metric.ball x R → 0 < r → r < R →
    (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤ μ (Metric.ball y r)

theorem isQuantDoublingWith_def (Q : ℝ) (c_Q : ℝ≥0) (μ : Measure X) :
    IsQuantDoublingWith Q c_Q μ = (0 < Q ∧ 0 < c_Q ∧ ∀ {x y : X} {r R : ℝ},
      y ∈ Metric.ball x R → 0 < r → r < R →
        (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤ μ (Metric.ball y r)) :=
  rfl

@[grind =]
theorem isQuantDoublingWith_iff {Q : ℝ} {c_Q : ℝ≥0} {μ : Measure X} :
    IsQuantDoublingWith Q c_Q μ ↔ 0 < Q ∧ 0 < c_Q ∧ ∀ {x y : X} {r R : ℝ},
      y ∈ Metric.ball x R → 0 < r → r < R →
        (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤ μ (Metric.ball y r) :=
  Iff.rfl

namespace IsQuantDoublingWith

variable {Q : ℝ} {c_Q : ℝ≥0} {μ : Measure X}

theorem exp_pos (h : IsQuantDoublingWith Q c_Q μ) : 0 < Q := h.1
theorem const_pos (h : IsQuantDoublingWith Q c_Q μ) : 0 < c_Q := h.2.1
theorem mul_rpow_measure_ball_le (h : IsQuantDoublingWith Q c_Q μ) {x y : X} {r R : ℝ}
    (hy : y ∈ Metric.ball x R) (hr : 0 < r) (hrR : r < R) :
    (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤ μ (Metric.ball y r) :=
  h.2.2 hy hr hrR

theorem le_measure_ball_div (h : IsQuantDoublingWith Q c_Q μ) {x y : X} {r R : ℝ}
    (hy : y ∈ Metric.ball x R) (hr : 0 < r) (hrR : r < R)
    (hpos : 0 < μ (Metric.ball x R)) (htop : μ (Metric.ball x R) < ∞) :
    (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q ≤ μ (Metric.ball y r) / μ (Metric.ball x R) :=
  (ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inl htop.ne)).mpr
    (h.mul_rpow_measure_ball_le hy hr hrR)

theorem mono_exp (h : IsQuantDoublingWith Q c_Q μ) {Q' : ℝ} (hQQ' : Q ≤ Q') :
    IsQuantDoublingWith Q' c_Q μ := by
  refine ⟨h.exp_pos.trans_le hQQ', h.const_pos, fun {x y r R} hy hr hrR ↦ ?_⟩
  have hpow : ENNReal.ofReal (r / R) ^ Q' ≤ ENNReal.ofReal (r / R) ^ Q :=
    ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr ((div_le_one (hr.trans hrR)).mpr hrR.le)) hQQ'
  exact (by gcongr : (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q' * μ (Metric.ball x R) ≤
    (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)).trans
      (h.mul_rpow_measure_ball_le hy hr hrR)

theorem anti_const (h : IsQuantDoublingWith Q c_Q μ) {c_Q' : ℝ≥0} (hc' : 0 < c_Q')
    (hc : c_Q' ≤ c_Q) : IsQuantDoublingWith Q c_Q' μ :=
  ⟨h.exp_pos, hc', fun {_ _ r R} hy hr hrR ↦
    (by gcongr : (c_Q' : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball _ R) ≤
      (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball _ R)).trans
        (h.mul_rpow_measure_ball_le hy hr hrR)⟩

end IsQuantDoublingWith

/-- Iteration of open-ball doubling: if `IsOpenBallDoublingWith c_D μ`, then for every `Q > 0`
with `Real.log c_D / Real.log 2 ≤ Q`, `IsQuantDoublingWith Q (c_D ^ 2)⁻¹ μ`. -/
theorem IsOpenBallDoublingWith.isQuantDoublingWith {c_D : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallDoublingWith c_D μ) {Q : ℝ} (hQ : 0 < Q)
    (hlog : Real.log c_D / Real.log 2 ≤ Q) : IsQuantDoublingWith Q ((c_D ^ 2)⁻¹) μ := by
  have hcD_pos : 0 < c_D := h.pos
  have hc2_pos : 0 < (c_D ^ 2 : ℝ≥0) := pow_pos hcD_pos 2
  refine ⟨hQ, inv_pos.mpr hc2_pos, fun {x y r R} hy hr hrR ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  have hq_gt_two : 2 < 2 * R / r := by rw [lt_div_iff₀ hr]; linarith
  let n : ℕ := ⌊2 * R / r⌋₊
  let k : ℕ := Nat.log 2 n
  have hk_ge_one : 1 ≤ k := Nat.log_pos Nat.one_lt_two (Nat.le_floor hq_gt_two.le)
  have hq_lt : 2 * R / r < (2 : ℝ) ^ (k + 1) :=
    (Nat.lt_floor_add_one (2 * R / r)).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have h2R_le : 2 * R ≤ (2 : ℝ) ^ (k + 1) * r := ((div_lt_iff₀ hr).mp hq_lt).le
  have hsub : Metric.ball x R ⊆ Metric.ball y ((2 : ℝ) ^ (k + 1) * r) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz hy ⊢
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ < R + R := by rw [dist_comm x y]; exact add_lt_add hz hy
      _ ≤ (2 : ℝ) ^ (k + 1) * r := by linarith
  let m : ℕ := k - 1
  have hk_eq : k = m + 1 := (Nat.sub_add_cancel hk_ge_one).symm
  have h2m_le : (2 : ℝ) ^ m ≤ R / r := by
    have hn_ne : n ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
    have h1 : (2 : ℝ) ^ k ≤ 2 * R / r :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hn_ne : (2 : ℝ) ^ k ≤ n).trans
        (Nat.floor_le (by positivity))
    rw [mul_div_assoc, hk_eq, pow_succ'] at h1; linarith
  have hcD_le_2Q : (c_D : ℝ) ≤ (2 : ℝ) ^ Q := by
    have hmul : Real.log c_D ≤ Q * Real.log 2 := (div_le_iff₀ (Real.log_pos one_lt_two)).mp hlog
    have hc_pos_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hc_pos_r]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcDm_le : (c_D : ℝ) ^ m ≤ (R / r) ^ Q := calc
    (c_D : ℝ) ^ m ≤ ((2 : ℝ) ^ Q) ^ m := pow_le_pow_left₀ c_D.coe_nonneg hcD_le_2Q m
    _ = ((2 : ℝ) ^ m) ^ Q := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ Q) m, ← Real.rpow_mul zero_le_two,
        mul_comm Q (m : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ (R / r) ^ Q := Real.rpow_le_rpow (by positivity) h2m_le hQ.le
  have hcD_bound : (c_D : ℝ≥0∞) ^ (k + 1) ≤ (c_D : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((R / r) ^ Q) := by
    have hpow_eq : (c_D : ℝ≥0∞) ^ m = ENNReal.ofReal ((c_D : ℝ) ^ m) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    rw [hk_eq, show m + 1 + 1 = 2 + m by omega, pow_add, hpow_eq]; gcongr
  have hrR_pos : 0 < r / R := div_pos hr hR
  have hrpow_inv : ENNReal.ofReal ((R / r) ^ Q) * ENNReal.ofReal (r / R) ^ Q = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos hrR_pos, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) hrR_pos.le,
      show (R / r) * (r / R) = 1 by field_simp [hr.ne', hR.ne'], Real.one_rpow, ENNReal.ofReal_one]
  have hc_cancel :
      (((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (r / R) ^ Q ≤ 1 :=
    calc (((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (r / R) ^ Q
      _ = ((c_D : ℝ≥0∞) ^ 2)⁻¹ * (c_D : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (r / R) ^ Q := by
        rw [ENNReal.coe_inv hc2_pos.ne', ENNReal.coe_pow]
      _ ≤ ((c_D : ℝ≥0∞) ^ 2)⁻¹ * ((c_D : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((R / r) ^ Q)) *
            ENNReal.ofReal (r / R) ^ Q := by gcongr
      _ = (((c_D : ℝ≥0∞) ^ 2)⁻¹ * (c_D : ℝ≥0∞) ^ 2) *
            (ENNReal.ofReal ((R / r) ^ Q) * ENNReal.ofReal (r / R) ^ Q) := by ring
      _ = 1 := by
        rw [ENNReal.inv_mul_cancel (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hcD_pos.ne'))
          (ENNReal.pow_ne_top ENNReal.coe_ne_top), hrpow_inv, one_mul]
  have hm_sub : μ (Metric.ball x R) ≤ μ (Metric.ball y ((2 : ℝ) ^ (k + 1) * r)) :=
    measure_mono hsub
  have hdoub := h.measure_ball_two_pow_mul_le (k + 1) y hr
  calc (((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)
    _ ≤ (((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
          μ (Metric.ball y ((2 : ℝ) ^ (k + 1) * r)) := by gcongr
    _ ≤ (((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
          ((c_D : ℝ≥0∞) ^ (k + 1) * μ (Metric.ball y r)) := by gcongr
    _ = ((((c_D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ (k + 1) *
          ENNReal.ofReal (r / R) ^ Q) * μ (Metric.ball y r) := by ring
    _ ≤ 1 * μ (Metric.ball y r) := by gcongr
    _ = μ (Metric.ball y r) := one_mul _

theorem IsOpenBallDoublingWith.exists_isQuantDoublingWith {c_D : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallDoublingWith c_D μ) :
    ∃ Q c_Q, 0 < Q ∧ 0 < c_Q ∧ IsQuantDoublingWith Q c_Q μ :=
  let Q : ℝ := max 1 (Real.log c_D / Real.log 2)
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq := h.isQuantDoublingWith hQ (le_max_right _ _)
  ⟨Q, (c_D ^ 2)⁻¹, hQ, hq.const_pos, hq⟩

theorem IsOpenBallDoublingWith.exists_gt_mul_isQuantDoublingWith {c_D : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallDoublingWith c_D μ) {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ Q > s * p, IsQuantDoublingWith Q ((c_D ^ 2)⁻¹) μ :=
  let Q : ℝ := max (s * p + 1) (Real.log c_D / Real.log 2)
  have hsp : s * p < Q := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  ⟨Q, hsp, h.isQuantDoublingWith (lt_of_le_of_lt (mul_nonneg hs.le (zero_le_one.trans hp)) hsp)
    (le_max_right _ _)⟩

end QuantDoubling

/-! ### 3. Reverse Doubling Decay and Quantitative Reverse Doubling -/

section ReverseDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Reverse doubling decay condition with scale `κ ∈ (0, 1)` and constant `c_R ∈ (0, 1)`. -/
def IsReverseDoublingDecayWith (κ : ℝ) (c_R : ℝ≥0) (μ : Measure X) : Prop :=
  0 < κ ∧ κ < 1 ∧ 0 < c_R ∧ c_R < 1 ∧
    ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set X) →
      μ (Metric.ball x (κ * r)) ≤ (c_R : ℝ≥0∞) * μ (Metric.ball x r)

theorem isReverseDoublingDecayWith_def (κ : ℝ) (c_R : ℝ≥0) (μ : Measure X) :
    IsReverseDoublingDecayWith κ c_R μ = (0 < κ ∧ κ < 1 ∧ 0 < c_R ∧ c_R < 1 ∧
      ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set X) →
        μ (Metric.ball x (κ * r)) ≤ (c_R : ℝ≥0∞) * μ (Metric.ball x r)) := rfl

@[grind =]
theorem isReverseDoublingDecayWith_iff {κ : ℝ} {c_R : ℝ≥0} {μ : Measure X} :
    IsReverseDoublingDecayWith κ c_R μ ↔ 0 < κ ∧ κ < 1 ∧ 0 < c_R ∧ c_R < 1 ∧
      ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set X) →
        μ (Metric.ball x (κ * r)) ≤ (c_R : ℝ≥0∞) * μ (Metric.ball x r) := Iff.rfl

/-- Typeclass asserting that `μ` satisfies the reverse doubling decay condition. -/
class IsReverseDoubling (μ : Measure X) : Prop where
  exists_isReverseDoublingDecayWith : ∃ κ c_R, IsReverseDoublingDecayWith κ c_R μ

@[grind =]
theorem isReverseDoubling_iff {μ : Measure X} :
    IsReverseDoubling μ ↔ ∃ κ c_R, IsReverseDoublingDecayWith κ c_R μ :=
  ⟨fun h ↦ h.exists_isReverseDoublingDecayWith, fun h ↦ ⟨h⟩⟩

namespace IsReverseDoublingDecayWith

variable {κ : ℝ} {c_R : ℝ≥0} {μ : Measure X}

theorem isReverseDoubling (h : IsReverseDoublingDecayWith κ c_R μ) : IsReverseDoubling μ :=
  ⟨⟨κ, c_R, h⟩⟩
theorem kappa_pos (h : IsReverseDoublingDecayWith κ c_R μ) : 0 < κ := h.1
theorem kappa_lt_one (h : IsReverseDoublingDecayWith κ c_R μ) : κ < 1 := h.2.1
theorem const_pos (h : IsReverseDoublingDecayWith κ c_R μ) : 0 < c_R := h.2.2.1
theorem const_lt_one (h : IsReverseDoublingDecayWith κ c_R μ) : c_R < 1 := h.2.2.2.1
theorem measure_ball_mul_le (h : IsReverseDoublingDecayWith κ c_R μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set X)) :
    μ (Metric.ball x (κ * r)) ≤ (c_R : ℝ≥0∞) * μ (Metric.ball x r) := h.2.2.2.2 x hr hdiam

theorem measure_ball_pow_mul_le (h : IsReverseDoublingDecayWith κ c_R μ) (k : ℕ) (x : X) {R : ℝ}
    (hR : 0 < R) (hdiam : ENNReal.ofReal (2 * R) < Metric.ediam (Set.univ : Set X)) :
    μ (Metric.ball x (κ ^ k * R)) ≤ (c_R : ℝ≥0∞) ^ k * μ (Metric.ball x R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hκ : 0 < κ := h.kappa_pos
    have hdiam_k : ENNReal.ofReal (2 * (κ ^ k * R)) < Metric.ediam (Set.univ : Set X) :=
      (ENNReal.ofReal_le_ofReal (by
        have hpow1 : κ ^ k ≤ 1 := pow_le_one₀ hκ.le h.kappa_lt_one.le; nlinarith)).trans_lt hdiam
    calc μ (Metric.ball x (κ ^ (k + 1) * R))
      _ = μ (Metric.ball x (κ * (κ ^ k * R))) := by rw [pow_succ', mul_assoc]
      _ ≤ (c_R : ℝ≥0∞) * μ (Metric.ball x (κ ^ k * R)) :=
        h.measure_ball_mul_le x (mul_pos (pow_pos hκ k) hR) hdiam_k
      _ ≤ (c_R : ℝ≥0∞) * ((c_R : ℝ≥0∞) ^ k * μ (Metric.ball x R)) := by gcongr
      _ = (c_R : ℝ≥0∞) ^ (k + 1) * μ (Metric.ball x R) := by rw [pow_succ', mul_assoc]

end IsReverseDoublingDecayWith

/-- Connectedness + open-ball doubling implies reverse doubling decay for every `κ ∈ (0, 1)`. -/
theorem IsOpenBallDoublingWith.isReverseDoublingDecayWith [ConnectedSpace X]
    [OpensMeasurableSpace X] {c_D : ℝ≥0} {μ : Measure X} (h : IsOpenBallDoublingWith c_D μ)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let m : ℕ := Nat.clog 2 (Nat.ceil (4 / (1 - κ)))
    let c_R : ℝ≥0 := c_D ^ m / (1 + c_D ^ m)
    IsReverseDoublingDecayWith κ c_R μ := by
  intro m c_R
  have hden_pos : 0 < 1 + c_D ^ m := by positivity
  refine ⟨hκ0, hκ1, div_pos (pow_pos h.pos m) hden_pos,
    (div_lt_one hden_pos).mpr (lt_one_add _), fun x {r} hr hdiam ↦ ?_⟩
  have hne : (Metric.ball x r)ᶜ.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    refine (not_lt_of_ge (Metric.ediam_le_of_forall_dist_le fun u _ v _ ↦ ?_)) hdiam
    have hu : dist u x < r := Metric.mem_ball.mp (hempty ▸ Set.mem_univ u)
    have hv : dist v x < r := Metric.mem_ball.mp (hempty ▸ Set.mem_univ v)
    linarith [dist_triangle_right u v x]
  obtain ⟨z, hz⟩ := hne
  rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hz
  have hconn : Set.OrdConnected ((fun w : X ↦ dist w x) '' Set.univ) :=
    (isPreconnected_univ.image _ (continuous_id.dist continuous_const).continuousOn).ordConnected
  let mid : ℝ := (1 + κ) / 2 * r
  have hmid_mem : mid ∈ Set.Icc (0 : ℝ) (dist z x) := ⟨by dsimp [mid]; nlinarith, by
    dsimp [mid]; nlinarith⟩
  rcases hconn.out ⟨x, Set.mem_univ x, dist_self x⟩ ⟨z, Set.mem_univ z, rfl⟩ hmid_mem with
    ⟨y, -, hyx⟩
  have hyx' : dist y x = mid := hyx
  let δ : ℝ := (1 - κ) / 2 * r
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have hdisj : Disjoint (Metric.ball x (κ * r)) (Metric.ball y δ) := by
    rw [Set.disjoint_left]; intro w hwx hwy; rw [Metric.mem_ball] at hwx hwy
    have htri := dist_triangle y w x; rw [dist_comm y w] at htri
    dsimp [mid, δ] at hyx' hwy; linarith
  have hsub_y : Metric.ball y δ ⊆ Metric.ball x r := fun w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢; dsimp [mid, δ] at hyx' hw; linarith [dist_triangle w y x]
  have hm_pow : (4 : ℝ) / (1 - κ) ≤ (2 : ℝ) ^ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
  have hsub_cover : Metric.ball x (κ * r) ⊆ Metric.ball y ((2 : ℝ) ^ m * δ) := fun w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢
    have h2r_le : 2 * r ≤ (2 : ℝ) ^ m * δ := by
      have hmul := mul_le_mul_of_nonneg_right hm_pow hδ.le
      dsimp [δ] at hmul ⊢
      have h4r : (4 / (1 - κ)) * ((1 - κ) / 2 * r) = 2 * r := by
        have h1κ : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.ne'; field_simp [h1κ]; ring
      linarith
    calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
      _ < κ * r + mid := by rw [dist_comm x y, hyx']; exact add_lt_add_left hw mid
      _ ≤ 2 * r := by dsimp [mid]; nlinarith
      _ ≤ (2 : ℝ) ^ m * δ := h2r_le
  have hdouble : μ (Metric.ball x (κ * r)) ≤ (c_D : ℝ≥0∞) ^ m * μ (Metric.ball y δ) :=
    (measure_mono hsub_cover).trans (h.measure_ball_two_pow_mul_le m y hδ)
  have hadd : μ (Metric.ball x (κ * r)) + μ (Metric.ball y δ) ≤ μ (Metric.ball x r) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (Set.union_subset (Metric.ball_subset_ball (by nlinarith)) hsub_y)
  have hscale : (1 + (c_D : ℝ≥0∞) ^ m) * μ (Metric.ball x (κ * r)) ≤
      (c_D : ℝ≥0∞) ^ m * μ (Metric.ball x r) := calc
    (1 + (c_D : ℝ≥0∞) ^ m) * μ (Metric.ball x (κ * r))
      = μ (Metric.ball x (κ * r)) + (c_D : ℝ≥0∞) ^ m * μ (Metric.ball x (κ * r)) := by ring
    _ ≤ (c_D : ℝ≥0∞) ^ m * μ (Metric.ball y δ) +
          (c_D : ℝ≥0∞) ^ m * μ (Metric.ball x (κ * r)) := by gcongr
    _ = (c_D : ℝ≥0∞) ^ m * (μ (Metric.ball x (κ * r)) + μ (Metric.ball y δ)) := by ring
    _ ≤ (c_D : ℝ≥0∞) ^ m * μ (Metric.ball x r) := by gcongr
  have hden_coe : ((1 + c_D ^ m : ℝ≥0) : ℝ≥0∞) = 1 + (c_D : ℝ≥0∞) ^ m := by push_cast; rfl
  calc μ (Metric.ball x (κ * r))
    _ = (1 + (c_D : ℝ≥0∞) ^ m)⁻¹ * ((1 + (c_D : ℝ≥0∞) ^ m) * μ (Metric.ball x (κ * r))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
    _ ≤ (1 + (c_D : ℝ≥0∞) ^ m)⁻¹ * ((c_D : ℝ≥0∞) ^ m * μ (Metric.ball x r)) := by gcongr
    _ = (c_R : ℝ≥0∞) * μ (Metric.ball x r) := by
      dsimp [c_R]; rw [ENNReal.coe_div hden_pos.ne', hden_coe, ENNReal.coe_pow,
        ENNReal.div_eq_inv_mul]; ring

theorem IsOpenBallDoublingWith.isReverseDoubling [ConnectedSpace X] [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (h : IsOpenBallDoublingWith c_D μ) : IsReverseDoubling μ :=
  (h.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).isReverseDoubling

/-- Quantitative reverse doubling condition with exponent `σ > 0` and constant `c_σ > 0`. -/
def IsQuantReverseDoublingWith (σ : ℝ) (c_σ : ℝ≥0) (μ : Measure X) : Prop :=
  0 < σ ∧ 0 < c_σ ∧ ∀ (x : X) {r R : ℝ}, 0 < r → r < R →
    ENNReal.ofReal R < 2 * Metric.ediam (Set.univ : Set X) →
      μ (Metric.ball x r) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ * μ (Metric.ball x R)

theorem isQuantReverseDoublingWith_def (σ : ℝ) (c_σ : ℝ≥0) (μ : Measure X) :
    IsQuantReverseDoublingWith σ c_σ μ = (0 < σ ∧ 0 < c_σ ∧ ∀ (x : X) {r R : ℝ}, 0 < r → r < R →
      ENNReal.ofReal R < 2 * Metric.ediam (Set.univ : Set X) →
        μ (Metric.ball x r) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ * μ (Metric.ball x R)) :=
  rfl

@[grind =]
theorem isQuantReverseDoublingWith_iff {σ : ℝ} {c_σ : ℝ≥0} {μ : Measure X} :
    IsQuantReverseDoublingWith σ c_σ μ ↔ 0 < σ ∧ 0 < c_σ ∧ ∀ (x : X) {r R : ℝ}, 0 < r → r < R →
      ENNReal.ofReal R < 2 * Metric.ediam (Set.univ : Set X) →
        μ (Metric.ball x r) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ * μ (Metric.ball x R) :=
  Iff.rfl

namespace IsQuantReverseDoublingWith

variable {σ : ℝ} {c_σ : ℝ≥0} {μ : Measure X}

theorem exp_pos (h : IsQuantReverseDoublingWith σ c_σ μ) : 0 < σ := h.1
theorem const_pos (h : IsQuantReverseDoublingWith σ c_σ μ) : 0 < c_σ := h.2.1
theorem measure_ball_le (h : IsQuantReverseDoublingWith σ c_σ μ) (x : X) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hdiam : ENNReal.ofReal R < 2 * Metric.ediam (Set.univ : Set X)) :
    μ (Metric.ball x r) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ * μ (Metric.ball x R) :=
  h.2.2 x hr hrR hdiam

theorem measure_ball_div_le (h : IsQuantReverseDoublingWith σ c_σ μ) (x : X) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hdiam : ENNReal.ofReal R < 2 * Metric.ediam (Set.univ : Set X)) :
    μ (Metric.ball x r) / μ (Metric.ball x R) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ :=
  ENNReal.div_le_of_le_mul (h.measure_ball_le x hr hrR hdiam)

theorem anti_exp (h : IsQuantReverseDoublingWith σ c_σ μ) {σ' : ℝ} (hσ' : 0 < σ')
    (hσσ' : σ' ≤ σ) : IsQuantReverseDoublingWith σ' c_σ μ := by
  refine ⟨hσ', h.const_pos, fun x {r R} hr hrR hdiam ↦ ?_⟩
  have hpow : ENNReal.ofReal (r / R) ^ σ ≤ ENNReal.ofReal (r / R) ^ σ' :=
    ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr ((div_le_one (hr.trans hrR)).mpr hrR.le)) hσσ'
  exact (h.measure_ball_le x hr hrR hdiam).trans (by gcongr)

end IsQuantReverseDoublingWith

/-- Iteration of reverse doubling decay. -/
theorem IsReverseDoublingDecayWith.isQuantReverseDoublingWith {κ : ℝ} {c_R : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingDecayWith κ c_R μ) :
    let σ : ℝ := Real.log (c_R : ℝ) / Real.log κ
    let c_σ : ℝ≥0 := c_R⁻¹ * (4 : ℝ≥0) ^ σ
    IsQuantReverseDoublingWith σ c_σ μ := by
  intro σ c_σ
  have hκ : 0 < κ := h.kappa_pos
  have hκ1 : κ < 1 := h.kappa_lt_one
  have hcR : 0 < c_R := h.const_pos
  have hcR1 : c_R < 1 := h.const_lt_one
  have hlogκ_neg : Real.log κ < 0 := Real.log_neg hκ hκ1
  have hσ_pos : 0 < σ := div_pos_of_neg_of_neg (Real.log_neg hcR (by exact_mod_cast hcR1))
    hlogκ_neg
  have hcR_eq_kσ : (c_R : ℝ) = κ ^ σ := by
    rw [Real.rpow_def_of_pos hκ, mul_div_cancel₀ _ hlogκ_neg.ne]
    exact (Real.exp_log (by exact_mod_cast hcR)).symm
  have hc_prod : ∀ {r R : ℝ}, 0 < r → 0 < R →
      (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ =
        ENNReal.ofReal ((c_R : ℝ)⁻¹ * (4 : ℝ) ^ σ * (r / R) ^ σ) := fun {r R} hr hR ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hr hR), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
  refine ⟨hσ_pos, mul_pos (inv_pos.mpr hcR) (NNReal.rpow_pos (by norm_num)),
    fun x {r R} hr hrR hdiam ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  by_cases htop : r < R / 4
  · let R₀ : ℝ := R / 4
    have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith
    have hdiam₀ : ENNReal.ofReal (2 * R₀) < Metric.ediam (Set.univ : Set X) := by
      rw [show (2 : ℝ) * R₀ = R / 2 by dsimp [R₀]; ring,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      exact ENNReal.div_lt_of_lt_mul (by simpa [mul_comm] using hdiam)
    have hq_gt_one : 1 < R₀ / r := (one_lt_div hr).mpr htop
    have h_exists : ∃ k : ℕ, R₀ / r < (κ⁻¹) ^ k :=
      pow_unbounded_of_one_lt (R₀ / r) ((one_lt_inv₀ hκ).mpr hκ1)
    let k : ℕ := Nat.find h_exists
    have hk_spec : R₀ / r < (κ⁻¹) ^ k := Nat.find_spec h_exists
    have hk_pos : 0 < k := by
      by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk_spec; linarith
    let m : ℕ := k - 1
    have hk_eq : k = m + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hm_le : (κ⁻¹) ^ m ≤ R₀ / r := not_lt.mp (Nat.find_min h_exists (by omega))
    have hr_le : r ≤ κ ^ m * R₀ := by
      rw [inv_pow] at hm_le
      have hmul : κ ^ m * ((κ ^ m)⁻¹ * r) ≤ κ ^ m * (R₀ / r * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le hr.le) (pow_nonneg hκ.le m)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hκ.ne'), one_mul,
        div_mul_cancel₀ _ hr.ne'] at hmul
    have hsub_meas : μ (Metric.ball x R₀) ≤ μ (Metric.ball x R) :=
      measure_mono (Metric.ball_subset_ball (by dsimp [R₀]; linarith))
    have hκk_gt : κ ^ (m + 1) < r / R₀ := by
      rw [hk_eq, inv_pow] at hk_spec
      have hk_inv := inv_strictAnti₀ (by positivity) hk_spec
      rwa [inv_inv, inv_div] at hk_inv
    have hκm_lt : κ ^ m < κ⁻¹ * (r / R₀) := by
      have h1 : κ * κ ^ m < r / R₀ := by simpa [pow_succ'] using hκk_gt
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hκ)
      rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h2
    have h_decay_pow : (c_R : ℝ) ^ m ≤ (c_R : ℝ)⁻¹ * (4 : ℝ) ^ σ * (r / R) ^ σ := calc
      (c_R : ℝ) ^ m = (κ ^ m) ^ σ := by
        rw [hcR_eq_kσ, ← Real.rpow_natCast (κ ^ σ) m, ← Real.rpow_mul hκ.le, mul_comm σ m,
          Real.rpow_mul hκ.le, Real.rpow_natCast]
      _ ≤ (κ⁻¹ * (r / R₀)) ^ σ := Real.rpow_le_rpow (pow_nonneg hκ.le m) hκm_lt.le hσ_pos.le
      _ = (κ⁻¹) ^ σ * (r / R₀) ^ σ := Real.mul_rpow (inv_nonneg.mpr hκ.le) (by positivity)
      _ = (c_R : ℝ)⁻¹ * (4 * (r / R)) ^ σ := by
        rw [Real.inv_rpow hκ.le, ← hcR_eq_kσ]; congr 2; dsimp [R₀]; ring
      _ = (c_R : ℝ)⁻¹ * (4 : ℝ) ^ σ * (r / R) ^ σ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    have hc_coe : (c_R : ℝ≥0∞) ^ m ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hc_prod hr hR]
      exact ENNReal.ofReal_le_ofReal h_decay_pow
    calc μ (Metric.ball x r)
      _ ≤ μ (Metric.ball x (κ ^ m * R₀)) := measure_mono (Metric.ball_subset_ball hr_le)
      _ ≤ (c_R : ℝ≥0∞) ^ m * μ (Metric.ball x R₀) := h.measure_ball_pow_mul_le m x hR₀ hdiam₀
      _ ≤ (c_R : ℝ≥0∞) ^ m * μ (Metric.ball x R) := by gcongr
      _ ≤ ((c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ) * μ (Metric.ball x R) := by gcongr
  · have hge : R / 4 ≤ r := not_lt.mp htop
    have h1_le : 1 ≤ (4 * (r / R)) ^ σ :=
      Real.one_le_rpow (by rw [mul_div_assoc', le_div_iff₀ hR, one_mul]; linarith) hσ_pos.le
    have h1_le' : 1 ≤ (c_R : ℝ)⁻¹ * (4 : ℝ) ^ σ * (r / R) ^ σ := calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (c_R : ℝ)⁻¹ * ((4 * (r / R)) ^ σ) :=
        mul_le_mul ((one_le_inv₀ (by exact_mod_cast hcR)).mpr (by exact_mod_cast hcR1.le))
          h1_le zero_le_one (by positivity)
      _ = (c_R : ℝ)⁻¹ * (4 : ℝ) ^ σ * (r / R) ^ σ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    have h1_enn : (1 : ℝ≥0∞) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ := by
      rw [hc_prod hr hR, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le'
    calc μ (Metric.ball x r) ≤ 1 * μ (Metric.ball x R) := by
          rw [one_mul]; exact measure_mono (Metric.ball_subset_ball hrR.le)
      _ ≤ ((c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ σ) * μ (Metric.ball x R) := by gcongr

theorem IsReverseDoublingDecayWith.exists_isQuantReverseDoublingWith {κ : ℝ} {c_R : ℝ≥0}
    {μ : Measure X} (h : IsReverseDoublingDecayWith κ c_R μ) :
    ∃ σ c_σ, 0 < σ ∧ 0 < c_σ ∧ IsQuantReverseDoublingWith σ c_σ μ :=
  let hq := h.isQuantReverseDoublingWith; ⟨_, _, hq.exp_pos, hq.const_pos, hq⟩

end ReverseDoubling

/-! ### 4. Open-Ball Ahlfors `Q`-Regularity Bridge -/

private lemma exists_pos_ofReal_lt_ediam {X : Type*} [PseudoMetricSpace X]
    (hdiam : 0 < Metric.ediam (Set.univ : Set X)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < Metric.ediam (Set.univ : Set X) := by
  by_cases ht : Metric.ediam (Set.univ : Set X) = ⊤
  · exact ⟨1, zero_lt_one, ht ▸ ENNReal.ofReal_lt_top⟩
  · have hd : 0 < (Metric.ediam (Set.univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' ht
    refine ⟨(Metric.ediam (Set.univ : Set X)).toReal / 2, half_pos hd, ?_⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)).trans_eq
      (ENNReal.ofReal_toReal ht)

private lemma ennreal_rpow_ratio_mul (a b : ℝ≥0) {Q r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hR : 0 < R) :
    ((a : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q) * ((b : ℝ≥0∞) * ENNReal.ofReal R ^ Q) =
      ((a * b : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hr hR), ENNReal.ofReal_rpow_of_pos hR,
    ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; rw [Real.div_rpow hr.le hR.le Q]
  have hR_pow_ne : R ^ Q ≠ 0 := (Real.rpow_pos_of_pos hR Q).ne'
  field_simp [ha'.ne', hb'.ne', hR_pow_ne]

section AhlforsRegularBridge

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Open-ball Ahlfors `Q`-regularity (`0 < Q`, `0 < C`). -/
def IsOpenBallAhlforsRegularWith (Q : ℝ) (C : ℝ≥0) (μ : Measure X) : Prop :=
  0 < Q ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    ENNReal.ofReal r < Metric.ediam (Set.univ : Set X) →
      ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q

theorem isOpenBallAhlforsRegularWith_def (Q : ℝ) (C : ℝ≥0) (μ : Measure X) :
    IsOpenBallAhlforsRegularWith Q C μ = (0 < Q ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < Metric.ediam (Set.univ : Set X) →
        ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (Metric.ball x r) ∧
        μ (Metric.ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q) := rfl

@[grind =]
theorem isOpenBallAhlforsRegularWith_iff {Q : ℝ} {C : ℝ≥0} {μ : Measure X} :
    IsOpenBallAhlforsRegularWith Q C μ ↔ 0 < Q ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < Metric.ediam (Set.univ : Set X) →
        ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤ μ (Metric.ball x r) ∧
        μ (Metric.ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q := Iff.rfl

/-- Bridge from `PaperLib`'s closed-ball `IsAhlforsRegularWith Q C₁ C₂ μ` (`0 < Q`) to
`IsOpenBallAhlforsRegularWith Q (max (2 ^ Q / C₁) C₂) μ`. -/
theorem IsAhlforsRegularWith.isOpenBallAhlforsRegularWith {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 < Q) :
    IsOpenBallAhlforsRegularWith Q (max ((2 : ℝ≥0) ^ Q / C₁) C₂) μ := by
  let C : ℝ≥0 := max ((2 : ℝ≥0) ^ Q / C₁) C₂
  refine ⟨hQ, lt_of_lt_of_le h.right_pos (le_max_right _ _), fun x {r} hr hdiam ↦ ⟨?_, ?_⟩⟩
  · have hC_inv : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ((C₁ * (2 : ℝ≥0) ^ (-Q) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe]
      calc C⁻¹ ≤ ((2 : ℝ≥0) ^ Q / C₁)⁻¹ :=
            inv_anti₀ (div_pos (NNReal.rpow_pos zero_lt_two) h.left_pos) (le_max_left _ _)
        _ = C₁ * (2 : ℝ≥0) ^ (-Q) := by rw [inv_div, div_eq_mul_inv, NNReal.rpow_neg]
    have hr2_pow : ENNReal.ofReal (r / 2) ^ Q = (2 : ℝ≥0∞) ^ (-Q) * ENNReal.ofReal r ^ Q := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hr.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.inv_rpow,
        ← ENNReal.rpow_neg, mul_comm]
    have h2le : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q ≤
        (C₁ : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ Q := by
      rw [hr2_pow, ← mul_assoc]
      calc ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q
        _ ≤ ((C₁ * (2 : ℝ≥0) ^ (-Q) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by gcongr
        _ = (C₁ : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (-Q) * ENNReal.ofReal r ^ Q := by
          rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
    have hdiam2 : ENNReal.ofReal (r / 2) < Metric.ediam (Set.univ : Set X) :=
      (ENNReal.ofReal_le_ofReal (half_le_self hr.le)).trans_lt hdiam
    exact h2le.trans ((h.le_measure_closedBall x (half_pos hr) hdiam2).trans
      (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr))))
  · exact (h.measure_ball_le x hr).trans (by have : C₂ ≤ C := le_max_right _ _; gcongr)

theorem IsOpenBallAhlforsRegularWith.isAhlforsRegularWith_of_ediam_eq_top {Q : ℝ} {C : ℝ≥0}
    {μ : Measure X} (h : IsOpenBallAhlforsRegularWith Q C μ)
    (htop : Metric.ediam (Set.univ : Set X) = ⊤) :
    IsAhlforsRegularWith Q C⁻¹ ((2 : ℝ≥0) ^ Q * C) μ := by
  refine ⟨⟨inv_pos.mpr h.2.1, fun x {r} hr hdiam ↦
    ((h.2.2 x hr hdiam).1).trans (measure_mono Metric.ball_subset_closedBall)⟩,
    ⟨mul_pos (NNReal.rpow_pos zero_lt_two) h.2.1, fun x {r} hr ↦ ?_⟩⟩
  have h2r_lt : ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set X) :=
    htop ▸ ENNReal.ofReal_lt_top
  calc μ (Metric.closedBall x r)
    _ ≤ μ (Metric.ball x (2 * r)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ Q := (h.2.2 x (by positivity) h2r_lt).2
    _ = (((2 : ℝ≥0) ^ Q * C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ h.1.le, ENNReal.coe_mul,
        ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]; ring

/-- From `IsOpenBallAhlforsRegularWith Q C μ`, single-step reverse doubling decay holds directly. -/
theorem IsOpenBallAhlforsRegularWith.isReverseDoublingDecayWith {Q : ℝ} {C : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallAhlforsRegularWith Q C μ) :
    let κ : ℝ := (2 * (max (C : ℝ) 1) ^ 2) ^ (-1 / Q)
    IsReverseDoublingDecayWith κ (2⁻¹ : ℝ≥0) μ := by
  intro κ
  have hQ : 0 < Q := h.1
  have hC : 0 < C := h.2.1
  let M : ℝ := max (C : ℝ) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hbase_gt1 : 1 < 2 * M ^ 2 := by nlinarith
  have hbase_pos : 0 < 2 * M ^ 2 := zero_lt_one.trans hbase_gt1
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hbase_pos _
  have hκ_lt1 : κ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase_gt1
    (by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hQ))
  refine ⟨hκ_pos, hκ_lt1, by norm_num, by norm_num, fun x {r} hr hdiam ↦ ?_⟩
  have hr_diam : ENNReal.ofReal r < Metric.ediam (Set.univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hdiam
  have hκr_diam : ENNReal.ofReal (κ * r) < Metric.ediam (Set.univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt hr_diam
  have hκQ : κ ^ Q = (2 * M ^ 2)⁻¹ := by
    dsimp [κ]; rw [← Real.rpow_mul hbase_pos.le, show -1 / Q * Q = -1 by field_simp [hQ.ne'],
      Real.rpow_neg_one]
  have hC_mul_κQ : (C : ℝ) * κ ^ Q ≤ 2⁻¹ * (C : ℝ)⁻¹ := by
    have hC_pos_r : (0 : ℝ) < C := by exact_mod_cast hC
    have hC2_le : (C : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hC_pos_r.le (le_max_left _ _) 2
    rw [hκQ]
    calc (C : ℝ) * (2 * M ^ 2)⁻¹ ≤ (C : ℝ) * (2 * (C : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) hC_pos_r.le
      _ = 2⁻¹ * (C : ℝ)⁻¹ := by field_simp [hC_pos_r.ne']
  have hcoeff : (C : ℝ≥0∞) * ENNReal.ofReal κ ^ Q ≤
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((C⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos hκ_pos, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    calc ENNReal.ofReal ((C : ℝ) * κ ^ Q)
      _ ≤ ENNReal.ofReal (((2⁻¹ * C⁻¹ : ℝ≥0) : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by simpa using hC_mul_κQ)
      _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((C⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  calc μ (Metric.ball x (κ * r))
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (κ * r) ^ Q := (h.2.2 x (mul_pos hκ_pos hr) hκr_diam).2
    _ = ((C : ℝ≥0∞) * ENNReal.ofReal κ ^ Q) * ENNReal.ofReal r ^ Q := by
      rw [ENNReal.ofReal_mul hκ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hQ.le, mul_assoc]
    _ ≤ (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((C⁻¹ : ℝ≥0) : ℝ≥0∞)) * ENNReal.ofReal r ^ Q := by gcongr
    _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q) := mul_assoc _ _ _
    _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) := by
      have hlow := (h.2.2 x hr hr_diam).1; gcongr

theorem IsOpenBallAhlforsRegularWith.isReverseDoubling {Q : ℝ} {C : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallAhlforsRegularWith Q C μ) : IsReverseDoubling μ :=
  h.isReverseDoublingDecayWith.isReverseDoubling

/-- Quantitative reverse doubling with exponent `Q` from `IsOpenBallAhlforsRegularWith Q C μ`. -/
theorem IsOpenBallAhlforsRegularWith.isQuantReverseDoublingWith {Q : ℝ} {C : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallAhlforsRegularWith Q C μ) :
    IsQuantReverseDoublingWith Q (C ^ 2 * (4 : ℝ≥0) ^ Q) μ := by
  have hQ : 0 < Q := h.1
  have hC : 0 < C := h.2.1
  let c_σ : ℝ≥0 := C ^ 2 * (4 : ℝ≥0) ^ Q
  refine ⟨hQ, mul_pos (pow_pos hC 2) (NNReal.rpow_pos (by norm_num)),
    fun x {r R} hr hrR hdiam ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  by_cases htop : r < R / 4
  · let R₀ : ℝ := R / 4
    have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith
    have hR₀_diam : ENNReal.ofReal R₀ < Metric.ediam (Set.univ : Set X) := by
      have h2R₀ : ENNReal.ofReal (2 * R₀) < Metric.ediam (Set.univ : Set X) := by
        rw [show (2 : ℝ) * R₀ = R / 2 by dsimp [R₀]; ring,
          ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        exact ENNReal.div_lt_of_lt_mul (by simpa [mul_comm] using hdiam)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2R₀
    have hr_diam : ENNReal.ofReal r < Metric.ediam (Set.univ : Set X) :=
      (ENNReal.ofReal_le_ofReal htop.le).trans_lt hR₀_diam
    have hsub₀ : μ (Metric.ball x R₀) ≤ μ (Metric.ball x R) :=
      measure_mono (Metric.ball_subset_ball (by dsimp [R₀]; linarith))
    have halg : (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q =
        (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
          (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal R₀ ^ Q) := by
      have hC_pos_r : (0 : ℝ) < C := by exact_mod_cast hC
      rw [ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_rpow_of_pos (div_pos hr hR),
        ENNReal.ofReal_rpow_of_pos hR₀, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [c_σ, R₀]
      rw [Real.div_rpow hr.le hR.le Q, Real.div_rpow hR.le (by norm_num) Q]
      have hR_pow_ne : R ^ Q ≠ 0 := (Real.rpow_pos_of_pos hR Q).ne'
      have h4_pow_ne : (4 : ℝ) ^ Q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) Q).ne'
      field_simp [hC_pos_r.ne', hR_pow_ne, h4_pow_ne]
    calc μ (Metric.ball x r)
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q := (h.2.2 x hr hr_diam).2
      _ = (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
            (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal R₀ ^ Q) := halg
      _ ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R₀) := by
        have hlow := (h.2.2 x hR₀ hR₀_diam).1; gcongr
      _ ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) := by gcongr
  · have hge : R / 4 ≤ r := not_lt.mp htop
    have hd_pos : 0 < Metric.ediam (Set.univ : Set X) := by
      by_contra hd0
      rw [nonpos_iff_eq_zero.mp (le_of_not_gt hd0), mul_zero] at hdiam; exact not_lt_zero hdiam
    obtain ⟨ρ, hρ_pos, hρ_lt⟩ := exists_pos_ofReal_lt_ediam hd_pos
    have hb := h.2.2 x hρ_pos hρ_lt
    have hρQ_pos : ENNReal.ofReal ρ ^ Q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hρ_pos) ENNReal.ofReal_ne_top).ne'
    have hCinv_le_C : C⁻¹ ≤ C :=
      ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hρQ_pos
        (ENNReal.rpow_ne_top_of_nonneg hQ.le ENNReal.ofReal_ne_top)).mp (hb.1.trans hb.2))
    have hC_ge1 : (1 : ℝ) ≤ C := by
      have h1_le_C2 : (1 : ℝ) ≤ (C : ℝ) * (C : ℝ) := by
        exact_mod_cast ((mul_inv_cancel₀ hC.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hCinv_le_C zero_le) : (1 : ℝ≥0) ≤ C * C)
      nlinarith [C.coe_nonneg]
    have h4 : (1 : ℝ) ≤ (C : ℝ) ^ 2 * (4 : ℝ) ^ Q * (r / R) ^ Q := by
      have h4r : (1 : ℝ) ≤ (4 * (r / R)) ^ Q :=
        Real.one_le_rpow (by rw [mul_div_assoc', le_div_iff₀ hR, one_mul]; linarith) hQ.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h4r
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (C : ℝ) ^ 2 * ((4 : ℝ) ^ Q * (r / R) ^ Q) :=
          mul_le_mul (by nlinarith) h4r zero_le_one (by positivity)
        _ = (C : ℝ) ^ 2 * (4 : ℝ) ^ Q * (r / R) ^ Q := (mul_assoc _ _ _).symm
    have h1_le : (1 : ℝ≥0∞) ≤ (c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q := by
      rw [ENNReal.ofReal_rpow_of_pos (div_pos hr hR), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by dsimp [c_σ]; exact h4)
    calc μ (Metric.ball x r)
      _ ≤ 1 * μ (Metric.ball x R) := by
        rw [one_mul]; exact measure_mono (Metric.ball_subset_ball hrR.le)
      _ ≤ ((c_σ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q) * μ (Metric.ball x R) := by gcongr

theorem IsAhlforsRegularWith.isOpenBallDoubling {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hdiam : 0 < Metric.ediam (Set.univ : Set X)) :
    IsOpenBallDoubling μ := by
  have hD := h.isDoublingMeasureWith
  refine (IsDoublingMeasureWith.isOpenBallDoublingWith hD fun x {r} hr ↦ ⟨?_,
  ?_⟩).isOpenBallDoubling
  · obtain ⟨ρ, hρ_pos, hρ_lt⟩ := exists_pos_ofReal_lt_ediam hdiam
    have hpos₀ : 0 < μ (Metric.closedBall x ρ) :=
      (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr h.left_pos.ne')
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hρ_pos) ENNReal.ofReal_ne_top).ne').trans_le
        (h.le_measure_closedBall x hρ_pos hρ_lt)
    exact hD.measure_ball_pos ⟨x, ρ, hρ_pos, hpos₀⟩ x hr
  · exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (h.isUpperAhlforsRegularWith.measure_closedBall_lt_top x hr)

theorem IsAhlforsRegularWith.isReverseDoubling {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 < Q) : IsReverseDoubling μ :=
  (IsAhlforsRegularWith.isOpenBallAhlforsRegularWith h hQ).isReverseDoubling

theorem IsAhlforsRegularWith.isQuantDoublingWith {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 < Q)
    (hdiam : 0 < Metric.ediam (Set.univ : Set X)) :
    ∃ c_Q : ℝ≥0, IsQuantDoublingWith Q c_Q μ := by
  let C := max ((2 : ℝ≥0) ^ Q / C₁) C₂
  have hob := IsAhlforsRegularWith.isOpenBallAhlforsRegularWith h hQ
  have hC_pos : 0 < C := hob.2.1
  by_cases htop : Metric.ediam (Set.univ : Set X) = ⊤
  · refine ⟨(C ^ 2)⁻¹, hQ, inv_pos.mpr (pow_pos hC_pos 2), fun {x y r R} _ hr hrR ↦ ?_⟩
    have hR : 0 < R := hr.trans hrR
    have halg : (((C ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
        ((C : ℝ≥0∞) * ENNReal.ofReal R ^ Q) = ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
      rw [ennreal_rpow_ratio_mul (C ^ 2)⁻¹ C (inv_pos.mpr (pow_pos hC_pos 2)) hC_pos hr hR,
        show (C ^ 2)⁻¹ * C = C⁻¹ by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hC_pos.ne',
          mul_one]]
    calc (((C ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)
      _ ≤ (((C ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
            ((C : ℝ≥0∞) * ENNReal.ofReal R ^ Q) := by
        have hup := (hob.2.2 x hR (htop ▸ ENNReal.ofReal_lt_top)).2; gcongr
      _ = ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := halg
      _ ≤ μ (Metric.ball y r) := (hob.2.2 y hr (htop ▸ ENNReal.ofReal_lt_top)).1
  · let D : ℝ := (Metric.ediam (Set.univ : Set X)).toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos hdiam.ne' htop
    let c_Q : ℝ≥0 := min ((C * C₂ * (2 : ℝ≥0) ^ Q)⁻¹) 1
    have hcQ_pos : 0 < c_Q := lt_min (inv_pos.mpr (mul_pos (mul_pos hC_pos h.right_pos)
      (NNReal.rpow_pos zero_lt_two))) zero_lt_one
    refine ⟨c_Q, hQ, hcQ_pos, fun {x y r R} _ hr hrR ↦ ?_⟩
    have hR : 0 < R := hr.trans hrR
    by_cases hrD : D < r
    · have hy_univ : Metric.ball y r = Set.univ := by
        ext z; simp only [Metric.mem_ball, Set.mem_univ, iff_true, dist_edist]
        exact (ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem (Set.mem_univ z)
          (Set.mem_univ y))).trans_lt hrD
      have h1 : (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q ≤ 1 :=
        (mul_le_mul (ENNReal.coe_le_coe.mpr (min_le_right _ _))
          (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr ((div_le_one hR).mpr hrR.le)) hQ.le)
          zero_le zero_le).trans_eq (one_mul 1)
      calc (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)
        _ ≤ 1 * μ (Metric.ball x R) := by gcongr
        _ ≤ μ (Metric.ball y r) := by
          rw [one_mul, hy_univ]; exact measure_mono (Set.subset_univ _)
    · have hr2_lt : ENNReal.ofReal (r / 2) < Metric.ediam (Set.univ : Set X) := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (by linarith)
      have hcQ_le : c_Q ≤ (C * C₂ * (2 : ℝ≥0) ^ Q)⁻¹ := min_le_left _ _
      have hinv_pos : 0 < (C * C₂ * (2 : ℝ≥0) ^ Q)⁻¹ :=
        inv_pos.mpr (mul_pos (mul_pos hC_pos h.right_pos) (NNReal.rpow_pos zero_lt_two))
      have halg : (((C * C₂ * (2 : ℝ≥0) ^ Q)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
          ((C₂ : ℝ≥0∞) * ENNReal.ofReal R ^ Q) =
          ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ Q := by
        rw [ennreal_rpow_ratio_mul _ C₂ hinv_pos h.right_pos hr hR,
          div_eq_mul_inv r 2, ENNReal.ofReal_mul hr.le,
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.inv_rpow,
          ← ENNReal.coe_ofNat, ← ENNReal.coe_rpow_of_ne_zero two_ne_zero,
          ← ENNReal.coe_inv (NNReal.rpow_pos zero_lt_two).ne', ← mul_assoc,
          mul_right_comm ((C⁻¹ : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul]
        congr 2; rw [mul_inv, mul_inv]; field_simp [h.right_pos.ne']
      calc (c_Q : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)
        _ ≤ (((C * C₂ * (2 : ℝ≥0) ^ Q)⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q *
              ((C₂ : ℝ≥0∞) * ENNReal.ofReal R ^ Q) := by
          have hup := h.measure_ball_le x hR; gcongr
        _ = ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ Q := halg
        _ ≤ μ (Metric.ball y (r / 2)) := (hob.2.2 y (half_pos hr) hr2_lt).1
        _ ≤ μ (Metric.ball y r) := measure_mono (Metric.ball_subset_ball (half_le_self hr.le))

theorem IsAhlforsRegularWith.all_doubling_on_nontrivial {Y : Type*} [MetricSpace Y] [Nontrivial Y]
    [MeasurableSpace Y] {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure Y}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 < Q) :
    IsOpenBallDoubling μ ∧ IsReverseDoubling μ ∧
      (∃ c_Q : ℝ≥0, IsQuantDoublingWith Q c_Q μ) ∧
      (∃ c_σ : ℝ≥0, IsQuantReverseDoublingWith Q c_σ μ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  have hdiam : 0 < Metric.ediam (Set.univ : Set Y) :=
    (edist_pos.mpr hxy).trans_le (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y))
  exact ⟨IsAhlforsRegularWith.isOpenBallDoubling h hdiam, IsAhlforsRegularWith.isReverseDoubling h
  hQ, IsAhlforsRegularWith.isQuantDoublingWith h hQ hdiam,
    ⟨_, (IsAhlforsRegularWith.isOpenBallAhlforsRegularWith h hQ).isQuantReverseDoublingWith⟩⟩

theorem isOpenBallAhlforsRegularWith_volume_euclideanSpace (n : ℕ) [NeZero n] :
    ∃ C : ℝ≥0, IsOpenBallAhlforsRegularWith (n : ℝ) C
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      IsAhlforsRegularWith (n : ℝ) C⁻¹ ((2 : ℝ≥0) ^ (n : ℝ) * C)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let ω : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n)
    (Real.Gamma_pos_of_pos (by positivity))
  let C : ℝ≥0 := max (Real.toNNReal ω) (Real.toNNReal ω)⁻¹
  have hω_nn_pos : 0 < Real.toNNReal ω := Real.toNNReal_pos.mpr hω_pos
  have hob : IsOpenBallAhlforsRegularWith (n : ℝ) C
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨hn_pos, lt_of_lt_of_le hω_nn_pos (le_max_left _ _), fun x {r} hr _ ↦ ?_⟩
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball x r) =
        ((Real.toNNReal ω : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (n : ℝ) := by
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, mul_comm, ENNReal.rpow_natCast]; congr 1
    rw [hvol]
    have hlow_c : C⁻¹ ≤ Real.toNNReal ω :=
      (inv_anti₀ (inv_pos.mpr hω_nn_pos) (le_max_right _ _)).trans_eq (inv_inv _)
    have hup_c : Real.toNNReal ω ≤ C := le_max_left _ _
    exact ⟨by gcongr, by gcongr⟩
  have htop : Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
    refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
    lift b to ℝ≥0 using hb.ne
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ ((b : ℝ) + 1)
    have hdist : dist v 0 = (b : ℝ) + 1 := by
      rw [dist_zero_right, show v = PiLp.single 2 i₀ ((b : ℝ) + 1) from rfl,
        PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have hed : ((b : ℝ≥0) : ℝ≥0∞) < edist v 0 := by
      rw [edist_dist, hdist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    exact hed.trans_le (Metric.edist_le_ediam_of_mem (Set.mem_univ v) (Set.mem_univ 0))
  exact ⟨C, hob, hob.isAhlforsRegularWith_of_ediam_eq_top htop⟩

end AhlforsRegularBridge

end Papers.arxiv_2108_07209
