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

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Average

/-!
# Fractional Maz'ya Truncation for General Nonlocal Kernels on Metric Measure Spaces

This module formalizes the first part of Section 3 of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`, Section 3, `\label{MeasureLem}` and `\label{t.truncation}`), in Lean with
standard axioms.

Given a measurable kernel `K : X × X → ℝ≥0∞` on a pseudometric measure space `(X, d, μ)` and
exponents `0 < p ≤ q` with dilation `1 ≤ lam`, we show that the weak-type `(q, p)` nonlocal
Poincaré inequality on `L^∞(λB)` and the strong-type `(q, p)` nonlocal Poincaré inequality on
`L^1(λB)` are quantitatively equivalent via a fractional Maz'ya dyadic truncation method.

## Main declarations

* `Papers.arxiv_2108_07209.measure_setOf_lt_le_two_mul_iInf`,
  `Papers.arxiv_2108_07209.measure_ball_lt_le_two_mul_iInf`,
  `Papers.arxiv_2108_07209.iSup_measure_lt_mul_rpow_le`:
  zero-set measure tail bound and its weighted weak-norm corollary.
* `Papers.arxiv_2108_07209.doubleKernelEnergy`: nonlocal double integral
  `∫⁻ y in A, ∫⁻ z in A, ‖u y - u z‖ₑ ^ p * K (y, z) ∂μ ∂μ`.
* `Papers.arxiv_2108_07209.SupportsWeakKernelPoincareWith`,
  `Papers.arxiv_2108_07209.supportsWeakKernelPoincareWith_iff_bounded_measurable`: weak-type `(q,
  p)` kernel Poincaré condition `(A)` on `L^∞(λB)` and its equivalence with bounded Borel
  functions.
* `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith`,
  `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.iInf_lintegral_lt_top`,
  `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.memLp_ball`,
  `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.toWeak`: strong-type `(q, p)` kernel
  Poincaré condition `(B)` on `L^1(λB)`, finiteness/`L^q(B)` membership, and `(B) → (A)` with
  `C₁ = C₂`.
* `Papers.arxiv_2108_07209.exists_median_on_set`,
  `Papers.arxiv_2108_07209.exists_median_on_ball`,
  `Papers.arxiv_2108_07209.truncSlice`, `Papers.arxiv_2108_07209.truncationConst`,
  `Papers.arxiv_2108_07209.SupportsWeakKernelPoincareWith.toStrong`,
  `Papers.arxiv_2108_07209.exists_supportsWeakKernelPoincareWith_iff_strong`,
  `Papers.arxiv_2108_07209.weak_kernel_poincare_iff_strong`: empirical medians, truncation slices,
  quantitative `(A) → (B)` with `C₂ = truncationConst p q * C₁`, and full weak-strong equivalence.
* `Papers.arxiv_2108_07209.setLIntegral_enorm_sub_setAverage_rpow_le`,
  `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.setLIntegral_sub_setAverage_le`,
  `Papers.arxiv_2108_07209.supportsStrongKernelPoincareWith_real_unitBall`: mean-value comparison
  inequality and concrete non-vacuity witness on `(ℝ, volume)`.

## Source correspondence

* `main.tex`:
  * `\label{MeasureLem}` (lines 760–767) and `\eqref{e.mas}` (lines 838–845):
    `Papers.arxiv_2108_07209.measure_setOf_lt_le_two_mul_iInf`,
    `Papers.arxiv_2108_07209.measure_ball_lt_le_two_mul_iInf`,
    `Papers.arxiv_2108_07209.iSup_measure_lt_mul_rpow_le`.
  * `\label{t.truncation}` (lines 779–915) and `\eqref{e.apu}`–`\eqref{ThreeSums}`:
    `Papers.arxiv_2108_07209.doubleKernelEnergy`,
    `Papers.arxiv_2108_07209.SupportsWeakKernelPoincareWith`,
    `Papers.arxiv_2108_07209.supportsWeakKernelPoincareWith_iff_bounded_measurable`,
    `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith`,
    `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.iInf_lintegral_lt_top`,
    `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.memLp_ball`,
    `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.toWeak`,
    `Papers.arxiv_2108_07209.exists_median_on_set`,
    `Papers.arxiv_2108_07209.exists_median_on_ball`,
    `Papers.arxiv_2108_07209.truncSlice`, `Papers.arxiv_2108_07209.truncationConst`,
    `Papers.arxiv_2108_07209.SupportsWeakKernelPoincareWith.toStrong`,
    `Papers.arxiv_2108_07209.exists_supportsWeakKernelPoincareWith_iff_strong`,
    `Papers.arxiv_2108_07209.weak_kernel_poincare_iff_strong`.
  * Mean-oscillation comparison (lines 1005–1008):
    `Papers.arxiv_2108_07209.setLIntegral_enorm_sub_setAverage_rpow_le`,
    `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith.setLIntegral_sub_setAverage_le`.

## Formalization Notes

Note that `0 < s < 1` in `\label{t.truncation}` (line 780) never appears in `(A)`, `(B)`, or
the proof for general kernels `K`; omitting unused `s` strictly generalizes `\label{t.truncation}`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 1. Zero-Set Measure Tail Bound -/

section ZeroSetTail

variable {X : Type*} [MeasurableSpace X]

/-- If `g : X → ℝ` vanishes on at least half the `μ`-measure of `s`, then for every threshold `t`,
`μ {x ∈ s | t < g x} ≤ 2 * ⨅ a : ℝ, μ {x ∈ s | t / 2 < |g x - a|}`. -/
theorem measure_setOf_lt_le_two_mul_iInf {μ : Measure X} {s : Set X} {g : X → ℝ}
    (h0 : μ s / 2 ≤ μ {x ∈ s | g x = 0}) (t : ℝ) :
    μ {x ∈ s | t < g x} ≤ 2 * ⨅ a : ℝ, μ {x ∈ s | t / 2 < |g x - a|} := by
  have hs : μ s ≤ 2 * μ {x ∈ s | g x = 0} := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp h0
  rw [ENNReal.mul_iInf fun h ↦ absurd h ENNReal.ofNat_ne_top]
  refine le_iInf fun a ↦ ?_
  rcases lt_or_ge (t / 2) |a| with ha | ha
  · have hsub : {x ∈ s | g x = 0} ⊆ {x ∈ s | t / 2 < |g x - a|} := fun x hx ↦
      ⟨hx.1, by simpa [hx.2] using ha⟩
    exact (measure_mono (sep_subset s _)).trans <| hs.trans <|
      mul_le_mul_right (measure_mono hsub) 2
  · have hsub : {x ∈ s | t < g x} ⊆ {x ∈ s | t / 2 < |g x - a|} := fun x hx ↦
      ⟨hx.1, (by linarith [hx.2, (le_abs_self a).trans ha] : t / 2 < g x - a).trans_le
        (le_abs_self _)⟩
    exact (by simpa using measure_mono hsub : μ {x ∈ s | t < g x} ≤
      1 * μ {x ∈ s | t / 2 < |g x - a|}).trans (by gcongr; norm_num)

/-- Metric-ball specialization of `measure_setOf_lt_le_two_mul_iInf`: if `g` vanishes on at least
half the measure of `Metric.ball x₀ r`, then
`μ {x ∈ Metric.ball x₀ r | t < g x} ≤ 2 * ⨅ a : ℝ, μ {x ∈ Metric.ball x₀ r | t / 2 < |g x - a|}`. -/
theorem measure_ball_lt_le_two_mul_iInf {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {x₀ : Y} {r : ℝ} {g : Y → ℝ}
    (h0 : μ (ball x₀ r) / 2 ≤ μ {x ∈ ball x₀ r | g x = 0}) (t : ℝ) :
    μ {x ∈ ball x₀ r | t < g x} ≤ 2 * ⨅ a : ℝ, μ {x ∈ ball x₀ r | t / 2 < |g x - a|} :=
  measure_setOf_lt_le_two_mul_iInf h0 t

/-- Weighted weak-norm consequence of `measure_setOf_lt_le_two_mul_iInf`: if `g` vanishes on at
least half the measure of `s`, then `⨆ t > 0, μ {x ∈ s | t < g x} * ENNReal.ofReal (t ^ q)` is at
most `2 ^ (1 + q)` times `⨅ a : ℝ, ⨆ t > 0, μ {x ∈ s | t < |g x - a|} * ENNReal.ofReal (t ^ q)`. -/
theorem iSup_measure_lt_mul_rpow_le {μ : Measure X} {s : Set X} {g : X → ℝ}
    (h0 : μ s / 2 ≤ μ {x ∈ s | g x = 0}) (q : ℝ) :
    (⨆ t > (0 : ℝ), μ {x ∈ s | t < g x} * ENNReal.ofReal (t ^ q)) ≤
      ENNReal.ofReal (2 ^ (1 + q)) *
        ⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ s | t < |g x - a|} * ENNReal.ofReal (t ^ q) := by
  rw [ENNReal.mul_iInf fun h ↦ absurd h ENNReal.ofReal_ne_top]
  refine le_iInf fun a ↦ iSup₂_le fun t ht ↦ ?_
  have h1 : μ {x ∈ s | t < g x} ≤ 2 * μ {x ∈ s | t / 2 < |g x - a|} :=
    (measure_setOf_lt_le_two_mul_iInf h0 t).trans (by gcongr; exact iInf_le _ a)
  have ht2 : 0 < t / 2 := half_pos ht
  have hpow : ENNReal.ofReal (t ^ q) = ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((t / 2) ^ q) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) ht2.le,
      mul_div_cancel₀ _ two_ne_zero]
  have h2q : (2 : ℝ≥0∞) * ENNReal.ofReal (2 ^ q) = ENNReal.ofReal (2 ^ (1 + q)) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
  calc μ {x ∈ s | t < g x} * ENNReal.ofReal (t ^ q)
      ≤ (2 * μ {x ∈ s | t / 2 < |g x - a|}) *
          (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((t / 2) ^ q)) := by rw [← hpow]; gcongr
    _ = ENNReal.ofReal (2 ^ (1 + q)) *
          (μ {x ∈ s | t / 2 < |g x - a|} * ENNReal.ofReal ((t / 2) ^ q)) := by rw [← h2q]; ring
    _ ≤ ENNReal.ofReal (2 ^ (1 + q)) *
          ⨆ τ > (0 : ℝ), μ {x ∈ s | τ < |g x - a|} * ENNReal.ofReal (τ ^ q) :=
        mul_le_mul_right (le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) ↦
          μ {x ∈ s | τ < |g x - a|} * ENNReal.ofReal (τ ^ q)) (t / 2) ht2) _

end ZeroSetTail

/-! ### 2. Nonlocal Double Kernel Energy and Weak/Strong Poincaré Conditions -/

section KernelDefs

variable {X : Type*} [MeasurableSpace X]

/-- Nonlocal double kernel energy `∫⁻ y in A, ∫⁻ z in A, ‖u y - u z‖ₑ ^ p * K (y, z) ∂μ ∂μ` of
`u : X → ℝ` on a set `A : Set X` with respect to measure `μ`, exponent `p`, and kernel `K`. -/
noncomputable def doubleKernelEnergy (μ : Measure X) (p : ℝ) (K : X × X → ℝ≥0∞)
    (A : Set X) (u : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in A, ∫⁻ z in A, ‖u y - u z‖ₑ ^ p * K (y, z) ∂μ ∂μ

/-- Definitional unfolding of `Papers.arxiv_2108_07209.doubleKernelEnergy`. -/
theorem doubleKernelEnergy_def (μ : Measure X) (p : ℝ) (K : X × X → ℝ≥0∞) (A : Set X)
    (u : X → ℝ) :
    doubleKernelEnergy μ p K A u = ∫⁻ y in A, ∫⁻ z in A, ‖u y - u z‖ₑ ^ p * K (y, z) ∂μ ∂μ := rfl

theorem doubleKernelEnergy_apply (μ : Measure X) (p : ℝ) (K : X × X → ℝ≥0∞) (A : Set X)
    (u : X → ℝ) :
    doubleKernelEnergy μ p K A u = ∫⁻ y in A, ∫⁻ z in A, ‖u y - u z‖ₑ ^ p * K (y, z) ∂μ ∂μ := rfl

/-- Almost-everywhere congruence of `doubleKernelEnergy` on `μ.restrict A`. -/
theorem doubleKernelEnergy_congr_ae {μ : Measure X} {p : ℝ} {K : X × X → ℝ≥0∞} {A : Set X}
    {u₁ u₂ : X → ℝ} (hu : u₁ =ᵐ[μ.restrict A] u₂) :
    doubleKernelEnergy μ p K A u₁ = doubleKernelEnergy μ p K A u₂ :=
  lintegral_congr_ae (hu.mono fun _ hy ↦ lintegral_congr_ae (hu.mono fun _ hz ↦ by
    dsimp only; rw [hy, hz]))

@[simp] theorem doubleKernelEnergy_sub_const (μ : Measure X) (p : ℝ) (K : X × X → ℝ≥0∞)
    (A : Set X) (u : X → ℝ) (c : ℝ) :
    doubleKernelEnergy μ p K A (fun x ↦ u x - c) = doubleKernelEnergy μ p K A u := by
  simp [doubleKernelEnergy_def, sub_sub_sub_cancel_right]

@[simp] theorem doubleKernelEnergy_add_const (μ : Measure X) (p : ℝ) (K : X × X → ℝ≥0∞)
    (A : Set X) (u : X → ℝ) (c : ℝ) :
    doubleKernelEnergy μ p K A (fun x ↦ u x + c) = doubleKernelEnergy μ p K A u := by
  simp [doubleKernelEnergy_def, add_sub_add_right_eq_sub]

@[simp] theorem doubleKernelEnergy_const {μ : Measure X} {p : ℝ} (hp : 0 < p) (K : X × X → ℝ≥0∞)
    (A : Set X) (c : ℝ) : doubleKernelEnergy μ p K A (fun _ ↦ c) = 0 := by
  simp [doubleKernelEnergy_def, ENNReal.zero_rpow_of_pos hp]

/-- `1`-Lipschitz post-composition decreases or preserves `doubleKernelEnergy` for `0 ≤ p`. -/
theorem doubleKernelEnergy_le_of_abs_sub_le {μ : Measure X} {p : ℝ} (hp : 0 ≤ p)
    {K : X × X → ℝ≥0∞} {A : Set X} {v u : X → ℝ} (hvu : ∀ y z, |v y - v z| ≤ |u y - u z|) :
    doubleKernelEnergy μ p K A v ≤ doubleKernelEnergy μ p K A u :=
  lintegral_mono fun y ↦ lintegral_mono fun z ↦ by
    gcongr; simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hvu y z)

end KernelDefs

section MetricPoincareDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma ball_subset_ball_mul_of_one_le {x₀ : X} {r lam : ℝ} (hlam : 1 ≤ lam) :
    ball x₀ r ⊆ ball x₀ (lam * r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  · exact ball_subset_ball (by nlinarith)

private lemma weakLHS_congr_ae {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {B : Set Y}
    (hB : MeasurableSet B) {u₁ u₂ : Y → ℝ} (hu : u₁ =ᵐ[μ.restrict B] u₂) (q : ℝ) :
    (⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ B | t < |u₁ x - a|} * ENNReal.ofReal (t ^ q)) =
      (⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ B | t < |u₂ x - a|} * ENNReal.ofReal (t ^ q)) := by
  refine iInf_congr fun a ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  congr 1
  have hset (u : Y → ℝ) : {x ∈ B | t < |u x - a|} = {x | t < |u x - a|} ∩ B := by
    ext x; exact and_comm
  rw [hset u₁, hset u₂, ← Measure.restrict_apply' hB, ← Measure.restrict_apply' hB]
  exact measure_congr (hu.mono fun x hx ↦ by simp [hx])

/-- Weak-type `(q, p)` nonlocal kernel Poincaré condition on `Metric.ball x₀ r` with dilation
`lam` and constant `C₁`: for every `u ∈ L^∞(B(x₀, lam * r))`, the weak `L^q` oscillation on
`B(x₀, r)` is bounded by `C₁ * doubleKernelEnergy μ p K (B(x₀, lam * r)) u ^ (q / p)`. -/
def SupportsWeakKernelPoincareWith (p q lam : ℝ) (C₁ : ℝ≥0) (μ : Measure X)
    (K : X × X → ℝ≥0∞) (x₀ : X) (r : ℝ) : Prop :=
  ∀ u : X → ℝ, MemLp u ⊤ (μ.restrict (ball x₀ (lam * r))) →
    (⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ ball x₀ r | t < |u x - a|} * ENNReal.ofReal (t ^ q)) ≤
      (C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p)

/-- Definitional unfolding of `Papers.arxiv_2108_07209.SupportsWeakKernelPoincareWith`. -/
theorem supportsWeakKernelPoincareWith_def (p q lam : ℝ) (C₁ : ℝ≥0) (μ : Measure X)
    (K : X × X → ℝ≥0∞) (x₀ : X) (r : ℝ) :
    SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r = (∀ u : X → ℝ,
      MemLp u ⊤ (μ.restrict (ball x₀ (lam * r))) → (⨅ a : ℝ, ⨆ t > (0 : ℝ),
        μ {x ∈ ball x₀ r | t < |u x - a|} * ENNReal.ofReal (t ^ q)) ≤
        (C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p)) := rfl

@[grind =]
theorem supportsWeakKernelPoincareWith_iff {p q lam : ℝ} {C₁ : ℝ≥0} {μ : Measure X}
    {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ} :
    SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r ↔ ∀ u : X → ℝ,
      MemLp u ⊤ (μ.restrict (ball x₀ (lam * r))) → (⨅ a : ℝ, ⨆ t > (0 : ℝ),
        μ {x ∈ ball x₀ r | t < |u x - a|} * ENNReal.ofReal (t ^ q)) ≤
        (C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p) := Iff.rfl

/-- Equivalence between `SupportsWeakKernelPoincareWith` (quantified over `MemLp u ⊤`) and the
same estimate quantified over Borel-measurable functions bounded pointwise on `B(x₀, lam * r)`. -/
theorem supportsWeakKernelPoincareWith_iff_bounded_measurable [OpensMeasurableSpace X]
    {p q lam : ℝ} (hlam : 1 ≤ lam) {C₁ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} {x₀ : X}
    {r : ℝ} : SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r ↔
      ∀ u : X → ℝ, Measurable u → (∃ M : ℝ, ∀ x ∈ ball x₀ (lam * r), |u x| ≤ M) →
        (⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ ball x₀ r | t < |u x - a|} * ENNReal.ofReal (t ^ q)) ≤
          (C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p) := by
  refine ⟨fun h u hu_meas ⟨M, hM⟩ ↦ h u (memLp_top_of_bound hu_meas.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hM x hx)), fun hbdd u hu ↦ ?_⟩
  let A := ball x₀ (lam * r); let M : ℝ := (eLpNorm u ⊤ (μ.restrict A)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_le : ∀ᵐ x ∂(μ.restrict A), |u x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ.restrict A)] with x hx
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hu.ne).mp hx
  have hu_aem : AEMeasurable u (μ.restrict A) := hu.aemeasurable
  let u₁ : X → ℝ := hu_aem.mk u; let u' : X → ℝ := fun x ↦ max (-M) (min M (u₁ x))
  have hu'_meas : Measurable u' :=
    measurable_const.max (measurable_const.min hu_aem.measurable_mk)
  have hu'_bdd : ∀ x, |u' x| ≤ M := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu_ae : u =ᵐ[μ.restrict A] u' := by
    filter_upwards [hu_aem.ae_eq_mk, hae_le] with x hx1 hxM
    have hxM' : -M ≤ u₁ x ∧ u₁ x ≤ M := abs_le.mp (by simpa [u₁, ← hx1] using hxM)
    change u x = max (-M) (min M (u₁ x)); rw [min_eq_right hxM'.2, max_eq_right hxM'.1]; exact hx1
  rw [weakLHS_congr_ae measurableSet_ball
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball_mul_of_one_le hlam) hu_ae),
    doubleKernelEnergy_congr_ae hu_ae]
  exact hbdd u' hu'_meas ⟨M, fun x _ ↦ hu'_bdd x⟩

/-- Strong-type `(q, p)` nonlocal kernel Poincaré condition on `Metric.ball x₀ r` with dilation
`lam` and constant `C₂`: for every `u ∈ L^1(B(x₀, lam * r))`,
`⨅ a : ℝ, ∫⁻ x in B(x₀, r), ‖u x - a‖ₑ ^ q ∂μ ≤ C₂ * doubleKernelEnergy ... ^ (q / p)`. -/
def SupportsStrongKernelPoincareWith (p q lam : ℝ) (C₂ : ℝ≥0) (μ : Measure X)
    (K : X × X → ℝ≥0∞) (x₀ : X) (r : ℝ) : Prop :=
  ∀ u : X → ℝ, IntegrableOn u (ball x₀ (lam * r)) μ →
    (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) ≤
      (C₂ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p)

/-- Definitional unfolding of `Papers.arxiv_2108_07209.SupportsStrongKernelPoincareWith`. -/
theorem supportsStrongKernelPoincareWith_def (p q lam : ℝ) (C₂ : ℝ≥0) (μ : Measure X)
    (K : X × X → ℝ≥0∞) (x₀ : X) (r : ℝ) :
    SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r = (∀ u : X → ℝ,
      IntegrableOn u (ball x₀ (lam * r)) μ → (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) ≤
        (C₂ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p)) := rfl

@[grind =]
theorem supportsStrongKernelPoincareWith_iff {p q lam : ℝ} {C₂ : ℝ≥0} {μ : Measure X}
    {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ} :
    SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r ↔ ∀ u : X → ℝ,
      IntegrableOn u (ball x₀ (lam * r)) μ → (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) ≤
        (C₂ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p) := Iff.rfl

/-- Under `SupportsStrongKernelPoincareWith` (`0 < p`, `0 ≤ q`), finiteness of the double kernel
energy on `B(x₀, lam * r)` implies finiteness of `⨅ a : ℝ, ∫⁻ x in B(x₀, r), ‖u x - a‖ₑ ^ q ∂μ`. -/
theorem SupportsStrongKernelPoincareWith.iInf_lintegral_lt_top {p q lam : ℝ} (hp : 0 < p)
    (hq : 0 ≤ q) {C₂ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ}
    (h : SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r) {u : X → ℝ}
    (hu : IntegrableOn u (ball x₀ (lam * r)) μ)
    (hfin : doubleKernelEnergy μ p K (ball x₀ (lam * r)) u < ⊤) :
    (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) < ⊤ :=
  (h u hu).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top <|
    ENNReal.rpow_lt_top_of_nonneg (div_nonneg hq hp.le) hfin.ne

/-- Under `SupportsStrongKernelPoincareWith` (`0 < p ≤ q`, `1 ≤ lam`) on a finite-measure dilated
ball, finiteness of `doubleKernelEnergy` implies `MemLp u (ENNReal.ofReal q) (μ.restrict B)`. -/
theorem SupportsStrongKernelPoincareWith.memLp_ball {p q lam : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hlam : 1 ≤ lam) {C₂ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ}
    (hμ : μ (ball x₀ (lam * r)) ≠ ⊤)
    (h : SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r) {u : X → ℝ}
    (hu : IntegrableOn u (ball x₀ (lam * r)) μ)
    (hfin : doubleKernelEnergy μ p K (ball x₀ (lam * r)) u < ⊤) :
    MemLp u (ENNReal.ofReal q) (μ.restrict (ball x₀ r)) := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨a₀, ha₀⟩ := iInf_lt_iff.mp (h.iInf_lintegral_lt_top hp hq.le hu hfin)
  have hsub : ball x₀ r ⊆ ball x₀ (lam * r) := ball_subset_ball_mul_of_one_le hlam
  have : IsFiniteMeasure (μ.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hμ (measure_mono hsub))
  have huB : AEStronglyMeasurable u (μ.restrict (ball x₀ r)) :=
    hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hsub_lp : MemLp (fun x ↦ u x - a₀) (ENNReal.ofReal q) (μ.restrict (ball x₀ r)) := by
    have hsm : AEStronglyMeasurable (fun x ↦ u x - a₀) (μ.restrict (ball x₀ r)) :=
      huB.sub aestronglyMeasurable_const
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le]
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ha₀.ne
    · exact hsm
  rw [show u = fun x ↦ (u x - a₀) + a₀ from funext fun x ↦ (sub_add_cancel (u x) a₀).symm]
  exact hsub_lp.add (memLp_const a₀)

/-! ### 3. Implication `(B) → (A)` via Chebyshev's Inequality -/

/-- On a finite-measure dilated ball `B(x₀, lam * r)` (`1 ≤ lam`, `0 ≤ q`),
`SupportsStrongKernelPoincareWith` implies `SupportsWeakKernelPoincareWith` with the identical
constant `C₂`. -/
theorem SupportsStrongKernelPoincareWith.toWeak {p q lam : ℝ} (hlam : 1 ≤ lam) (hq : 0 ≤ q)
    {C₂ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ}
    (hμ : μ (ball x₀ (lam * r)) ≠ ⊤)
    (h : SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r) :
    SupportsWeakKernelPoincareWith p q lam C₂ μ K x₀ r := by
  intro u hu
  have : IsFiniteMeasure (μ.restrict (ball x₀ (lam * r))) := isFiniteMeasure_restrict.mpr hμ
  have hu_int : IntegrableOn u (ball x₀ (lam * r)) μ := hu.integrable le_top
  refine (iInf_mono fun a ↦ iSup₂_le fun t ht ↦ ?_).trans (h u hu_int)
  have huB : AEStronglyMeasurable u (μ.restrict (ball x₀ r)) :=
    hu_int.1.mono_measure (Measure.restrict_mono (ball_subset_ball_mul_of_one_le hlam) le_rfl)
  have hf_meas : AEMeasurable (fun x ↦ ‖u x - a‖ₑ ^ q) (μ.restrict (ball x₀ r)) :=
    ((huB.sub aestronglyMeasurable_const).eNorm).pow_const q
  have hmarkov := mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (t ^ q))
  rw [mul_comm] at hmarkov
  refine (mul_le_mul_left ?_ _).trans hmarkov
  have hinc : {x ∈ ball x₀ r | t < |u x - a|} ⊆
      {x | ENNReal.ofReal (t ^ q) ≤ ‖u x - a‖ₑ ^ q} ∩ ball x₀ r := fun x hx ↦ by
    refine ⟨?_, hx.1⟩; dsimp only [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_rpow_of_pos ht, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2.le) hq
  exact (measure_mono hinc).trans (Measure.le_restrict_apply _ _)

end MetricPoincareDefs

/-! ### 4. Empirical Medians and Interval Truncation Slices -/

section MediansAndSlices

private lemma exists_median_univ {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (h0 : ν univ ≠ 0) (htop : ν univ ≠ ⊤) {u : X → ℝ} (hu : Measurable u) :
    ∃ b : ℝ, ν univ / 2 ≤ ν {x | b ≤ u x} ∧ ν univ / 2 ≤ ν {x | u x ≤ b} := by
  let m := ν univ
  have hm2_pos : 0 < m / 2 := ENNReal.div_pos h0 ENNReal.ofNat_ne_top
  have hm2_top : m / 2 ≠ ⊤ := ENNReal.div_ne_top htop two_ne_zero
  have hm_eq : m / 2 + m / 2 = m := ENNReal.add_halves m
  have hm2_lt : m / 2 < m :=
    (ENNReal.lt_add_right hm2_top hm2_pos.ne').trans_eq hm_eq
  let S : Set ℝ := {a : ℝ | m / 2 ≤ ν {x | a ≤ u x}}
  have hS_ne : S.Nonempty := by
    let F : ℕ → Set X := fun n ↦ {x | -(n : ℝ) ≤ u x}
    have hF_mono : Monotone F := fun i j hij x hx ↦ by
      change -(j : ℝ) ≤ u x; exact (neg_le_neg (Nat.cast_le.mpr hij)).trans hx
    have hF_union : ⋃ n, F n = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (-u x); exact mem_iUnion.mpr ⟨n, neg_le.mp hn⟩
    have hF_lim := tendsto_measure_iUnion_atTop (μ := ν) hF_mono; rw [hF_union] at hF_lim
    obtain ⟨n₀, hn₀⟩ := (hF_lim.eventually (lt_mem_nhds hm2_lt)).exists
    exact ⟨-(n₀ : ℝ), hn₀.le⟩
  have hS_bdd : BddAbove S := by
    let G : ℕ → Set X := fun n ↦ {x | (n : ℝ) ≤ u x}
    have hG_anti : Antitone G := fun i j hij x hx ↦ by
      change (i : ℝ) ≤ u x; exact (Nat.cast_le.mpr hij).trans hx
    have hG_inter : ⋂ n, G n = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (u x); exact hn.not_ge (mem_iInter.mp hx n)
    have hG_lim := tendsto_measure_iInter_atTop
      (fun _ ↦ (measurableSet_le measurable_const hu).nullMeasurableSet) hG_anti
      ⟨0, ne_top_of_le_ne_top htop (measure_mono (subset_univ _))⟩
    rw [hG_inter, measure_empty] at hG_lim
    obtain ⟨N₀, hN₀⟩ := (hG_lim.eventually (gt_mem_nhds hm2_pos)).exists
    exact ⟨N₀, fun a ha ↦ by
      by_contra! hlt; exact hN₀.not_ge (ha.trans (measure_mono fun x hx ↦ hlt.le.trans hx))⟩
  let b := sSup S
  refine ⟨b, ?_, ?_⟩
  · let H : ℕ → Set X := fun n ↦ {x | b - 1 / ((n : ℝ) + 1) ≤ u x}
    have hH_anti : Antitone H := fun i j hij x hx ↦ by
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      change b - 1 / ((i : ℝ) + 1) ≤ u x; exact (sub_le_sub_left hdiv b).trans hx
    have hH_inter : ⋂ n, H n = {x | b ≤ u x} := by
      ext x; simp only [mem_iInter, H, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun hx n ↦ (sub_le_self b (by positivity)).trans hx⟩
      by_contra! hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [hx n]
    have hH_lim := tendsto_measure_iInter_atTop
      (fun _ ↦ (measurableSet_le measurable_const hu).nullMeasurableSet) hH_anti
      ⟨0, ne_top_of_le_ne_top htop (measure_mono (subset_univ _))⟩
    rw [hH_inter] at hH_lim
    refine ge_of_tendsto' hH_lim fun n ↦ ?_
    obtain ⟨a, haS, hab⟩ := exists_lt_of_lt_csSup hS_ne
      (sub_lt_self b (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact haS.trans (measure_mono fun x hx ↦ hab.le.trans hx)
  · let U : ℕ → Set X := fun n ↦ {x | b + 1 / ((n : ℝ) + 1) ≤ u x}
    have hU_mono : Monotone U := fun i j hij x hx ↦ by
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      change b + 1 / ((j : ℝ) + 1) ≤ u x; exact (add_le_add_right hdiv b).trans hx
    have hU_union : ⋃ n, U n = {x | b < u x} := by
      ext x; simp only [mem_iUnion, U, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ (lt_add_of_pos_right b (by positivity)).trans_le hn, fun hlt ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩
    have hU_lim := tendsto_measure_iUnion_atTop (μ := ν) hU_mono; rw [hU_union] at hU_lim
    have hgt_le : ν {x | b < u x} ≤ m / 2 := le_of_tendsto' hU_lim fun n ↦ by
      by_contra! hgt
      linarith [le_csSup hS_bdd hgt.le, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hcov : univ ⊆ {x | u x ≤ b} ∪ {x | b < u x} := fun x _ ↦ le_or_gt (u x) b
    exact (ENNReal.add_le_add_iff_right hm2_top).mp
      (hm_eq.trans_le ((measure_mono hcov).trans ((measure_union_le _ _).trans (by gcongr))))

/-- Existence of an empirical median on a measurable set `B` of positive finite measure: for every
`μ.restrict B`-almost-everywhere measurable `u : X → ℝ`, there exists `b : ℝ` with
`μ B / 2 ≤ μ {x ∈ B | b ≤ u x}` and `μ B / 2 ≤ μ {x ∈ B | u x ≤ b}`. -/
theorem exists_median_on_set {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Set X}
    (hB : MeasurableSet B) (h0 : μ B ≠ 0) (htop : μ B ≠ ⊤) {u : X → ℝ}
    (hu : AEMeasurable u (μ.restrict B)) :
    ∃ b : ℝ, μ B / 2 ≤ μ {x ∈ B | b ≤ u x} ∧ μ B / 2 ≤ μ {x ∈ B | u x ≤ b} := by
  let ν := μ.restrict B
  have hν0 : ν univ ≠ 0 := by simpa [ν, Measure.restrict_apply_univ] using h0
  have hνtop : ν univ ≠ ⊤ := by simpa [ν, Measure.restrict_apply_univ] using htop
  obtain ⟨b, hb1, hb2⟩ := exists_median_univ hν0 hνtop hu.measurable_mk
  have heq (P : ℝ → Prop) : ν {x | P (hu.mk u x)} = μ {x ∈ B | P (u x)} := by
    have hc : ν {x | P (hu.mk u x)} = ν {x | P (u x)} :=
      measure_congr (hu.ae_eq_mk.symm.mono fun x hx ↦ by simp [hx])
    rw [hc, Measure.restrict_apply' hB]; exact congrArg μ (by ext x; exact and_comm)
  rw [Measure.restrict_apply_univ] at hb1 hb2
  exact ⟨b, heq (b ≤ ·) ▸ hb1, heq (· ≤ b) ▸ hb2⟩

/-- Metric-ball specialization of `Papers.«arxiv-2108.07209».exists_median_on_set` for an integrable
function
`u` on `Metric.ball x₀ r` of positive finite measure. -/
theorem exists_median_on_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {x₀ : X} {r : ℝ}
    (h0 : μ (ball x₀ r) ≠ 0) (htop : μ (ball x₀ r) ≠ ⊤) {u : X → ℝ}
    (hu : IntegrableOn u (ball x₀ r) μ) :
    ∃ b : ℝ, μ (ball x₀ r) / 2 ≤ μ {x ∈ ball x₀ r | b ≤ u x} ∧
      μ (ball x₀ r) / 2 ≤ μ {x ∈ ball x₀ r | u x ≤ b} :=
  exists_median_on_set measurableSet_ball h0 htop hu.aemeasurable

/-- Interval truncation slice `v_{t₁}^{t₂}(x) = max 0 (min (v x) t₂ - t₁)`. -/
def truncSlice {X : Type*} (t₁ t₂ : ℝ) (v : X → ℝ) (x : X) : ℝ :=
  max 0 (min (v x) t₂ - t₁)

/-- Definitional unfolding of `Papers.«arxiv-2108.07209».truncSlice`. -/
theorem truncSlice_def {X : Type*} (t₁ t₂ : ℝ) (v : X → ℝ) :
    truncSlice t₁ t₂ v = fun x ↦ max 0 (min (v x) t₂ - t₁) := rfl

@[simp, grind =] theorem truncSlice_apply {X : Type*} (t₁ t₂ : ℝ) (v : X → ℝ) (x : X) :
    truncSlice t₁ t₂ v x = max 0 (min (v x) t₂ - t₁) := rfl

/-- `truncSlice t₁ t₂ v` is pointwise nonnegative. -/
theorem truncSlice_nonneg {X : Type*} (t₁ t₂ : ℝ) (v : X → ℝ) (x : X) :
    0 ≤ truncSlice t₁ t₂ v x := le_max_left 0 _

/-- Below the lower threshold `t₁`, `truncSlice t₁ t₂ v` vanishes. -/
theorem truncSlice_of_le_left {X : Type*} {t₁ : ℝ} (t₂ : ℝ) {v : X → ℝ} {x : X} (hx : v x ≤ t₁) :
    truncSlice t₁ t₂ v x = 0 := max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans hx))

/-- Between `t₁` and `t₂`, `truncSlice t₁ t₂ v x` equals `v x - t₁`. -/
theorem truncSlice_of_between {X : Type*} {t₁ t₂ : ℝ} {v : X → ℝ} {x : X} (hx1 : t₁ ≤ v x)
    (hx2 : v x ≤ t₂) : truncSlice t₁ t₂ v x = v x - t₁ := by
  rw [truncSlice_apply, min_eq_left hx2, max_eq_right (sub_nonneg.mpr hx1)]

/-- Above the upper threshold `t₂` (`t₁ ≤ t₂`), `truncSlice t₁ t₂ v x` equals `t₂ - t₁`. -/
theorem truncSlice_of_le_right {X : Type*} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {v : X → ℝ} {x : X}
    (hx : t₂ ≤ v x) : truncSlice t₁ t₂ v x = t₂ - t₁ := by
  rw [truncSlice_apply, min_eq_right hx, max_eq_right (sub_nonneg.mpr ht)]

/-- For `t₁ ≤ t₂`, `truncSlice t₁ t₂ v` is bounded above by `t₂ - t₁`. -/
theorem truncSlice_le_sub {X : Type*} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (v : X → ℝ) (x : X) :
    truncSlice t₁ t₂ v x ≤ t₂ - t₁ :=
  max_le (sub_nonneg.mpr ht) (sub_le_sub_right (min_le_right _ _) t₁)

/-- `1`-Lipschitz contraction of `truncSlice t₁ t₂ v`. -/
theorem abs_truncSlice_sub_le {X : Type*} (t₁ t₂ : ℝ) (v : X → ℝ) (y z : X) :
    |truncSlice t₁ t₂ v y - truncSlice t₁ t₂ v z| ≤ |v y - v z| := by
  rw [truncSlice_apply, truncSlice_apply, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs (min (v y) t₂ - t₁) (min (v z) t₂ - t₁) 0).trans ?_
  rw [sub_sub_sub_cancel_right]
  rcases le_total (v y) t₂ with hy | hy <;> rcases le_total (v z) t₂ with hz | hz
  · rw [min_eq_left hy, min_eq_left hz]
  · rw [min_eq_left hy, min_eq_right hz, abs_le]
    have h1 : v z - v y ≤ |v y - v z| := abs_sub_comm (v y) (v z) ▸ le_abs_self (v z - v y)
    exact ⟨by linarith, by linarith [abs_nonneg (v y - v z)]⟩
  · rw [min_eq_right hy, min_eq_left hz, abs_le]
    exact ⟨by linarith [abs_nonneg (v y - v z)], by linarith [le_abs_self (v y - v z)]⟩
  · rw [min_eq_right hy, min_eq_right hz, sub_self, abs_zero]; exact abs_nonneg _

private lemma measurable_truncSlice {X : Type*} [MeasurableSpace X] (t₁ t₂ : ℝ) {v : X → ℝ}
    (hv : Measurable v) : Measurable (truncSlice t₁ t₂ v) :=
  measurable_const.max ((hv.min measurable_const).sub measurable_const)

private lemma memLp_top_truncSlice {X : Type*} [MeasurableSpace X] {μ : Measure X} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) {v : X → ℝ} (hv : Measurable v) : MemLp (truncSlice t₁ t₂ v) ⊤ μ :=
  memLp_top_of_bound (measurable_truncSlice t₁ t₂ hv).aestronglyMeasurable (t₂ - t₁)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (truncSlice_nonneg t₁ t₂ v x)]; exact truncSlice_le_sub ht v x)

end MediansAndSlices

/-! ### 5. Dyadic Summation, Quantitative Implication `(A) → (B)`, and Weak-Strong Equivalence -/

section DyadicHelpers

private lemma one_sub_two_rpow_neg_pos {p : ℝ} (hp : 0 < p) : 0 < 1 - (2 : ℝ) ^ (-p) :=
  sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hp))

private lemma add_rpow_le_rpow_add_ennreal (a b : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_ne a ⊤ with rfl | ha; · simp [ENNReal.top_rpow_of_pos hr0]
  rcases eq_or_ne b ⊤ with rfl | hb; · simp [ENNReal.top_rpow_of_pos hr0]
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  rw [← ENNReal.coe_rpow_of_nonneg _ hr0.le, ← ENNReal.coe_rpow_of_nonneg _ hr0.le,
    ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ hr0.le]
  exact_mod_cast Real.add_rpow_le_rpow_add a.coe_nonneg b.coe_nonneg hr

private lemma tsum_rpow_le_rpow_tsum {ι : Type*} (f : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' i, f i ^ r) ≤ (∑' i, f i) ^ r := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hfin : ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
    classical
    induction s using Finset.induction with
    | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact (by gcongr : f a ^ r + ∑ i ∈ t, f i ^ r ≤ f a ^ r + (∑ i ∈ t, f i) ^ r).trans
        (add_rpow_le_rpow_add_ennreal _ _ hr)
  exact hfin.trans (ENNReal.rpow_le_rpow (sum_le_tsum s) (zero_le_one.trans hr))

private lemma exists_zpow_two_lt_and_le {y : ℝ} (hy : 0 < y) :
    ∃ j : ℤ, (2 : ℝ) ^ (j - 1) < y ∧ y ≤ (2 : ℝ) ^ j := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge y
  have hy_le_N : y ≤ (2 : ℝ) ^ (N : ℤ) :=
    zpow_natCast (2 : ℝ) N ▸ hN.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨M, hM⟩ := exists_nat_gt y⁻¹
  have hM_lt_y : (2 : ℝ) ^ (-(M : ℤ)) < y := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_lt_comm₀ (by positivity) hy).mpr (hM.trans (by exact_mod_cast Nat.lt_two_pow_self))
  have hex : ∃ m : ℕ, y ≤ (2 : ℝ) ^ (-(M : ℤ) + (m : ℤ)) :=
    ⟨M + N, by simpa [Nat.cast_add] using hy_le_N⟩
  let m₀ := Nat.find hex
  have hm₀_spec : y ≤ (2 : ℝ) ^ (-(M : ℤ) + (m₀ : ℤ)) := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra! hm0
    exact hM_lt_y.not_ge (by simpa [Nat.le_zero.mp hm0] using hm₀_spec)
  refine ⟨-(M : ℤ) + (m₀ : ℤ), ?_, hm₀_spec⟩
  have hprev := Nat.find_min hex (Nat.sub_lt hm₀_pos zero_lt_one)
  push Not at hprev
  simpa [show -(M : ℤ) + (m₀ : ℤ) - 1 = -(M : ℤ) + ((m₀ - 1 : ℕ) : ℤ) by omega] using hprev

private lemma abs_dyadic_truncSlice_sub_le {a b : ℝ} (hab : a < b)
    {j : ℤ} (hb1 : (2 : ℝ) ^ (j - 1) < b) {k : ℤ} (hkj : k ≤ j) :
    |truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id a -
        truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id b| ≤
      4 * (2 : ℝ) ^ (k - j) * |a - b| := by
  have ht : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
  rcases lt_or_ge a ((2 : ℝ) ^ (j - 2)) with ha_small | ha_large
  · have h2j1 : (2 : ℝ) ^ (j - 1) = 2 * (2 : ℝ) ^ (j - 2) := by
      rw [show j - 1 = (j - 2) + 1 by omega, zpow_add₀ two_ne_zero, zpow_one]; ring
    have hdiff : (2 : ℝ) ^ (j - 2) ≤ |a - b| := by
      rw [abs_of_neg (sub_neg.mpr hab), neg_sub]; linarith
    have hub (x : ℝ) : truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id x ≤ (2 : ℝ) ^ k :=
      (truncSlice_le_sub ht id x).trans (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)])
    have hbound_2k : |truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id a -
        truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id b| ≤ (2 : ℝ) ^ k :=
      abs_le.mpr ⟨by linarith [truncSlice_nonneg ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id a, hub b],
        by linarith [truncSlice_nonneg ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id b, hub a]⟩
    have h2k_eq : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ (j - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero,
        ← zpow_add₀ two_ne_zero]
      congr 1; omega
    exact (hbound_2k.trans_eq h2k_eq).trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
  · rcases le_or_gt ((2 : ℝ) ^ k) a with hak | hak
    · rw [truncSlice_of_le_right ht hak, truncSlice_of_le_right ht (hak.trans hab.le),
        sub_self, abs_zero]
      positivity
    · have hjk : j - 2 < k := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (ha_large.trans_lt hak)
      have hpow_ge : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ (k - j) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hpow_ge
      exact (abs_truncSlice_sub_le ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id a b).trans
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

private lemma tsum_dyadic_truncSlice_enorm_rpow_le {p : ℝ} (hp : 0 < p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑' k : ℤ, ‖truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id a -
        truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id b‖ₑ ^ p) ≤
      ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * ‖a - b‖ₑ ^ p := by
  have aux : ∀ {x y : ℝ}, 0 ≤ x → x < y →
      (∑' k : ℤ, ‖truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id x -
          truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id y‖ₑ ^ p) ≤
        ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * ‖x - y‖ₑ ^ p := by
    intro x y hx hxy
    obtain ⟨j, hy1, hy2⟩ := exists_zpow_two_lt_and_le (hx.trans_lt hxy)
    let g : ℤ → ℝ≥0∞ := fun k ↦
      ‖truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id x -
        truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) id y‖ₑ ^ p
    let φ : ℕ → ℤ := fun n ↦ j - (n : ℤ)
    have hφ_inj : Function.Injective φ := fun m n h ↦ by dsimp [φ] at h; omega
    have hg_supp : Function.support g ⊆ Set.range φ := fun k hk ↦ by
      by_contra hnot; refine hk ?_
      have hjk : j < k := by by_contra! hle; exact hnot ⟨(j - k).toNat, by dsimp [φ]; omega⟩
      have hle_k1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      have hx_le : id x ≤ (2 : ℝ) ^ (k - 1) := hxy.le.trans (hy2.trans hle_k1)
      have hy_le : id y ≤ (2 : ℝ) ^ (k - 1) := hy2.trans hle_k1
      dsimp only [g]
      rw [truncSlice_of_le_left _ hx_le, truncSlice_of_le_left _ hy_le, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp]
    rw [← hφ_inj.tsum_eq hg_supp]
    have hterm : ∀ n : ℕ, g (φ n) ≤
        ENNReal.ofReal (4 ^ p * (2 ^ (-p)) ^ n) * ‖x - y‖ₑ ^ p := fun n ↦ by
      have hpt := abs_dyadic_truncSlice_sub_le hxy hy1 (k := φ n) (by dsimp [φ]; omega)
      have hpow_eq : (4 * (2 : ℝ) ^ (φ n - j)) ^ p = 4 ^ p * (2 ^ (-p)) ^ n := by
        rw [show φ n - j = -(n : ℤ) by dsimp [φ]; omega,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast 2 (-(n : ℤ)),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 ^ (-p)) n,
          ← Real.rpow_mul two_pos.le]
        congr 2; push_cast; ring
      calc g (φ n)
          ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (φ n - j) * |x - y|) ^ p := by
            dsimp [g]; rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpt) hp.le
        _ = ENNReal.ofReal (4 ^ p * (2 ^ (-p)) ^ n) * ‖x - y‖ₑ ^ p := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.eNorm_eq_ofReal_abs,
              hpow_eq]
    have hr_lt1 : (2 : ℝ) ^ (-p) < 1 := sub_pos.mp (one_sub_two_rpow_neg_pos hp)
    have hsum_real : Summable (fun n : ℕ ↦ 4 ^ p * ((2 : ℝ) ^ (-p)) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left (4 ^ p)
    calc ∑' n : ℕ, g (φ n)
        ≤ (∑' n : ℕ, ENNReal.ofReal (4 ^ p * ((2 : ℝ) ^ (-p)) ^ n)) * ‖x - y‖ₑ ^ p :=
          (tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * ‖x - y‖ₑ ^ p := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real, tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) hr_lt1, div_eq_mul_inv]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact aux ha hab
  · simp [ENNReal.zero_rpow_of_pos hp]
  · simpa only [eNorm_sub_rev] using aux hb hba

private lemma tsum_doubleKernelEnergy_dyadic_truncSlice_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ} (hp : 0 < p) {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {A : Set X} (hμA : μ A ≠ ⊤) {v : X → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x) :
    (∑' k : ℤ, doubleKernelEnergy μ p K A (truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) v)) ≤
      ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * doubleKernelEnergy μ p K A v := by
  let ν := μ.restrict A
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμA
  let vk : ℤ → X → ℝ := fun k ↦ truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) v
  have hF_meas : ∀ k, Measurable (fun yz : X × X ↦ ‖vk k yz.1 - vk k yz.2‖ₑ ^ p * K yz) :=
    fun k ↦ (((((measurable_truncSlice _ _ hv).comp measurable_fst).sub
      ((measurable_truncSlice _ _ hv).comp measurable_snd)).eNorm.pow_const p).mul hK)
  have houter : ∀ k, AEMeasurable (fun y ↦ ∫⁻ z, ‖vk k y - vk k z‖ₑ ^ p * K (y, z) ∂ν) ν :=
    fun k ↦ (hF_meas k).lintegral_prod_right'.aemeasurable
  have hinner : ∀ k y, AEMeasurable (fun z ↦ ‖vk k y - vk k z‖ₑ ^ p * K (y, z)) ν :=
    fun k y ↦ ((hF_meas k).comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc ∑' k : ℤ, doubleKernelEnergy μ p K A (vk k)
      = ∫⁻ y, ∫⁻ z, ∑' k : ℤ, ‖vk k y - vk k z‖ₑ ^ p * K (y, z) ∂ν ∂ν := by
        simp_rw [doubleKernelEnergy_def]; rw [← lintegral_tsum houter]
        exact lintegral_congr fun y ↦ (lintegral_tsum (hinner · y)).symm
    _ ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) *
          (‖v y - v z‖ₑ ^ p * K (y, z)) ∂ν ∂ν :=
        lintegral_mono fun y ↦ lintegral_mono fun z ↦ by
          rw [ENNReal.tsum_mul_right, ← mul_assoc]; gcongr
          exact tsum_dyadic_truncSlice_enorm_rpow_le hp (hv_nn y) (hv_nn z)
    _ = ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * doubleKernelEnergy μ p K A v := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl

private lemma setLIntegral_nonneg_rpow_le_of_weak {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {p q lam : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {C₁ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {x₀ : X} {r : ℝ} (hμ : μ (ball x₀ (lam * r)) ≠ ⊤)
    (hA : SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r)
    {v : X → ℝ} (hv_meas : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hv_zero : μ (ball x₀ r) / 2 ≤ μ {x ∈ ball x₀ r | v x = 0}) :
    ∫⁻ x in ball x₀ r, ‖v x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (2 ^ (1 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)) * (C₁ : ℝ≥0∞) *
        doubleKernelEnergy μ p K (ball x₀ (lam * r)) v ^ (q / p) := by
  have hq : 0 < q := hp.trans_le hpq; have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  let B := ball x₀ r; let A := ball x₀ (lam * r)
  let vk : ℤ → X → ℝ := fun k ↦ truncSlice ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) v
  let Sk : ℤ → Set X := fun k ↦ {x ∈ B | (2 : ℝ) ^ (k - 2) < vk k x}
  let ck : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ q)
  have hSk_meas : ∀ k, MeasurableSet (Sk k) := fun k ↦
    measurableSet_ball.inter (measurableSet_lt measurable_const (measurable_truncSlice _ _ hv_meas))
  have hpt : ∀ x, B.indicator (fun y ↦ ‖v y‖ₑ ^ q) x ≤
      ∑' k : ℤ, (Sk k).indicator (fun _ ↦ ck k) x := fun x ↦ by
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      rcases (hv_nn x).eq_or_lt with hv0 | hv_pos
      · simp [← hv0, ENNReal.zero_rpow_of_pos hq]
      · obtain ⟨j, hj1, hj2⟩ := exists_zpow_two_lt_and_le hv_pos
        let k := j - 1
        have hvk_eq : vk k x = (2 : ℝ) ^ (k - 1) := by
          dsimp only [vk]
          rw [truncSlice_of_le_right (zpow_le_zpow_right₀ one_le_two (by omega))
            (by simpa [k] using hj1.le), show k = (k - 1) + 1 by omega, zpow_add₀ two_ne_zero,
            zpow_one]; ring_nf
        have hxSk : x ∈ Sk k := ⟨hxB, hvk_eq ▸ zpow_lt_zpow_right₀ one_lt_two (by omega)⟩
        have hle_ck : ‖v x‖ₑ ^ q ≤ ck k := by
          dsimp only [ck]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hv_nn x),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
          exact ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal ((show j = k + 1 by omega) ▸ hj2)) hq.le
        exact hle_ck.trans ((indicator_of_mem hxSk (fun _ ↦ ck k)).symm.trans_le
          (le_tsum (fun i ↦ (Sk i).indicator (fun _ ↦ ck i) x) k))
    · simp [hxB]
  have hstep1 : ∫⁻ x in B, ‖v x‖ₑ ^ q ∂μ ≤ ∑' k : ℤ, ck k * μ (Sk k) := by
    rw [← lintegral_indicator measurableSet_ball]
    exact (lintegral_mono hpt).trans_eq <|
      (lintegral_tsum fun k ↦ (measurable_const.indicator (hSk_meas k)).aemeasurable).trans <|
        tsum_congr fun k ↦ lintegral_indicator_const (hSk_meas k) _
  have hmas : ∀ k : ℤ, ck k * μ (Sk k) ≤ ENNReal.ofReal (2 ^ (1 + 4 * q)) * (C₁ : ℝ≥0∞) *
        doubleKernelEnergy μ p K A (vk k) ^ (q / p) := fun k ↦ by
    have hvk_zero : μ B / 2 ≤ μ {x ∈ B | vk k x = 0} := hv_zero.trans (measure_mono fun x hx ↦
      ⟨hx.1, truncSlice_of_le_left _ (hx.2.trans_le (by positivity))⟩)
    have ht_pos : 0 < (2 : ℝ) ^ (k - 2) := by positivity
    have hck_split :
        ck k = ENNReal.ofReal (2 ^ (3 * q)) * ENNReal.ofReal (((2 : ℝ) ^ (k - 2)) ^ q) := by
      have h2k1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
        rw [show (2 : ℝ) ^ (3 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        congr 1; omega
      dsimp only [ck]; rw [h2k1, Real.mul_rpow (by positivity) ht_pos.le,
        ← Real.rpow_mul two_pos.le, ENNReal.ofReal_mul (by positivity)]
    have hsup_le : μ (Sk k) * ENNReal.ofReal (((2 : ℝ) ^ (k - 2)) ^ q) ≤
        ENNReal.ofReal (2 ^ (1 + q)) *
          ((C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K A (vk k) ^ (q / p)) :=
      (le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦
        μ {x ∈ B | t < vk k x} * ENNReal.ofReal (t ^ q)) ((2 : ℝ) ^ (k - 2)) ht_pos).trans <|
        (iSup_measure_lt_mul_rpow_le hvk_zero q).trans <| mul_le_mul_right
          (hA (vk k) (memLp_top_truncSlice (zpow_le_zpow_right₀ one_le_two (by omega)) hv_meas)) _
    have h2_comb : ENNReal.ofReal (2 ^ (3 * q)) * ENNReal.ofReal (2 ^ (1 + q)) =
        ENNReal.ofReal (2 ^ (1 + 4 * q)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]; congr 2; ring
    calc ck k * μ (Sk k)
        = ENNReal.ofReal (2 ^ (3 * q)) *
            (μ (Sk k) * ENNReal.ofReal (((2 : ℝ) ^ (k - 2)) ^ q)) := by rw [hck_split]; ring
      _ ≤ ENNReal.ofReal (2 ^ (3 * q)) * (ENNReal.ofReal (2 ^ (1 + q)) *
            ((C₁ : ℝ≥0∞) * doubleKernelEnergy μ p K A (vk k) ^ (q / p))) := by gcongr
      _ = ENNReal.ofReal (2 ^ (1 + 4 * q)) * (C₁ : ℝ≥0∞) *
            doubleKernelEnergy μ p K A (vk k) ^ (q / p) := by rw [← mul_assoc, h2_comb, mul_assoc]
  have h1m2 : 0 < 1 - (2 : ℝ) ^ (-p) := one_sub_two_rpow_neg_pos hp
  have hconst_eq : ENNReal.ofReal (2 ^ (1 + 4 * q)) *
      ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) ^ (q / p) =
      ENNReal.ofReal (2 ^ (1 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (x := 4 ^ p / (1 - 2 ^ (-p))) (by positivity) (by positivity),
      Real.div_rpow (by positivity) h1m2.le, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ _ hp.ne', show (4 : ℝ) ^ q = 2 ^ (2 * q) by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le],
      ← ENNReal.ofReal_mul (by positivity), mul_div_assoc', ← Real.rpow_add two_pos]
    congr 3; ring
  calc ∫⁻ x in B, ‖v x‖ₑ ^ q ∂μ
      ≤ (ENNReal.ofReal (2 ^ (1 + 4 * q)) * (C₁ : ℝ≥0∞)) *
          ∑' k : ℤ, doubleKernelEnergy μ p K A (vk k) ^ (q / p) :=
        (hstep1.trans (tsum_le_tsum hmas)).trans_eq ENNReal.tsum_mul_left
    _ ≤ (ENNReal.ofReal (2 ^ (1 + 4 * q)) * (C₁ : ℝ≥0∞)) *
          (ENNReal.ofReal (4 ^ p / (1 - 2 ^ (-p))) * doubleKernelEnergy μ p K A v) ^ (q / p) := by
        gcongr
        exact (tsum_rpow_le_rpow_tsum _ hqp).trans (ENNReal.rpow_le_rpow
          (tsum_doubleKernelEnergy_dyadic_truncSlice_le hp hK hμ hv_meas hv_nn) (by positivity))
    _ = ENNReal.ofReal (2 ^ (1 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)) * (C₁ : ℝ≥0∞) *
          doubleKernelEnergy μ p K A v ^ (q / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← hconst_eq]; ring

end DyadicHelpers

section MainTruncation

/-- Explicit constant `C(p, q) = 2 ^ (2 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)` in the fractional
Maz'ya truncation implication from weak-type to strong-type kernel Poincaré inequalities. -/
noncomputable def truncationConst (p q : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 ^ (2 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p))

/-- Definitional unfolding of `Papers.«arxiv-2108.07209».truncationConst`. -/
theorem truncationConst_def (p q : ℝ) :
    truncationConst p q = Real.toNNReal (2 ^ (2 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)) := rfl

/-- Coercion of `truncationConst p q` to `ℝ` for `0 < p`. -/
theorem coe_truncationConst {p : ℝ} (hp : 0 < p) (q : ℝ) :
    (truncationConst p q : ℝ) = 2 ^ (2 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p) := by
  have h1m2 := one_sub_two_rpow_neg_pos hp; exact Real.coe_toNNReal _ (by positivity)

/-- `truncationConst p q` is strictly positive whenever `0 < p`. -/
theorem truncationConst_pos {p : ℝ} (hp : 0 < p) (q : ℝ) : 0 < truncationConst p q := by
  rw [← NNReal.coe_pos, coe_truncationConst hp q]
  have h1m2 := one_sub_two_rpow_neg_pos hp; positivity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Quantitative fractional Maz'ya truncation bound: on a ball `B(x₀, r)` of positive measure whose
`lam`-dilation (`1 ≤ lam`) has finite measure, `SupportsWeakKernelPoincareWith` with `C₁` implies
`SupportsStrongKernelPoincareWith` with `truncationConst p q * C₁` (`0 < p ≤ q`). -/
theorem SupportsWeakKernelPoincareWith.toStrong {p q lam : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hlam : 1 ≤ lam) {C₁ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {x₀ : X} {r : ℝ} (hμB0 : μ (ball x₀ r) ≠ 0) (hμ : μ (ball x₀ (lam * r)) ≠ ⊤)
    (hA : SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r) :
    SupportsStrongKernelPoincareWith p q lam (truncationConst p q * C₁) μ K x₀ r := by
  intro u hu
  have hq : 0 < q := hp.trans_le hpq
  let B := ball x₀ r; let A := ball x₀ (lam * r)
  have hsub : B ⊆ A := ball_subset_ball_mul_of_one_le hlam
  have hμB_top : μ B ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono hsub)
  have hu_aem : AEMeasurable u (μ.restrict A) := hu.aemeasurable
  let u₀ : X → ℝ := hu_aem.mk u; have hu₀_meas : Measurable u₀ := hu_aem.measurable_mk
  obtain ⟨b, hb_ge, hb_le⟩ := exists_median_on_set measurableSet_ball hμB0 hμB_top
    (u := u₀) hu₀_meas.aemeasurable
  let vPos : X → ℝ := fun x ↦ max (u₀ x - b) 0; let vNeg : X → ℝ := fun x ↦ max (b - u₀ x) 0
  have hvPos_meas : Measurable vPos := (hu₀_meas.sub measurable_const).max measurable_const
  have hvNeg_meas : Measurable vNeg := (measurable_const.sub hu₀_meas).max measurable_const
  have hbPos := setLIntegral_nonneg_rpow_le_of_weak hp hpq hK hμ hA hvPos_meas
    (fun _ ↦ le_max_right _ _) (hb_le.trans (measure_mono fun x hx ↦
      ⟨hx.1, max_eq_right (sub_nonpos.mpr hx.2)⟩))
  have hbNeg := setLIntegral_nonneg_rpow_le_of_weak hp hpq hK hμ hA hvNeg_meas
    (fun _ ↦ le_max_right _ _) (hb_ge.trans (measure_mono fun x hx ↦
      ⟨hx.1, max_eq_right (sub_nonpos.mpr hx.2)⟩))
  have henergyPos : doubleKernelEnergy μ p K A vPos ≤ doubleKernelEnergy μ p K A u :=
    (doubleKernelEnergy_le_of_abs_sub_le hp.le fun y z ↦ by
      simpa [vPos, sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (u₀ y - b) (u₀ z - b) 0
      ).trans_eq (doubleKernelEnergy_congr_ae hu_aem.ae_eq_mk).symm
  have henergyNeg : doubleKernelEnergy μ p K A vNeg ≤ doubleKernelEnergy μ p K A u :=
    (doubleKernelEnergy_le_of_abs_sub_le hp.le fun y z ↦ by
      have h := abs_max_sub_max_le_abs (b - u₀ y) (b - u₀ z) 0
      rwa [show (b - u₀ y) - (b - u₀ z) = -(u₀ y - u₀ z) by ring, abs_neg] at h
      ).trans_eq (doubleKernelEnergy_congr_ae hu_aem.ae_eq_mk).symm
  have hcongr_B : ∫⁻ x in B, ‖u x - b‖ₑ ^ q ∂μ = ∫⁻ x in B, ‖u₀ x - b‖ₑ ^ q ∂μ :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hu_aem.ae_eq_mk).mono
      fun _ hx ↦ by dsimp only; rw [hx])
  have hsplit : ∫⁻ x in B, ‖u₀ x - b‖ₑ ^ q ∂μ =
      ∫⁻ x in B, ‖vPos x‖ₑ ^ q ∂μ + ∫⁻ x in B, ‖vNeg x‖ₑ ^ q ∂μ := by
    rw [← lintegral_add_left ((hvPos_meas.eNorm).pow_const q)]
    refine lintegral_congr fun x ↦ ?_; rcases le_or_gt b (u₀ x) with hbx | hbx
    · simp [vPos, vNeg, max_eq_left (sub_nonneg.mpr hbx), max_eq_right (sub_nonpos.mpr hbx),
        ENNReal.zero_rpow_of_pos hq]
    · simp [vPos, vNeg, max_eq_right (sub_nonpos.mpr hbx.le), max_eq_left (sub_nonneg.mpr hbx.le),
        ENNReal.zero_rpow_of_pos hq, eNorm_sub_rev]
  have h2_const : 2 * ENNReal.ofReal (2 ^ (1 + 6 * q) / (1 - 2 ^ (-p)) ^ (q / p)) =
      (truncationConst p q : ℝ≥0∞) := by
    have h1m2 := one_sub_two_rpow_neg_pos hp
    rw [← ENNReal.ofReal_coe_nnreal, coe_truncationConst hp q, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity), mul_div_assoc',
      show (2 : ℝ) * 2 ^ (1 + 6 * q) = 2 ^ (2 + 6 * q) by
        rw [show (2 : ℝ) * 2 ^ (1 + 6 * q) = 2 ^ (1 : ℝ) * 2 ^ (1 + 6 * q) by simp,
          ← Real.rpow_add two_pos]; congr 1; ring]
  have hbPos' := hbPos.trans (mul_le_mul_right (ENNReal.rpow_le_rpow henergyPos (by positivity)) _)
  have hbNeg' := hbNeg.trans (mul_le_mul_right (ENNReal.rpow_le_rpow henergyNeg (by positivity)) _)
  refine (iInf_le _ b).trans ?_; rw [hcongr_B, hsplit, ENNReal.coe_mul, ← h2_const]
  exact (add_le_add hbPos' hbNeg').trans_eq (by ring)

/-- Equivalence between the weak-type `(q, p)` nonlocal Poincaré condition on `L^∞(B(x₀, lam * r))`
and the strong-type `(q, p)` nonlocal Poincaré condition on `L^1(B(x₀, lam * r))`. -/
theorem exists_supportsWeakKernelPoincareWith_iff_strong {p q lam : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hlam : 1 ≤ lam) {μ : Measure X} {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {x₀ : X} {r : ℝ} (hμB0 : μ (ball x₀ r) ≠ 0) (hμ : μ (ball x₀ (lam * r)) ≠ ⊤) :
    (∃ C₁ : ℝ≥0, 0 < C₁ ∧ SupportsWeakKernelPoincareWith p q lam C₁ μ K x₀ r) ↔
      (∃ C₂ : ℝ≥0, 0 < C₂ ∧ SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r) :=
  ⟨fun ⟨C₁, hC₁, hA⟩ ↦ ⟨truncationConst p q * C₁,
      mul_pos (truncationConst_pos hp q) hC₁, hA.toStrong hp hpq hlam hK hμB0 hμ⟩,
    fun ⟨C₂, hC₂, hB⟩ ↦ ⟨C₂, hC₂, hB.toWeak hlam (hp.trans_le hpq).le hμ⟩⟩

/-- Unpackaged formulation of the fractional Maz'ya truncation equivalence for general measurable
nonlocal kernels `K : X × X → ℝ≥0∞` on `B(x₀, r)` (`0 < p ≤ q`, `1 ≤ lam`), including the explicit
finiteness implication from finite double kernel energy to finite `L^q` oscillation. -/
theorem weak_kernel_poincare_iff_strong {p q lam : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hlam : 1 ≤ lam) {μ : Measure X} {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {x₀ : X} {r : ℝ} (hμB0 : μ (ball x₀ r) ≠ 0) (hμ : μ (ball x₀ (lam * r)) ≠ ⊤) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : X → ℝ, MemLp u ⊤ (μ.restrict (ball x₀ (lam * r))) →
      (⨅ a : ℝ, ⨆ t > (0 : ℝ), μ {x ∈ ball x₀ r | t < |u x - a|} * ENNReal.ofReal (t ^ q)) ≤
        ENNReal.ofReal C₁ * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p)) ↔
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : X → ℝ, IntegrableOn u (ball x₀ (lam * r)) μ →
      (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) ≤
        ENNReal.ofReal C₂ * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p) ∧
      (doubleKernelEnergy μ p K (ball x₀ (lam * r)) u < ⊤ →
        (⨅ a : ℝ, ∫⁻ x in ball x₀ r, ‖u x - a‖ₑ ^ q ∂μ) < ⊤)) := by
  have hiff := exists_supportsWeakKernelPoincareWith_iff_strong hp hpq hlam hK hμB0 hμ
  refine ⟨fun ⟨C₁, hC₁, hA⟩ ↦ ?_, fun ⟨C₂, hC₂, hB⟩ ↦ ?_⟩
  · obtain ⟨C₂, hC₂, hB⟩ := hiff.mp ⟨C₁.toNNReal, Real.toNNReal_pos.mpr hC₁, fun u hu ↦ hA u hu⟩
    refine ⟨(C₂ : ℝ), NNReal.coe_pos.mpr hC₂, fun u hu ↦
      ⟨by simpa [ENNReal.ofReal_coe_nnreal] using hB u hu,
        hB.iInf_lintegral_lt_top hp (hp.trans_le hpq).le hu⟩⟩
  · obtain ⟨C₁, hC₁, hA⟩ := hiff.mpr
      ⟨C₂.toNNReal, Real.toNNReal_pos.mpr hC₂, fun u hu ↦ (hB u hu).1⟩
    exact ⟨(C₁ : ℝ), NNReal.coe_pos.mpr hC₁, fun u hu ↦ by
      simpa [ENNReal.ofReal_coe_nnreal] using hA u hu⟩

end MainTruncation

/-! ### 6. Mean-Value Oscillation Bound and Concrete `(ℝ, volume)` Witness -/

section MeanOscillationAndWitness

/-- Mean-value `L^q` comparison: for `1 ≤ q` and a `μ.restrict B`-a.e. strongly measurable function
`u` on a finite-measure set `B`,
`∫⁻ x in B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ∂μ ≤ 2 ^ q * ⨅ a : ℝ, ∫⁻ x in B, ‖u x - a‖ₑ ^ q ∂μ`. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hB : μ B ≠ ⊤) {q : ℝ} (hq : 1 ≤ q)
    {u : X → ℝ} (hu : AEStronglyMeasurable u (μ.restrict B)) :
    ∫⁻ x in B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ∂μ ≤
      (2 : ℝ≥0∞) ^ q * ⨅ a : ℝ, ∫⁻ x in B, ‖u x - a‖ₑ ^ q ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [ENNReal.mul_iInf fun h ↦ absurd h (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofNat_ne_top)]
  refine le_iInf fun a ↦ ?_
  have heq (c : ℝ) : ∫⁻ x in B, ‖u x - c‖ₑ ^ q ∂μ =
      eLpNorm (fun x ↦ u x - c) (ENNReal.ofReal q) (μ.restrict B) ^ q := by
    have hsm : AEStronglyMeasurable (fun x ↦ u x - c) (μ.restrict B) :=
      hu.sub aestronglyMeasurable_const
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
    exact hsm
  rw [heq (⨍ w in B, u w ∂μ), heq a, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  exact ENNReal.rpow_le_rpow
    (TauCeti.eLpNorm_sub_setAverage_le hB hp1 ENNReal.ofReal_ne_top a) hq0.le

/-- Combining `SupportsStrongKernelPoincareWith` with `setLIntegral_enorm_sub_setAverage_rpow_le`
bounds `∫⁻ x in B(x₀, r), ‖u x - u_B‖ₑ ^ q ∂μ` for `1 ≤ q` and `1 ≤ lam`. -/
theorem SupportsStrongKernelPoincareWith.setLIntegral_sub_setAverage_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {p q lam : ℝ} (hq : 1 ≤ q)
    (hlam : 1 ≤ lam) {C₂ : ℝ≥0} {μ : Measure X} {K : X × X → ℝ≥0∞} {x₀ : X} {r : ℝ}
    (hμ : μ (ball x₀ (lam * r)) ≠ ⊤)
    (h : SupportsStrongKernelPoincareWith p q lam C₂ μ K x₀ r) {u : X → ℝ}
    (hu : IntegrableOn u (ball x₀ (lam * r)) μ) :
    ∫⁻ x in ball x₀ r, ‖u x - ⨍ w in ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ ≤
      (2 : ℝ≥0∞) ^ q * (C₂ : ℝ≥0∞) * doubleKernelEnergy μ p K (ball x₀ (lam * r)) u ^ (q / p) := by
  have hsub : ball x₀ r ⊆ ball x₀ (lam * r) := ball_subset_ball_mul_of_one_le hlam
  have hB : μ (ball x₀ r) ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono hsub)
  have huB : AEStronglyMeasurable u (μ.restrict (ball x₀ r)) :=
    hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  exact (Papers.arxiv_2108_07209.setLIntegral_enorm_sub_setAverage_rpow_le hB hq huB).trans <|
    (mul_le_mul_right (h u hu) _).trans_eq (mul_assoc _ _ _).symm

/-- Non-vacuity witness on `(ℝ, volume)`: the unit ball `Metric.ball (0 : ℝ) 1` has positive finite
measure `2` and satisfies both `SupportsStrongKernelPoincareWith` and
`SupportsWeakKernelPoincareWith` at `p = q = 1`, `lam = 1`, `C = 1`, and constant kernel `1 / 2`. -/
theorem supportsStrongKernelPoincareWith_real_unitBall :
    volume (ball (0 : ℝ) 1) ≠ 0 ∧ volume (ball (0 : ℝ) 1) ≠ ⊤ ∧
      SupportsStrongKernelPoincareWith 1 1 1 1 (volume : Measure ℝ)
        (fun _ ↦ (1 / 2 : ℝ≥0∞)) (0 : ℝ) 1 ∧
      SupportsWeakKernelPoincareWith 1 1 1 1 (volume : Measure ℝ)
        (fun _ ↦ (1 / 2 : ℝ≥0∞)) (0 : ℝ) 1 := by
  have hvol : volume (ball (0 : ℝ) 1) = 2 := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
  have h0 : volume (ball (0 : ℝ) 1) ≠ 0 := by rw [hvol]; norm_num
  have htop : volume (ball (0 : ℝ) 1) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofNat_ne_top
  have hstrong : SupportsStrongKernelPoincareWith 1 1 1 1 (volume : Measure ℝ)
      (fun _ ↦ (1 / 2 : ℝ≥0∞)) (0 : ℝ) 1 := by
    intro u hu; rw [one_mul] at hu ⊢; let B := ball (0 : ℝ) 1
    refine (iInf_le _ (⨍ z in B, u z ∂volume)).trans ?_
    simp only [ENNReal.coe_one, one_mul, div_self (one_ne_zero : (1 : ℝ) ≠ 0), ENNReal.rpow_one,
      doubleKernelEnergy_def]
    refine lintegral_mono fun y ↦ ?_
    rw [show u y - ⨍ z in B, u z ∂volume = ⨍ z in B, (u y - u z) ∂volume by
      rw [setAverage_fun_sub (integrableOn_const htop) hu, setAverage_const h0 htop]]
    refine (TauCeti.enorm_setAverage_le_setLAverage volume (fun z ↦ u y - u z) B).trans_eq ?_
    rw [setLAverage_eq, hvol, lintegral_mul_const' _ _ (by norm_num), one_div, div_eq_mul_inv]
  exact ⟨h0, htop, hstrong, hstrong.toWeak le_rfl zero_le_one (by rw [one_mul]; exact htop)⟩

end MeanOscillationAndWitness

end Papers.arxiv_2108_07209
