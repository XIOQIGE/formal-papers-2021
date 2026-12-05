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

public import Papers.arxiv_2108_07209.FractionalPoincare

import TauCeti.MeasureTheory.Integral.Average

/-!
# Relative Fractional Capacity and Maz'ya's Capacitary Poincaré Inequality

This module formalizes the first part of Section 4 of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`), developing the relative fractional Slobodeckij capacity
$\mathrm{Cp}_{s,p,t}(E, 2B, \Lambda B)$, unit-interval test-function clamping, canonical radial ball
cutoffs, the dyadic Riesz-type kernel bound on open balls, capacity finiteness, and the fractional
Maz'ya capacitary Poincaré inequality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07209.IsRelCapTestFun`, `Papers.arxiv_2108_07209.relFractionalCapacity`,
  `Papers.arxiv_2108_07209.relFractionalCapacity_eq_iInf_unitInterval`: admissible test functions,
  relative fractional capacity $\mathrm{Cp}_{s,p,t}(E, 2B, \Lambda B)$, monotonicity, empty-set
  vanishing, and unit-interval clamping.
* `Papers.arxiv_2108_07209.ballCutoff`, `Papers.arxiv_2108_07209.isRelCapTestFun_ballCutoff`:
  canonical $1/r$-Lipschitz radial cutoff equal to $1$ on $\overline{B}(x_0, r)$ and $0$ outside
  $B(x_0, 2r)$ without connectedness assumptions.
* `Papers.arxiv_2108_07209.alphaKernelConst`,
  `IsOpenBallDoublingWith.rpow_neg_mul_setLIntegral_dist_rpow_div_measure_ball_le`,
  `Papers.arxiv_2108_07209.cutoffGradConst`,
  `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.relFractionalCapacity_le_mul_measure_ball`,
  `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.relFractionalCapacity_lt_top`: dyadic annulus
  kernel bound and explicit upper bounds and finiteness for $\mathrm{Cp}_{s,p,t}(E, 2B, \Lambda B)$.
* `Papers.arxiv_2108_07209.mazyaCapConst`,
  `SupportsFractionalPoincareWith.relFractionalCapacity_mul_setLAverage_rpow_le`,
  `SupportsFractionalPoincareWith.setLAverage_rpow_le_div_relFractionalCapacity_mul`,
  `Papers.arxiv_2108_07209.mazya_capacitary_poincare_euclideanSpace`: unconditional division-free
  and divided forms of the fractional Maz'ya capacitary Poincaré inequality and Euclidean
  instantiation.

## Source correspondence

* `main.tex`, Section 4 (`\label{s.capacitary}`, lines 1126–1300):
  * `\label{d.capacity}` (lines 1134–1144), clamping (lines 1376–1377), cutoff (lines 1213–1215):
    `Papers.arxiv_2108_07209.IsRelCapTestFun`, `Papers.arxiv_2108_07209.relFractionalCapacity`,
    `Papers.arxiv_2108_07209.relFractionalCapacity_mono`,
    `Papers.arxiv_2108_07209.relFractionalCapacity_empty`,
    `Papers.arxiv_2108_07209.relFractionalCapacity_eq_iInf_unitInterval`,
    `Papers.arxiv_2108_07209.ballCutoff`,
    `Papers.arxiv_2108_07209.isRelCapTestFun_ballCutoff`.
  * `\label{l.alpha}` (lines 1148–1171): `Papers.arxiv_2108_07209.alphaKernelConst`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.setLIntegral_dist_rpow_div_measure_ball_le`,
    `IsOpenBallDoublingWith.rpow_neg_mul_setLIntegral_dist_rpow_div_measure_ball_le`,
    `Papers.arxiv_2108_07209.IsOpenBallDoubling.exists_alpha_kernel_bound`,
    `Papers.arxiv_2108_07209.cutoffGradConst`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.relFractionalCapacity_le_mul_measure_ball`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.relFractionalCapacity_lt_top`.
  * `\label{t.Mazya}` and `\eqref{e.fo}` (lines 1180–1299):
    `Papers.arxiv_2108_07209.mazyaCapConst`,
    `SupportsFractionalPoincareWith.relFractionalCapacity_mul_setLAverage_rpow_le`,
    `SupportsFractionalPoincareWith.setLAverage_rpow_le_div_relFractionalCapacity_mul`
    and `Papers.arxiv_2108_07209.mazya_capacitary_poincare_euclideanSpace`.

## Formalization Notes

Note that `0 < s` in `\label{t.Mazya}` (line 1181) is not needed once
`SupportsFractionalPoincareWith s q p t c_P lam μ` is assumed (only `s < 1` is used so that
`0 < t * (1 - s)` in `\label{l.alpha}`); omitting `0 < s` strictly generalizes `\label{t.Mazya}`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209
private lemma abs_max_const_sub_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb, sub_self, abs_zero]
  · exact le_rfl
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · exact abs_nonneg _
private lemma abs_min_const_sub_le (c a b : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero]
  · exact le_rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · exact abs_nonneg _
private lemma abs_max_zero_min_one_le (a : ℝ) : |max 0 (min a 1)| ≤ |a| := by
  rcases le_or_gt a 0 with ha | ha
  · rw [min_eq_left (ha.trans zero_le_one), max_eq_left ha, abs_zero]; exact abs_nonneg a
  · have hm : 0 ≤ min a 1 := le_min ha.le zero_le_one
    rw [max_eq_right hm, abs_of_nonneg hm, abs_of_pos ha]; exact min_le_left a 1
/-! ### 1. Relative Fractional Capacity, Clamping, and Canonical Radial Cutoff -/
section RelativeCapacity
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Vanishing of the localized fractional Slobodeckij gradient on constant functions (`0 < t`). -/
theorem fractionalSlobodeckijGrad_const (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 < t) (A : Set X)
    (c : ℝ) (x : X) : fractionalSlobodeckijGrad μ s t A (fun _ ↦ c) x = 0 := by
  rw [fractionalSlobodeckijGrad_apply]
  simp only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos ht, ENNReal.zero_div, lintegral_zero,
    one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr ht)]
/-- Positive homogeneity of the localized fractional Slobodeckij gradient (`0 < t`). -/
theorem fractionalSlobodeckijGrad_const_mul (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (A : Set X) (c : ℝ) (u : X → ℝ) (x : X) :
    fractionalSlobodeckijGrad μ s t A (fun z ↦ c * u z) x =
      ‖c‖ₑ * fractionalSlobodeckijGrad μ s t A u x := by
  have hct_top : ‖c‖ₑ ^ t ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht.le eNorm_ne_top
  have hpull : (fun y ↦ ‖c * u x - c * u y‖ₑ ^ t /
      (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))) =
      fun y ↦ ‖c‖ₑ ^ t * (‖u x - u y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))) := by
    ext y; rw [← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ht.le, mul_div_assoc]
  rw [fractionalSlobodeckijGrad_apply, fractionalSlobodeckijGrad_apply, hpull,
    lintegral_const_mul' _ _ hct_top, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ht.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
/-- Admissible test function predicate for $\mathrm{Cp}_{s,p,t}(E, 2B, \Lambda B)$
(`B = Metric.ball x₀ r`): `φ : X → ℝ` is continuous, integrable on open balls, satisfies
`1 ≤ φ x` on `E`, and vanishes outside `Metric.ball x₀ (2 * r)`. -/
def IsRelCapTestFun (μ : Measure X) (x₀ : X) (r : ℝ) (E : Set X) (φ : X → ℝ) : Prop :=
  Continuous φ ∧ IntegrableOnBalls μ φ ∧ (∀ x ∈ E, 1 ≤ φ x) ∧
    (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0)
theorem isRelCapTestFun_def (μ : Measure X) (x₀ : X) (r : ℝ) (E : Set X) (φ : X → ℝ) :
    IsRelCapTestFun μ x₀ r E φ = (Continuous φ ∧ IntegrableOnBalls μ φ ∧ (∀ x ∈ E, 1 ≤ φ x) ∧
      (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0)) := rfl
@[grind =]
theorem isRelCapTestFun_iff {μ : Measure X} {x₀ : X} {r : ℝ} {E : Set X} {φ : X → ℝ} :
    IsRelCapTestFun μ x₀ r E φ ↔ Continuous φ ∧ IntegrableOnBalls μ φ ∧ (∀ x ∈ E, 1 ≤ φ x) ∧
      (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0) := Iff.rfl

namespace IsRelCapTestFun
variable {μ : Measure X} {x₀ : X} {r : ℝ} {E E₁ E₂ : Set X} {φ : X → ℝ}
theorem continuous (h : IsRelCapTestFun μ x₀ r E φ) : Continuous φ := h.1
theorem integrableOnBalls (h : IsRelCapTestFun μ x₀ r E φ) : IntegrableOnBalls μ φ := h.2.1
theorem one_le (h : IsRelCapTestFun μ x₀ r E φ) {x : X} (hx : x ∈ E) : 1 ≤ φ x := h.2.2.1 x hx
theorem eq_zero_of_notMem (h : IsRelCapTestFun μ x₀ r E φ) {x : X}
    (hx : x ∉ Metric.ball x₀ (2 * r)) : φ x = 0 := h.2.2.2 x hx
/-- Subset antimonotonicity of admissible test functions. -/
theorem anti_set (h : IsRelCapTestFun μ x₀ r E₂ φ) (hE : E₁ ⊆ E₂) :
    IsRelCapTestFun μ x₀ r E₁ φ :=
  ⟨h.continuous, h.integrableOnBalls, fun _ hx ↦ h.one_le (hE hx),
    fun _ hx ↦ h.eq_zero_of_notMem hx⟩
/-- Clamping `φ` to `[0, 1]` via `x ↦ max 0 (min (φ x) 1)` preserves `IsRelCapTestFun`. -/
theorem max_zero_min_one (h : IsRelCapTestFun μ x₀ r E φ) :
    IsRelCapTestFun μ x₀ r E (fun x ↦ max (0 : ℝ) (min (φ x) 1)) := by
  have hcont : Continuous fun a : ℝ ↦ max (0 : ℝ) (min a 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine ⟨hcont.comp h.continuous, fun y {R} hR ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine Integrable.mono (h.integrableOnBalls y hR)
      (hcont.comp_aestronglyMeasurable (h.integrableOnBalls y hR).aestronglyMeasurable)
      (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using abs_max_zero_min_one_le (φ z))
  · dsimp only; rw [min_eq_right (h.one_le hx), max_eq_right zero_le_one]
  · dsimp only; rw [h.eq_zero_of_notMem hx, min_eq_left zero_le_one, max_self]
/-- The clamped test function `x ↦ max 0 (min (φ x) 1)` equals `1` at every point of `E`. -/
theorem max_zero_min_one_eq_one (h : IsRelCapTestFun μ x₀ r E φ) {x : X} (hx : x ∈ E) :
    max (0 : ℝ) (min (φ x) 1) = 1 := by
  rw [min_eq_right (h.one_le hx), max_eq_right zero_le_one]
end IsRelCapTestFun
/-- The identically zero function is an admissible relative capacity test function for `∅`. -/
theorem isRelCapTestFun_zero_empty (μ : Measure X) (x₀ : X) (r : ℝ) :
    IsRelCapTestFun μ x₀ r ∅ (fun _ ↦ 0) :=
  ⟨continuous_const, fun _ {_} _ ↦ integrableOn_zero, fun _ hx ↦ False.elim hx, fun _ _ ↦ rfl⟩
/-- Pointwise contraction of `fractionalSlobodeckijGrad` under unit-interval clamping (`0 ≤ t`). -/
theorem fractionalSlobodeckijGrad_max_zero_min_one_le (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Set X) (φ : X → ℝ) (x : X) :
    fractionalSlobodeckijGrad μ s t A (fun z ↦ max 0 (min (φ z) 1)) x ≤
      fractionalSlobodeckijGrad μ s t A φ x :=
  fractionalSlobodeckijGrad_comp_le μ s ht A φ
    (fun a b ↦ (abs_max_const_sub_le 0 _ _).trans (abs_min_const_sub_le 1 a b)) x
/-- Integral contraction of `fractionalSlobodeckijGrad ^ p` under clamping (`0 ≤ p`, `0 ≤ t`). -/
theorem setLIntegral_fractionalSlobodeckijGrad_max_zero_min_one_rpow_le (μ : Measure X) (s : ℝ)
    {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (A : Set X) (φ : X → ℝ) :
    ∫⁻ x in A, fractionalSlobodeckijGrad μ s t A (fun z ↦ max 0 (min (φ z) 1)) x ^ p ∂μ ≤
      ∫⁻ x in A, fractionalSlobodeckijGrad μ s t A φ x ^ p ∂μ :=
  lintegral_mono fun x ↦
    ENNReal.rpow_le_rpow (fractionalSlobodeckijGrad_max_zero_min_one_le μ s ht A φ x) hp
/-- Relative fractional capacity $\mathrm{Cp}_{s,p,t}(E, 2B, \Lambda B)$ (`B = Metric.ball x₀ r`),
defined as the infimum of $\int_{\Lambda B} g_{\varphi,s,t,\Lambda B}(x)^p \, d\mu(x)$ over all
admissible test functions `IsRelCapTestFun μ x₀ r E φ`. -/
noncomputable def relFractionalCapacity (μ : Measure X) (s p t Λ : ℝ) (x₀ : X) (r : ℝ)
    (E : Set X) : ℝ≥0∞ :=
  ⨅ (φ : X → ℝ) (_ : IsRelCapTestFun μ x₀ r E φ), ∫⁻ x in Metric.ball x₀ (Λ * r),
    fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ
theorem relFractionalCapacity_def (μ : Measure X) (s p t Λ : ℝ) (x₀ : X) (r : ℝ) :
    relFractionalCapacity μ s p t Λ x₀ r = fun E ↦
      ⨅ (φ : X → ℝ) (_ : IsRelCapTestFun μ x₀ r E φ), ∫⁻ x in Metric.ball x₀ (Λ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ := rfl
@[grind =]
theorem relFractionalCapacity_apply (μ : Measure X) (s p t Λ : ℝ) (x₀ : X) (r : ℝ) (E : Set X) :
    relFractionalCapacity μ s p t Λ x₀ r E =
      ⨅ (φ : X → ℝ) (_ : IsRelCapTestFun μ x₀ r E φ), ∫⁻ x in Metric.ball x₀ (Λ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ := rfl
/-- Upper bound on `relFractionalCapacity` from any admissible test function `φ`. -/
theorem relFractionalCapacity_le_of_isRelCapTestFun {μ : Measure X} {s p t Λ : ℝ} {x₀ : X}
    {r : ℝ} {E : Set X} {φ : X → ℝ} (hφ : IsRelCapTestFun μ x₀ r E φ) :
    relFractionalCapacity μ s p t Λ x₀ r E ≤ ∫⁻ x in Metric.ball x₀ (Λ * r),
      fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ := iInf₂_le φ hφ
/-- Lower bound characterization of `relFractionalCapacity` over all admissible test functions. -/
theorem le_relFractionalCapacity_iff {μ : Measure X} {s p t Λ : ℝ} {x₀ : X} {r : ℝ} {E : Set X}
    {c : ℝ≥0∞} : c ≤ relFractionalCapacity μ s p t Λ x₀ r E ↔
      ∀ φ, IsRelCapTestFun μ x₀ r E φ → c ≤ ∫⁻ x in Metric.ball x₀ (Λ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ := le_iInf₂_iff
/-- Extraction of a nearly optimal admissible test function whenever `relFractionalCapacity < c`. -/
theorem exists_isRelCapTestFun_of_relFractionalCapacity_lt {μ : Measure X} {s p t Λ : ℝ} {x₀ : X}
    {r : ℝ} {E : Set X} {c : ℝ≥0∞} (hc : relFractionalCapacity μ s p t Λ x₀ r E < c) :
    ∃ φ : X → ℝ, IsRelCapTestFun μ x₀ r E φ ∧ ∫⁻ x in Metric.ball x₀ (Λ * r),
      fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ < c := by
  simpa only [relFractionalCapacity_apply, iInf_lt_iff, exists_prop] using hc
/-- Set monotonicity of relative fractional capacity. -/
@[gcongr]
theorem relFractionalCapacity_mono {μ : Measure X} {s p t Λ : ℝ} {x₀ : X} {r : ℝ}
    {E₁ E₂ : Set X} (hE : E₁ ⊆ E₂) :
    relFractionalCapacity μ s p t Λ x₀ r E₁ ≤ relFractionalCapacity μ s p t Λ x₀ r E₂ :=
  le_iInf₂ fun φ hφ ↦ iInf₂_le φ (hφ.anti_set hE)
/-- Empty-set vanishing of relative fractional capacity (`0 < p`, `0 < t`). -/
@[simp]
theorem relFractionalCapacity_empty {s p t Λ : ℝ} (hp : 0 < p) (ht : 0 < t) (μ : Measure X)
    (x₀ : X) (r : ℝ) : relFractionalCapacity μ s p t Λ x₀ r ∅ = 0 := by
  refine le_antisymm ((relFractionalCapacity_le_of_isRelCapTestFun
    (isRelCapTestFun_zero_empty μ x₀ r)).trans ?_) zero_le
  simp_rw [fractionalSlobodeckijGrad_const μ s ht, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
  exact le_rfl
/-- Unit-interval clamping reduction (`0 ≤ p`, `0 ≤ t`): `relFractionalCapacity` equals the infimum
restricted to `[0, 1]`-valued admissible test functions equal to `1` on `E`. -/
theorem relFractionalCapacity_eq_iInf_unitInterval {μ : Measure X} {s p t Λ : ℝ} (hp : 0 ≤ p)
    (ht : 0 ≤ t) (x₀ : X) (r : ℝ) (E : Set X) :
    relFractionalCapacity μ s p t Λ x₀ r E =
      ⨅ (φ : X → ℝ)
        (_ : IsRelCapTestFun μ x₀ r E φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∀ x ∈ E, φ x = 1),
        ∫⁻ x in Metric.ball x₀ (Λ * r),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ :=
  le_antisymm (le_iInf₂ fun φ hφ ↦ iInf₂_le φ hφ.1) (le_iInf₂ fun φ hφ ↦
    (iInf₂_le (fun z ↦ max 0 (min (φ z) 1)) ⟨hφ.max_zero_min_one,
      fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_right _ _)⟩,
      fun _ hx ↦ hφ.max_zero_min_one_eq_one hx⟩).trans
      (setLIntegral_fractionalSlobodeckijGrad_max_zero_min_one_rpow_le μ s hp ht _ φ))
/-- Lower bound criterion for `relFractionalCapacity` via `[0, 1]`-valued test functions. -/
theorem le_relFractionalCapacity_of_unitInterval {μ : Measure X} {s p t Λ : ℝ} (hp : 0 ≤ p)
    (ht : 0 ≤ t) {x₀ : X} {r : ℝ} {E : Set X} {c : ℝ≥0∞}
    (h : ∀ φ, IsRelCapTestFun μ x₀ r E φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x ∈ E, φ x = 1) →
      c ≤ ∫⁻ x in Metric.ball x₀ (Λ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ x ^ p ∂μ) :
    c ≤ relFractionalCapacity μ s p t Λ x₀ r E := by
  rw [relFractionalCapacity_eq_iInf_unitInterval hp ht]; exact le_iInf₂ fun φ ⟨a, b, d⟩ ↦ h φ a b d
end RelativeCapacity

section BallCutoff
variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical radial cutoff $\eta(x) = \max\{0, 1 - \mathrm{dist}(x, \overline{B}(x_0, r)) / r\}$ on
a pseudometric space `X`, equal to `1` on `closedBall x₀ r` and `0` outside `ball x₀ (2 * r)`. -/
noncomputable def ballCutoff (x₀ : X) (r : ℝ) (x : X) : ℝ :=
  max 0 (1 - Metric.infDist x (Metric.closedBall x₀ r) / r)
theorem ballCutoff_def (x₀ : X) (r : ℝ) :
    ballCutoff x₀ r = fun x ↦ max 0 (1 - Metric.infDist x (Metric.closedBall x₀ r) / r) := rfl
@[simp, grind =]
theorem ballCutoff_apply (x₀ : X) (r : ℝ) (x : X) :
    ballCutoff x₀ r x = max 0 (1 - Metric.infDist x (Metric.closedBall x₀ r) / r) := rfl
/-- Continuity of `ballCutoff x₀ r`. -/
theorem continuous_ballCutoff (x₀ : X) (r : ℝ) : Continuous (ballCutoff x₀ r) :=
  continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt _).div_const r))
/-- Nonnegativity `0 ≤ ballCutoff x₀ r x`. -/
theorem ballCutoff_nonneg (x₀ : X) (r : ℝ) (x : X) : 0 ≤ ballCutoff x₀ r x := le_max_left 0 _
/-- Upper bound `ballCutoff x₀ r x ≤ 1` for `0 ≤ r`. -/
theorem ballCutoff_le_one (x₀ : X) {r : ℝ} (hr : 0 ≤ r) (x : X) : ballCutoff x₀ r x ≤ 1 := by
  rw [ballCutoff_apply]
  exact max_le zero_le_one (sub_le_self 1 (div_nonneg Metric.infDist_nonneg hr))
/-- `ballCutoff x₀ r` equals `1` on `Metric.closedBall x₀ r`. -/
theorem ballCutoff_eq_one_of_mem_closedBall {x₀ x : X} {r : ℝ}
    (hx : x ∈ Metric.closedBall x₀ r) : ballCutoff x₀ r x = 1 := by
  rw [ballCutoff_apply, Metric.infDist_zero_of_mem hx, zero_div, sub_zero, max_eq_right zero_le_one]
/-- `ballCutoff x₀ r` equals `1` on `closure (Metric.ball x₀ r)`. -/
theorem ballCutoff_eq_one_of_mem_closure_ball {x₀ x : X} {r : ℝ}
    (hx : x ∈ closure (Metric.ball x₀ r)) : ballCutoff x₀ r x = 1 :=
  ballCutoff_eq_one_of_mem_closedBall (Metric.closure_ball_subset_closedBall hx)
/-- `ballCutoff x₀ r` vanishes outside `Metric.ball x₀ (2 * r)` when `0 < r`. -/
theorem ballCutoff_eq_zero_of_notMem_ball_two_mul {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hx : x ∉ Metric.ball x₀ (2 * r)) : ballCutoff x₀ r x = 0 := by
  have h2r : 2 * r ≤ dist x x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hx)
  have hinf : r ≤ Metric.infDist x (Metric.closedBall x₀ r) :=
    (Metric.le_infDist ⟨x₀, Metric.mem_closedBall_self hr.le⟩).mpr fun y hy ↦ by
      linarith [Metric.mem_closedBall.mp hy, dist_triangle x y x₀]
  have hdiv : 1 ≤ Metric.infDist x (Metric.closedBall x₀ r) / r := (one_le_div hr).mpr hinf
  rw [ballCutoff_apply, max_eq_left (by linarith)]
/-- Global `(1 / r)`-Lipschitz bound `|ballCutoff x₀ r x - ballCutoff x₀ r y| ≤ dist x y / r`. -/
theorem abs_ballCutoff_sub_le (x₀ : X) {r : ℝ} (hr : 0 < r) (x y : X) :
    |ballCutoff x₀ r x - ballCutoff x₀ r y| ≤ dist x y / r := by
  let d : X → ℝ := fun z ↦ Metric.infDist z (Metric.closedBall x₀ r)
  have hd_xy : d x ≤ d y + dist x y := Metric.infDist_le_infDist_add_dist
  have hd_yx : d y ≤ d x + dist y x := Metric.infDist_le_infDist_add_dist
  have hd_abs : |d x - d y| ≤ dist x y :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith [dist_comm x y]⟩
  calc |ballCutoff x₀ r x - ballCutoff x₀ r y|
    _ ≤ |(1 - d x / r) - (1 - d y / r)| := abs_max_const_sub_le 0 _ _
    _ = |d y - d x| / r := by
      rw [show (1 - d x / r) - (1 - d y / r) = (d y - d x) / r by ring, abs_div, abs_of_pos hr]
    _ ≤ dist x y / r := by rw [abs_sub_comm]; exact div_le_div_of_nonneg_right hd_abs hr.le
/-- `ballCutoff x₀ r` (`0 ≤ r`) is integrable on open balls when open balls have finite measure. -/
theorem integrableOnBalls_ballCutoff [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {R : ℝ}, 0 < R → μ (Metric.ball x R) < ∞) (x₀ : X) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOnBalls μ (ballCutoff x₀ r) :=
  IntegrableOnBalls.of_bound hfin (continuous_ballCutoff x₀ r).measurable.aestronglyMeasurable 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_nonneg x₀ r x)]
      exact ballCutoff_le_one x₀ hr x
/-- For `0 < r` and `E ⊆ Metric.closedBall x₀ r`, `ballCutoff x₀ r` satisfies `IsRelCapTestFun`. -/
theorem isRelCapTestFun_ballCutoff [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {R : ℝ}, 0 < R → μ (Metric.ball x R) < ∞) {x₀ : X} {r : ℝ} (hr : 0 < r)
    {E : Set X} (hE : E ⊆ Metric.closedBall x₀ r) :
    IsRelCapTestFun μ x₀ r E (ballCutoff x₀ r) :=
  ⟨continuous_ballCutoff x₀ r, integrableOnBalls_ballCutoff hfin x₀ hr.le,
    fun _ hx ↦ (ballCutoff_eq_one_of_mem_closedBall (hE hx)).symm.le,
    fun _ hx ↦ ballCutoff_eq_zero_of_notMem_ball_two_mul hr hx⟩
end BallCutoff
/-! ### 2. Dyadic Riesz Kernel Bound and Capacity Finiteness -/
section AlphaKernel
/-- Explicit positive constant $C(\alpha, c_D) = c_D (1 - 2^{-\alpha})^{-1}$ (`0 < α`). -/
noncomputable def alphaKernelConst (α : ℝ) (c_D : ℝ≥0) : ℝ≥0 :=
  c_D * Real.toNNReal ((1 - (2 : ℝ) ^ (-α))⁻¹)
theorem alphaKernelConst_def (α : ℝ) (c_D : ℝ≥0) :
    alphaKernelConst α c_D = c_D * Real.toNNReal ((1 - (2 : ℝ) ^ (-α))⁻¹) := rfl
/-- Coercion of `alphaKernelConst α c_D` to `ℝ` when `0 < α`. -/
theorem coe_alphaKernelConst {α : ℝ} (hα : 0 < α) (c_D : ℝ≥0) :
    (alphaKernelConst α c_D : ℝ) = (c_D : ℝ) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  have hlt := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  rw [alphaKernelConst_def, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr (sub_pos.mpr hlt)).le]
/-- Strict positivity of `alphaKernelConst α c_D` when `0 < α` and `0 < c_D`. -/
theorem alphaKernelConst_pos {α : ℝ} (hα : 0 < α) {c_D : ℝ≥0} (hc : 0 < c_D) :
    0 < alphaKernelConst α c_D := by
  rw [← NNReal.coe_pos, coe_alphaKernelConst hα]; have hc' : (0 : ℝ) < c_D := hc
  have hsub := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  positivity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Dyadic annulus Riesz-kernel estimate on open balls (`\label{l.alpha}`, unscaled form). -/
theorem IsOpenBallDoublingWith.setLIntegral_dist_rpow_div_measure_ball_le {c_D : ℝ≥0}
    {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {α : ℝ} (hα : 0 < α) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (dist x y) ^ α / μ (Metric.ball x (dist x y)) ∂μ ≤
      (alphaKernelConst α c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α) := by
  let f : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (dist x y) ^ α / μ (Metric.ball x (dist x y))
  let A : ℕ → Set X := fun j ↦
    Metric.ball x (r / (2 : ℝ) ^ j) \ Metric.ball x (r / (2 : ℝ) ^ (j + 1))
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hind : (Metric.ball x r).indicator f = (⋃ j : ℕ, A j).indicator f := by
    ext y; by_cases hy : y ∈ Metric.ball x r
    · rw [Set.indicator_of_mem hy]
      rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
      · have hy_not : y ∉ ⋃ j : ℕ, A j := by
          simp only [Set.mem_iUnion, A, Set.mem_sdiff, Metric.mem_ball, not_exists, not_and,
            not_not]
          intro j _; rw [dist_comm, ← hd0]; positivity
        rw [Set.indicator_of_notMem hy_not]; simp [f, ← hd0, ENNReal.zero_rpow_of_pos hα]
      · have hex : ∃ j : ℕ, r / (2 : ℝ) ^ (j + 1) ≤ dist x y := by
          obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / dist x y) one_lt_two
          have hk' : r / dist x y < (2 : ℝ) ^ (k + 1) :=
            hk.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k))
          have hr_lt : r < dist x y * (2 : ℝ) ^ (k + 1) := by linarith [(div_lt_iff₀ hd_pos).mp hk']
          exact ⟨k, ((div_lt_iff₀ (by positivity)).mpr hr_lt).le⟩
        let j₀ := Nat.find hex
        have hy_mem : y ∈ ⋃ j : ℕ, A j := Set.mem_iUnion.mpr ⟨j₀, by
          rw [Metric.mem_ball, dist_comm]
          rcases eq_or_ne j₀ 0 with hj0 | hj_pos
          · simpa [hj0, Metric.mem_ball, dist_comm] using hy
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
            simpa [hm] using not_le.mp (Nat.find_min hex (by omega)),
          by simp only [Metric.mem_ball, dist_comm, not_lt]; exact Nat.find_spec hex⟩
        rw [Set.indicator_of_mem hy_mem]
    · have hy_not : y ∉ ⋃ j : ℕ, A j := fun h ↦ by
        rcases Set.mem_iUnion.mp h with ⟨j, hj, -⟩
        exact hy (Metric.ball_subset_ball
          (div_le_self hr.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hj)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy_not]
  have heq_union : ∫⁻ y in Metric.ball x r, f y ∂μ = ∫⁻ y in ⋃ j : ℕ, A j, f y ∂μ := by
    rw [← lintegral_indicator measurableSet_ball, hind,
      lintegral_indicator (MeasurableSet.iUnion hA_meas)]
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hstep : ∀ j : ℕ, ∫⁻ y in A j, f y ∂μ ≤
      (c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * ENNReal.ofReal q ^ j := fun j ↦ by
    let rj : ℝ := r / (2 : ℝ) ^ j; let rj1 : ℝ := r / (2 : ℝ) ^ (j + 1)
    have hrj_pos : 0 < rj := div_pos hr (by positivity)
    have hrj1_pos : 0 < rj1 := div_pos hr (by positivity)
    have h2rj1 : 2 * rj1 = rj := by dsimp [rj, rj1]; rw [pow_succ']; field_simp
    have hpt : ∀ y ∈ A j, f y ≤ ENNReal.ofReal rj ^ α / μ (Metric.ball x rj1) := fun y hy ↦
      ENNReal.div_le_div
        (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (by simpa [dist_comm] using (Metric.mem_ball.mp hy.1).le))
          hα.le)
        (measure_mono (Metric.ball_subset_ball (by simpa [Metric.mem_ball, dist_comm] using hy.2)))
    have hmeas_le : μ (A j) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x rj1) := calc
      μ (A j) ≤ μ (Metric.ball x rj) := measure_mono Set.sdiff_subset
      _ = μ (Metric.ball x (2 * rj1)) := by rw [h2rj1]
      _ ≤ (c_D : ℝ≥0∞) * μ (Metric.ball x rj1) := hD.measure_ball_two_mul_le x hrj1_pos
    have hm0 : μ (Metric.ball x rj1) ≠ 0 := hD.measure_ball_ne_zero x hrj1_pos
    have hmtop : μ (Metric.ball x rj1) ≠ ∞ := hD.measure_ball_ne_top x hrj1_pos
    have hrj_pow : ENNReal.ofReal rj ^ α = ENNReal.ofReal (r ^ α) * ENNReal.ofReal q ^ j := by
      rw [ENNReal.ofReal_rpow_of_pos hrj_pos, ← ENNReal.ofReal_pow hq_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [rj, q]
      rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), ← inv_pow,
        ← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) α,
        Real.rpow_mul (by positivity), Real.rpow_natCast, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
    calc ∫⁻ y in A j, f y ∂μ
      _ ≤ (ENNReal.ofReal rj ^ α / μ (Metric.ball x rj1)) * μ (A j) :=
        (lintegral_mono_ae ((ae_restrict_mem (hA_meas j)).mono hpt)).trans_eq
          (setLIntegral_const _ _)
      _ ≤ (ENNReal.ofReal rj ^ α / μ (Metric.ball x rj1)) *
            ((c_D : ℝ≥0∞) * μ (Metric.ball x rj1)) := by gcongr
      _ = (c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * ENNReal.ofReal q ^ j := by
        rw [ENNReal.div_eq_inv_mul, show (μ (Metric.ball x rj1))⁻¹ * ENNReal.ofReal rj ^ α *
              ((c_D : ℝ≥0∞) * μ (Metric.ball x rj1)) =
            (c_D : ℝ≥0∞) * ENNReal.ofReal rj ^ α *
              ((μ (Metric.ball x rj1))⁻¹ * μ (Metric.ball x rj1)) by ring,
          ENNReal.inv_mul_cancel hm0 hmtop, mul_one, hrj_pow, mul_assoc]
  have hgeom : ∑' j : ℕ, ENNReal.ofReal q ^ j = ENNReal.ofReal ((1 - q)⁻¹) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_pos.le,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1)]
  have hconst : (c_D : ℝ≥0∞) * ENNReal.ofReal ((1 - q)⁻¹) = (alphaKernelConst α c_D : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := alphaKernelConst α c_D), coe_alphaKernelConst hα,
      ENNReal.ofReal_mul c_D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ y in Metric.ball x r, f y ∂μ
    _ ≤ ∑' j : ℕ, ∫⁻ y in A j, f y ∂μ := heq_union.trans_le (lintegral_iUnion_le A f)
    _ ≤ ∑' j : ℕ, ((c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α)) * ENNReal.ofReal q ^ j := by
      gcongr with j; exact hstep j
    _ = (alphaKernelConst α c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α) := by
      rw [ENNReal.tsum_mul_left, hgeom, ← hconst]; ring
/-- Scaled dyadic annulus Riesz-kernel estimate on open balls (`\label{l.alpha}`, `main.tex`
lines 1148–1156): for `0 < α`, `IsOpenBallDoublingWith c_D μ`, `x : X`, and `0 < r`,
`r ^ (-α) * ∫⁻ y in ball x r, dist x y ^ α / μ (ball x (dist x y)) ∂μ ≤ alphaKernelConst α c_D`. -/
theorem IsOpenBallDoublingWith.rpow_neg_mul_setLIntegral_dist_rpow_div_measure_ball_le {c_D : ℝ≥0}
    {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {α : ℝ} (hα : 0 < α) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-α)) * ∫⁻ y in Metric.ball x r,
        ENNReal.ofReal (dist x y) ^ α / μ (Metric.ball x (dist x y)) ∂μ ≤
      (alphaKernelConst α c_D : ℝ≥0∞) := by
  have hcancel : ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal (r ^ α) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  refine (mul_le_mul_right (hD.setLIntegral_dist_rpow_div_measure_ball_le hα x hr) _).trans_eq ?_
  rw [show ENNReal.ofReal (r ^ (-α)) * ((alphaKernelConst α c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ α)) =
    (alphaKernelConst α c_D : ℝ≥0∞) * (ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal (r ^ α)) by ring,
    hcancel, mul_one]
/-- Existential typeclass specialization of `\label{l.alpha}` for `[IsOpenBallDoubling μ]`. -/
theorem IsOpenBallDoubling.exists_alpha_kernel_bound (μ : Measure X) [IsOpenBallDoubling μ]
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal (r ^ (-α)) * ∫⁻ y in Metric.ball x r,
        ENNReal.ofReal (dist x y) ^ α / μ (Metric.ball x (dist x y)) ∂μ ≤ (C : ℝ≥0∞) :=
  let hD := isOpenBallDoublingWith_openBallDoublingConstant μ
  ⟨alphaKernelConst α (openBallDoublingConstant μ), alphaKernelConst_pos hα hD.pos,
    fun x {_} hr ↦ hD.rpow_neg_mul_setLIntegral_dist_rpow_div_measure_ball_le hα x hr⟩
/-- Explicit constant bounding $r^{sp} g_{\eta,s,t,\Lambda B}(x)^p$ on $\Lambda B$ for the
canonical radial cutoff $\eta = \mathrm{ballCutoff}\,x_0\,r$. -/
noncomputable def cutoffGradConst (s p t Λ : ℝ) (c_D : ℝ≥0) : ℝ≥0 :=
  alphaKernelConst (t * (1 - s)) c_D ^ (p / t) * (Real.toNNReal (2 * Λ)) ^ (p * (1 - s))
theorem cutoffGradConst_def (s p t Λ : ℝ) (c_D : ℝ≥0) :
    cutoffGradConst s p t Λ c_D =
      alphaKernelConst (t * (1 - s)) c_D ^ (p / t) * (Real.toNNReal (2 * Λ)) ^ (p * (1 - s)) := rfl
/-- Strict positivity of `cutoffGradConst s p t Λ c_D` when `s < 1`, `0 < t`, `0 < Λ`, `0 < c_D`. -/
theorem cutoffGradConst_pos {s : ℝ} (hs1 : s < 1) (p : ℝ) {t : ℝ} (ht : 0 < t) {Λ : ℝ}
    (hΛ : 0 < Λ) {c_D : ℝ≥0} (hc : 0 < c_D) : 0 < cutoffGradConst s p t Λ c_D :=
  mul_pos (NNReal.rpow_pos (alphaKernelConst_pos (mul_pos ht (sub_pos.mpr hs1)) hc))
    (NNReal.rpow_pos (Real.toNNReal_pos.mpr (by positivity)))
/-- Pointwise fractional Slobodeckij gradient bound on `Metric.ball x₀ (Λ * r)` for
`ballCutoff x₀ r` (`main.tex`, lines 1240–1245). -/
theorem IsOpenBallDoublingWith.fractionalSlobodeckijGrad_ballCutoff_rpow_le {c_D : ℝ≥0}
    {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {s p t Λ : ℝ} (hs1 : s < 1) (hp : 0 < p)
    (ht : 0 < t) (hΛ : 0 < Λ) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball x₀ (Λ * r)) :
    fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) (ballCutoff x₀ r) x ^ p ≤
      (cutoffGradConst s p t Λ c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ (-s * p)) := by
  have hα : 0 < t * (1 - s) := mul_pos ht (sub_pos.mpr hs1)
  have hsub_ball : Metric.ball x₀ (Λ * r) ⊆ Metric.ball x (2 * Λ * r) := fun y hy ↦ by
    rw [Metric.mem_ball] at hx hy ⊢; linarith [dist_triangle_right y x x₀]
  have hpt : ∀ y : X, ‖ballCutoff x₀ r x - ballCutoff x₀ r y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ≤
      ENNReal.ofReal (r ^ (-t)) *
        (ENNReal.ofReal (dist x y) ^ (t * (1 - s)) / μ (Metric.ball x (dist x y))) := fun y ↦ by
    rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
    · have heq : ballCutoff x₀ r x = ballCutoff x₀ r y := by
        have h0 := abs_ballCutoff_sub_le x₀ hr x y; rw [← hd0, zero_div] at h0
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      rw [heq, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos ht, ENNReal.zero_div, ← hd0,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hα, ENNReal.zero_div, mul_zero]
    · have hlip : ‖ballCutoff x₀ r x - ballCutoff x₀ r y‖ₑ ^ t ≤
          ENNReal.ofReal (r ^ (-t)) * ENNReal.ofReal (dist x y) ^ t := by
        have h1 : ‖ballCutoff x₀ r x - ballCutoff x₀ r y‖ₑ ≤ ENNReal.ofReal (dist x y / r) := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_ballCutoff_sub_le x₀ hr x y)
        refine (ENNReal.rpow_le_rpow h1 ht.le).trans_eq ?_
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
          Real.inv_rpow hr.le, Real.rpow_neg hr.le]
      let d := ENNReal.ofReal (dist x y)
      have hd_ne0 : d ^ (s * t) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd_pos) ENNReal.ofReal_ne_top).ne'
      have hd_top : d ^ (s * t) ≠ ∞ := by
        dsimp [d]; rw [ENNReal.ofReal_rpow_of_pos hd_pos]; exact ENNReal.ofReal_ne_top
      have hsplit : d ^ t = d ^ (t * (1 - s)) * d ^ (s * t) := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hd_pos).ne' ENNReal.ofReal_ne_top]
        congr 1; ring
      refine (ENNReal.div_le_div_right hlip _).trans_eq ?_
      rw [hsplit, mul_div_assoc, mul_comm (d ^ (s * t)) (μ _),
        ENNReal.mul_div_mul_right _ _ hd_ne0 hd_top]
  have hinner : ∫⁻ y in Metric.ball x₀ (Λ * r), ‖ballCutoff x₀ r x - ballCutoff x₀ r y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ ≤
      (alphaKernelConst (t * (1 - s)) c_D : ℝ≥0∞) *
        ENNReal.ofReal ((2 * Λ) ^ (t * (1 - s))) * ENNReal.ofReal (r ^ (-s * t)) := by
    refine ((lintegral_mono_set hsub_ball).trans (lintegral_mono hpt)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hD.setLIntegral_dist_rpow_div_measure_ball_le hα x (by positivity))
      _).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hr.le, ENNReal.ofReal_mul (by positivity)]
    have hr_alg : ENNReal.ofReal (r ^ (-t)) * ENNReal.ofReal (r ^ (t * (1 - s))) =
        ENNReal.ofReal (r ^ (-s * t)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]; congr 2; ring
    rw [show ENNReal.ofReal (r ^ (-t)) * ((alphaKernelConst (t * (1 - s)) c_D : ℝ≥0∞) *
          (ENNReal.ofReal ((2 * Λ) ^ (t * (1 - s))) * ENNReal.ofReal (r ^ (t * (1 - s))))) =
        (alphaKernelConst (t * (1 - s)) c_D : ℝ≥0∞) * ENNReal.ofReal ((2 * Λ) ^ (t * (1 - s))) *
          (ENNReal.ofReal (r ^ (-t)) * ENNReal.ofReal (r ^ (t * (1 - s)))) by ring, hr_alg]
  have hpt_pos : 0 < p / t := div_pos hp ht
  have h2Λ_pos : 0 < 2 * Λ := by positivity
  rw [fractionalSlobodeckijGrad_apply, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  refine (ENNReal.rpow_le_rpow hinner hpt_pos.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpt_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hpt_pos.le]
  congr 1
  · rw [cutoffGradConst_def, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hpt_pos.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2Λ_pos _), ← Real.rpow_mul h2Λ_pos.le,
      show t * (1 - s) * (p / t) = p * (1 - s) by field_simp [ht.ne']]
    congr 1; rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, Real.coe_toNNReal _ h2Λ_pos.le]
  · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
      show -s * t * (p / t) = -s * p by field_simp [ht.ne']]
/-- Explicit upper bound on `relFractionalCapacity μ s p t Λ x₀ r E` for any
`E ⊆ Metric.closedBall x₀ r` (`s < 1`, `0 < p`, `0 < t`, `0 < Λ`, `0 < r`). -/
theorem IsOpenBallDoublingWith.relFractionalCapacity_le_mul_measure_ball {c_D : ℝ≥0}
    {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {s p t Λ : ℝ} (hs1 : s < 1) (hp : 0 < p)
    (ht : 0 < t) (hΛ : 0 < Λ) {x₀ : X} {r : ℝ} (hr : 0 < r) {E : Set X}
    (hE : E ⊆ Metric.closedBall x₀ r) :
    relFractionalCapacity μ s p t Λ x₀ r E ≤
      (cutoffGradConst s p t Λ c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ (-s * p)) *
        μ (Metric.ball x₀ (Λ * r)) :=
  (relFractionalCapacity_le_of_isRelCapTestFun
    (isRelCapTestFun_ballCutoff (fun x {_} hR ↦ hD.measure_ball_lt_top x hR) hr hE)).trans <|
    (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun _ hx ↦
      hD.fractionalSlobodeckijGrad_ballCutoff_rpow_le hs1 hp ht hΛ hr hx)).trans_eq
      (setLIntegral_const _ _)
/-- Finiteness of `relFractionalCapacity μ s p t Λ x₀ r E` whenever `E ⊆ Metric.closedBall x₀ r`
(`s < 1`, `0 < p`, `0 < t`, `0 < Λ`, `0 < r`). -/
theorem IsOpenBallDoublingWith.relFractionalCapacity_lt_top {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s p t Λ : ℝ} (hs1 : s < 1) (hp : 0 < p) (ht : 0 < t)
    (hΛ : 0 < Λ) {x₀ : X} {r : ℝ} (hr : 0 < r) {E : Set X} (hE : E ⊆ Metric.closedBall x₀ r) :
    relFractionalCapacity μ s p t Λ x₀ r E < ∞ :=
  (hD.relFractionalCapacity_le_mul_measure_ball hs1 hp ht hΛ hr hE).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      (hD.measure_ball_lt_top x₀ (mul_pos hΛ hr))
end AlphaKernel
/-! ### 3. Fractional Maz'ya Capacitary Poincaré Inequality -/
section MazyaPoincare
/-- Explicit positive constant $C(s, t, p, c_D, c_P, \Lambda)$ in `\label{t.Mazya}`. -/
noncomputable def mazyaCapConst (s t p : ℝ) (c_D c_P : ℝ≥0) (Λ : ℝ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ (p + p / t) *
    (cutoffGradConst s p t Λ c_D * (2 * c_P * (Real.toNNReal Λ) ^ s) ^ p + 1)
theorem mazyaCapConst_def (s t p : ℝ) (c_D c_P : ℝ≥0) (Λ : ℝ) :
    mazyaCapConst s t p c_D c_P Λ = (2 : ℝ≥0) ^ (p + p / t) *
      (cutoffGradConst s p t Λ c_D * (2 * c_P * (Real.toNNReal Λ) ^ s) ^ p + 1) := rfl
/-- Strict positivity of `mazyaCapConst s t p c_D c_P Λ`. -/
theorem mazyaCapConst_pos (s t p : ℝ) (c_D c_P : ℝ≥0) (Λ : ℝ) :
    0 < mazyaCapConst s t p c_D c_P Λ :=
  mul_pos (NNReal.rpow_pos zero_lt_two) (by positivity)
private lemma ennreal_add_rpow_le (a b : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (a + b) ^ r ≤ (2 : ℝ≥0∞) ^ r * (a ^ r + b ^ r) := by
  have hab : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  refine (ENNReal.rpow_le_rpow hab hr.le).trans
    ((ENNReal.mul_rpow_of_nonneg _ _ hr.le).trans_le ?_)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; gcongr; exact le_add_self
  · rw [max_eq_left h]; gcongr; exact le_self_add
private lemma rpow_one_div_setLAverage_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (f : α → ℝ≥0∞) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (⨍⁻ z in s, f z ^ p ∂μ) ^ (1 / p) ≤ (⨍⁻ z in s, f z ^ q ∂μ) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hj := ENNReal.rpow_le_rpow
    (TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict s) (u := fun z ↦ f z ^ p)
      ((one_le_div hp).mpr hpq)) (one_div_nonneg.mpr hq.le)
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀' hq.ne'] at hj
  exact hj.trans_eq (by simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne'])
private lemma rpow_one_div_setLAverage_lt_top_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) {u : α → ℝ} (hu0 : ∀ x, 0 ≤ u x) {M : ℝ} (huM : ∀ x, u x ≤ M) {q : ℝ}
    (hq : 0 < q) : (⨍⁻ x in s, ‖u x‖ₑ ^ q ∂μ) ^ (1 / q) < ∞ := by
  have h1 : ⨍⁻ x in s, ‖u x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal M ^ q := by
    rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul ?_
    refine (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu0 x)]
      exact ENNReal.ofReal_le_ofReal (huM x)) hq.le).trans_eq (setLIntegral_const _ _)
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le)
    (h1.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top)).ne

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
private lemma setLIntegral_enorm_sub_rpow_le_poincare {c_D c_P : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s q p t lam Λ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hΛ : 0 < Λ) (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    {u : X → ℝ} (hu : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x) {M : ℝ} (hu_bdd : ∀ x, u x ≤ M)
    (x₀ : X) {r : ℝ} (hr : 0 < r) :
    let B_Λ := Metric.ball x₀ (Λ * r); let B_lamΛ := Metric.ball x₀ (lam * (Λ * r))
    let u_bar := ((⨍⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ) ^ (1 / q)).toReal
    ∫⁻ x in B_Λ, ‖u_bar - u x‖ₑ ^ p ∂μ ≤
      (((2 * c_P * (Real.toNNReal Λ) ^ s) ^ p : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * p)) *
        ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ := by
  intro B_Λ B_lamΛ u_bar
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq : 1 ≤ q := hp.trans hpq; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hΛr : 0 < Λ * r := mul_pos hΛ hr; have hlam : 1 ≤ lam := hP.2.1
  have hB0 : μ B_Λ ≠ 0 := hD.measure_ball_ne_zero x₀ hΛr
  have hBtop : μ B_Λ ≠ ∞ := hD.measure_ball_ne_top x₀ hΛr
  have hu_balls : IntegrableOnBalls μ u :=
    IntegrableOnBalls.of_bound (fun y {_} hR ↦ hD.measure_ball_lt_top y hR)
      hu.measurable.aestronglyMeasurable M fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg x)]; exact hu_bdd x
  let U : ℝ≥0∞ := (⨍⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ) ^ (1 / q)
  have hU_top : U < ∞ := rpow_one_div_setLAverage_lt_top_of_bdd μ B_Λ hu_nonneg hu_bdd hq_pos
  have hofReal_ubar : ENNReal.ofReal u_bar = U := ENNReal.ofReal_toReal hU_top.ne
  let u_avg : ℝ := ⨍ w in B_Λ, u w ∂μ
  have hu_avg_nonneg : 0 ≤ u_avg := by
    dsimp [u_avg]; rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hu_nonneg)
  have hu_avg_le_U : ‖u_avg‖ₑ ≤ U := by
    have hhold := TauCeti.enorm_setAverage_rpow_le (mu := μ) (f := u) (s := B_Λ) hq
    rw [← ENNReal.div_eq_inv_mul, ← setLAverage_eq] at hhold
    have hr1 := ENNReal.rpow_le_rpow hhold (one_div_nonneg.mpr hq_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hr1
  let ν : Measure X := μ.restrict B_Λ; let q_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hq_enn1 : 1 ≤ q_enn := ENNReal.one_le_ofReal.mpr hq
  have hq_enn0 : q_enn ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hELp : ∀ g : X → ℝ, Continuous g →
      (⨍⁻ x in B_Λ, ‖g x‖ₑ ^ q ∂μ) ^ (1 / q) = eLpNorm g q_enn ν / μ B_Λ ^ (1 / q) := fun g hg ↦ by
    simpa [ν, q_enn, ENNReal.toReal_ofReal hq_pos.le, one_div] using
      TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := ν) hq_enn0 ENNReal.ofReal_ne_top
        hg.measurable.aestronglyMeasurable
  have hμq_ne0 : μ B_Λ ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
  have hμq_top : μ B_Λ ^ (1 / q) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) hBtop
  have heLp_u : eLpNorm u q_enn ν = U * μ B_Λ ^ (1 / q) := by
    dsimp [U]; rw [hELp u hu, ENNReal.div_mul_cancel hμq_ne0 hμq_top]
  have heLp_avg : eLpNorm (fun _ : X ↦ u_avg) q_enn ν = ‖u_avg‖ₑ * μ B_Λ ^ (1 / q) := by
    rw [eLpNorm_const _ hq_enn0 (by simpa [ν] using hB0), Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hq_pos.le]
  have hdiff_const : eLpNorm (fun _ : X ↦ u_avg - u_bar) q_enn ν ≤
      eLpNorm (fun x ↦ u x - u_avg) q_enn ν := by
    have hubar_ge : u_avg ≤ u_bar := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (by rwa [hofReal_ubar, ← Real.eNorm_of_nonneg hu_avg_nonneg])
    have hnorm_sub : ‖u_avg - u_bar‖ₑ = U - ‖u_avg‖ₑ := by
      rw [eNorm_sub_rev, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr hubar_ge),
        ENNReal.ofReal_sub _ hu_avg_nonneg, hofReal_ubar, Real.eNorm_of_nonneg hu_avg_nonneg]
    have htri : eLpNorm u q_enn ν ≤
        eLpNorm (fun x ↦ u x - u_avg) q_enn ν + eLpNorm (fun _ : X ↦ u_avg) q_enn ν := by
      conv_lhs => rw [show u = (fun x : X ↦ u x - u_avg) + fun _ : X ↦ u_avg by ext x; simp]
      exact eLpNorm_add_le hq_enn1
    rw [eLpNorm_const _ hq_enn0 (by simpa [ν] using hB0), Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hq_pos.le, hnorm_sub, ENNReal.sub_mul fun _ _ ↦ hμq_top,
      ← heLp_u, ← heLp_avg]
    exact tsub_le_iff_right.mpr htri
  have hLq_two : (⨍⁻ x in B_Λ, ‖u x - u_bar‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      2 * (⨍⁻ x in B_Λ, ‖u x - u_avg‖ₑ ^ q ∂μ) ^ (1 / q) := by
    rw [hELp (fun x ↦ u x - u_bar) (hu.sub continuous_const),
      hELp (fun x ↦ u x - u_avg) (hu.sub continuous_const), ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    have heq_sub : (fun x : X ↦ u x - u_bar) =
        (fun x : X ↦ u x - u_avg) + fun _ : X ↦ u_avg - u_bar := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq_sub, two_mul]; exact (eLpNorm_add_le hq_enn1).trans (by gcongr)
  have hLp_bound : (⨍⁻ x in B_Λ, ‖u x - u_bar‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      2 * (c_P : ℝ≥0∞) * ENNReal.ofReal ((Λ * r) ^ s) *
        (⨍⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ) ^ (1 / p) := by
    refine (rpow_one_div_setLAverage_rpow_le μ B_Λ (fun x ↦ ‖u x - u_bar‖ₑ) hp_pos hpq).trans ?_
    refine hLq_two.trans ?_; rw [mul_assoc 2, mul_assoc 2]
    exact mul_le_mul_right (hP.2.2 x₀ hΛr hu_balls) 2
  have hΛ_pow_eq : ENNReal.ofReal (Λ ^ s) = (((Real.toNNReal Λ) ^ s : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, Real.coe_toNNReal _ hΛ.le]
  let C_p : ℝ≥0∞ := (((2 * c_P * (Real.toNNReal Λ) ^ s) ^ p : ℝ≥0) : ℝ≥0∞)
  have hrpow_p : ⨍⁻ x in B_Λ, ‖u x - u_bar‖ₑ ^ p ∂μ ≤
      C_p * ENNReal.ofReal (r ^ (s * p)) *
        ⨍⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ := by
    have h1 := ENNReal.rpow_le_rpow hLp_bound hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]; congr 1
    rw [Real.mul_rpow hΛ.le hr.le, ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr s), ← Real.rpow_mul hr.le]; congr 1
    dsimp [C_p]
    rw [hΛ_pow_eq, ENNReal.coe_rpow_of_nonneg _ hp_pos.le, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_ofNat]
  have hB_lamΛ_top : μ B_lamΛ ≠ ∞ :=
    hD.measure_ball_ne_top x₀ (mul_pos (zero_lt_one.trans_le hlam) hΛr)
  have hvol_le : μ B_Λ * ⨍⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ ≤
      ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ := by
    have hμ_le : μ B_Λ ≤ μ B_lamΛ :=
      measure_mono (Metric.ball_subset_ball (le_mul_of_one_le_left hΛr.le hlam))
    exact (by gcongr : _ ≤ μ B_lamΛ * _).trans_eq
      (measure_mul_setLAverage (fun x ↦ fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p) hB_lamΛ_top)
  calc ∫⁻ x in B_Λ, ‖u_bar - u x‖ₑ ^ p ∂μ
    _ = μ B_Λ * ⨍⁻ x in B_Λ, ‖u x - u_bar‖ₑ ^ p ∂μ :=
      (lintegral_congr fun x ↦ by rw [eNorm_sub_rev]).trans
        (measure_mul_setLAverage (fun x ↦ ‖u x - u_bar‖ₑ ^ p) hBtop).symm
    _ ≤ μ B_Λ * (C_p * ENNReal.ofReal (r ^ (s * p)) *
          ⨍⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ) := by gcongr
    _ = C_p * ENNReal.ofReal (r ^ (s * p)) *
          (μ B_Λ * ⨍⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ) := by ring
    _ ≤ C_p * ENNReal.ofReal (r ^ (s * p)) *
          ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ := by gcongr
private lemma fractionalSlobodeckijGrad_sub_mul_ballCutoff_rpow_le {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s p t lam Λ : ℝ} (hs1 : s < 1) (hp : 0 < p) (ht : 0 < t)
    (hΛ : 0 < Λ) (hlam : 1 ≤ lam) (c : ℝ) (u : X → ℝ) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball x₀ (Λ * r)) :
    let B_Λ := Metric.ball x₀ (Λ * r); let B_lamΛ := Metric.ball x₀ (lam * (Λ * r))
    fractionalSlobodeckijGrad μ s t B_Λ (fun z ↦ (c - u z) * ballCutoff x₀ r z) x ^ p ≤
      (2 : ℝ≥0∞) ^ (p + p / t) *
        ((cutoffGradConst s p t Λ c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ (-s * p)) * ‖c - u x‖ₑ ^ p +
          fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p) := by
  intro B_Λ B_lamΛ
  let η : X → ℝ := ballCutoff x₀ r; let ψ : X → ℝ := fun z ↦ (c - u z) * η z
  have hpt_pos : 0 < p / t := div_pos hp ht
  have hsub_lam : B_Λ ⊆ B_lamΛ :=
    Metric.ball_subset_ball (le_mul_of_one_le_left (mul_pos hΛ hr).le hlam)
  let D : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))
  have hD_meas : Measurable D :=
    ((ENNReal.measurable_ofReal.comp (continuous_const.dist continuous_id).measurable).pow_const
      (s * t)).mul ((Monotone.measurable fun _ _ h ↦ measure_mono (Metric.ball_subset_ball h)).comp
        (continuous_const.dist continuous_id).measurable)
  have hf1_meas : Measurable fun y ↦ ‖c - u x‖ₑ ^ t * (‖η x - η y‖ₑ ^ t / D y) :=
    ((((continuous_const.sub (continuous_ballCutoff x₀ r)).measurable.eNorm).pow_const t).div
      hD_meas).const_mul _
  have hdiff_y : ∀ y : X, ‖ψ x - ψ y‖ₑ ^ t / D y ≤
      (2 : ℝ≥0∞) ^ t * (‖c - u x‖ₑ ^ t * (‖η x - η y‖ₑ ^ t / D y) + ‖u x - u y‖ₑ ^ t / D y) :=
    fun y ↦ by
      have hid : ψ x - ψ y = (c - u x) * (η x - η y) + η y * (u y - u x) := by dsimp [ψ]; ring
      have hη_le1 : ‖η y‖ₑ ≤ 1 := by
        rw [Real.eNorm_of_nonneg (ballCutoff_nonneg x₀ r y)]
        exact ENNReal.ofReal_le_one.mpr (ballCutoff_le_one x₀ hr.le y)
      have hnorm : ‖ψ x - ψ y‖ₑ ≤ ‖c - u x‖ₑ * ‖η x - η y‖ₑ + ‖u x - u y‖ₑ := by
        rw [hid]; refine (eNorm_add_le _ _).trans ?_
        rw [eNorm_mul, eNorm_mul, eNorm_sub_rev (u y) (u x)]
        exact add_le_add le_rfl ((mul_le_mul_left hη_le1 _).trans_eq (one_mul _))
      have hrpow_t : ‖ψ x - ψ y‖ₑ ^ t ≤
          (2 : ℝ≥0∞) ^ t * (‖c - u x‖ₑ ^ t * ‖η x - η y‖ₑ ^ t + ‖u x - u y‖ₑ ^ t) :=
        (ENNReal.rpow_le_rpow hnorm ht.le).trans
          ((ennreal_add_rpow_le _ _ ht).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le]))
      refine (ENNReal.div_le_div_right hrpow_t _).trans_eq ?_
      rw [mul_div_assoc, ENNReal.add_div, mul_div_assoc]
  have h2t_top : (2 : ℝ≥0∞) ^ t ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht.le ENNReal.ofNat_ne_top
  have hcu_top : ‖c - u x‖ₑ ^ t ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht.le eNorm_ne_top
  have hint_y : ∫⁻ y in B_Λ, ‖ψ x - ψ y‖ₑ ^ t / D y ∂μ ≤
      (2 : ℝ≥0∞) ^ t * (‖c - u x‖ₑ ^ t * fractionalSlobodeckijGrad μ s t B_Λ η x ^ t +
        fractionalSlobodeckijGrad μ s t B_Λ u x ^ t) := by
    refine (lintegral_mono hdiff_y).trans_eq ?_
    rw [lintegral_const_mul' _ _ h2t_top, lintegral_add_left' hf1_meas.aemeasurable,
      lintegral_const_mul' _ _ hcu_top, ← fractionalSlobodeckijGrad_rpow μ s ht B_Λ η x,
      ← fractionalSlobodeckijGrad_rpow μ s ht B_Λ u x]
  rw [fractionalSlobodeckijGrad_apply, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  calc (∫⁻ y in B_Λ, ‖ψ x - ψ y‖ₑ ^ t / D y ∂μ) ^ (p / t)
    _ ≤ ((2 : ℝ≥0∞) ^ t * (‖c - u x‖ₑ ^ t * fractionalSlobodeckijGrad μ s t B_Λ η x ^ t +
          fractionalSlobodeckijGrad μ s t B_Λ u x ^ t)) ^ (p / t) :=
      ENNReal.rpow_le_rpow hint_y hpt_pos.le
    _ ≤ (2 : ℝ≥0∞) ^ p * ((2 : ℝ≥0∞) ^ (p / t) *
          ((‖c - u x‖ₑ ^ t * fractionalSlobodeckijGrad μ s t B_Λ η x ^ t) ^ (p / t) +
            (fractionalSlobodeckijGrad μ s t B_Λ u x ^ t) ^ (p / t))) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpt_pos.le, ← ENNReal.rpow_mul, mul_div_cancel₀ _ ht.ne']
      exact mul_le_mul_right (ennreal_add_rpow_le _ _ hpt_pos) _
    _ = (2 : ℝ≥0∞) ^ (p + p / t) * (‖c - u x‖ₑ ^ p * fractionalSlobodeckijGrad μ s t B_Λ η x ^ p +
          fractionalSlobodeckijGrad μ s t B_Λ u x ^ p) := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.mul_rpow_of_nonneg _ _ hpt_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_div_cancel₀ _ ht.ne']
    _ ≤ (2 : ℝ≥0∞) ^ (p + p / t) *
          ((cutoffGradConst s p t Λ c_D : ℝ≥0∞) * ENNReal.ofReal (r ^ (-s * p)) * ‖c - u x‖ₑ ^ p +
            fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p) := by
      have hη_bound := hD.fractionalSlobodeckijGrad_ballCutoff_rpow_le hs1 hp ht hΛ hr hx
      have hu_mono := ENNReal.rpow_le_rpow
        (fractionalSlobodeckijGrad_mono_set μ s ht.le hsub_lam u x) hp.le
      rw [mul_comm (‖c - u x‖ₑ ^ p)]; gcongr
private lemma mazya_mul_le_of_nonneg_bdd {c_D c_P : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s q p t lam Λ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hs1 : s < 1) (ht : 1 ≤ t) (hΛ : 0 < Λ)
    (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    {u : X → ℝ} (hu : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x) {M : ℝ} (hu_bdd : ∀ x, u x ≤ M)
    (x₀ : X) {r : ℝ} (hr : 0 < r) :
    relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x : X | u x = 0}) *
        (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      (mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) *
        ∫⁻ x in Metric.ball x₀ (lam * (Λ * r)),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * (Λ * r))) u x ^ p ∂μ := by
  let B_Λ := Metric.ball x₀ (Λ * r); let B_lamΛ := Metric.ball x₀ (lam * (Λ * r))
  let Z := {x : X | u x = 0}
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq; have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsub_lam : B_Λ ⊆ B_lamΛ :=
    Metric.ball_subset_ball (le_mul_of_one_le_left (mul_pos hΛ hr).le hP.2.1)
  let U : ℝ≥0∞ := (⨍⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ) ^ (1 / q)
  rw [show (⨍⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) = U ^ p by
    dsimp [U]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]]
  rcases eq_or_ne U 0 with hU0 | hU_ne0
  · rw [hU0, ENNReal.zero_rpow_of_pos hp_pos, mul_zero]; exact zero_le
  have hU_top : U < ∞ := rpow_one_div_setLAverage_lt_top_of_bdd μ B_Λ hu_nonneg hu_bdd hq_pos
  let u_bar : ℝ := U.toReal
  have hubar_pos : 0 < u_bar := ENNReal.toReal_pos hU_ne0 hU_top.ne
  have hubar_enorm : ‖u_bar‖ₑ = U := by
    rw [Real.eNorm_of_nonneg hubar_pos.le, ENNReal.ofReal_toReal hU_top.ne]
  let φ : X → ℝ := fun z ↦ (1 - u z / u_bar) * ballCutoff x₀ r z
  let ψ : X → ℝ := fun z ↦ (u_bar - u z) * ballCutoff x₀ r z
  have hφ_cont : Continuous φ :=
    (continuous_const.sub (hu.div_const u_bar)).mul (continuous_ballCutoff x₀ r)
  have hφ_test : IsRelCapTestFun μ x₀ r (Metric.closedBall x₀ r ∩ Z) φ := by
    refine ⟨hφ_cont, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · refine IntegrableOnBalls.of_bound (fun y {_} hR ↦ hD.measure_ball_lt_top y hR)
        hφ_cont.measurable.aestronglyMeasurable (1 + M / u_bar) fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ballCutoff_nonneg x₀ r z)]
      have h1 : |1 - u z / u_bar| ≤ 1 + M / u_bar := by
        have hdiv0 : 0 ≤ u z / u_bar := div_nonneg (hu_nonneg z) hubar_pos.le
        have hdivM : u z / u_bar ≤ M / u_bar := div_le_div_of_nonneg_right (hu_bdd z) hubar_pos.le
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) (ballCutoff_le_one x₀ hr.le z)).trans h1
    · change 1 ≤ (1 - u z / u_bar) * ballCutoff x₀ r z
      rw [hz.2, zero_div, sub_zero, one_mul, ballCutoff_eq_one_of_mem_closedBall hz.1]
    · change (1 - u z / u_bar) * ballCutoff x₀ r z = 0
      rw [ballCutoff_eq_zero_of_notMem_ball_two_mul hr hz, mul_zero]
  have hcap_le_ψ : relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ Z) * U ^ p ≤
      ∫⁻ x in B_Λ, fractionalSlobodeckijGrad μ s t B_Λ ψ x ^ p ∂μ := by
    have hψ_scale : ψ = fun z ↦ u_bar * φ z := by ext z; dsimp [ψ, φ]; field_simp [hubar_pos.ne']
    have hgrad_scale : (fun x ↦ fractionalSlobodeckijGrad μ s t B_Λ ψ x ^ p) =
        fun x ↦ U ^ p * fractionalSlobodeckijGrad μ s t B_Λ φ x ^ p := by
      ext x
      rw [hψ_scale, fractionalSlobodeckijGrad_const_mul μ s ht_pos B_Λ u_bar φ x, hubar_enorm,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [hgrad_scale, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hU_top.ne),
      mul_comm]
    exact mul_le_mul_right (relFractionalCapacity_le_of_isRelCapTestFun hφ_test) (U ^ p)
  let K_cut : ℝ≥0∞ := (cutoffGradConst s p t Λ c_D : ℝ≥0∞)
  let C_p : ℝ≥0∞ := (((2 * c_P * (Real.toNNReal Λ) ^ s) ^ p : ℝ≥0) : ℝ≥0∞)
  let J : ℝ≥0∞ := ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ
  have hg1_meas : Measurable fun x ↦ K_cut * ENNReal.ofReal (r ^ (-s * p)) * ‖u_bar - u x‖ₑ ^ p :=
    (((continuous_const.sub hu).measurable.eNorm).pow_const p).const_mul _
  have h2pt_top : (2 : ℝ≥0∞) ^ (p + p / t) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
  have hcut_top : K_cut * ENNReal.ofReal (r ^ (-s * p)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hpoinc_dev : ∫⁻ x in B_Λ, ‖u_bar - u x‖ₑ ^ p ∂μ ≤ C_p * ENNReal.ofReal (r ^ (s * p)) * J :=
    setLIntegral_enorm_sub_rpow_le_poincare hD hp hpq hΛ hP hu hu_nonneg hu_bdd x₀ hr
  have hdom : ∫⁻ x in B_Λ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ ≤ J :=
    lintegral_mono_set hsub_lam
  have hr_cancel : ENNReal.ofReal (r ^ (-s * p)) * ENNReal.ofReal (r ^ (s * p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show -s * p + s * p = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  refine (hcap_le_ψ.trans (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
    fractionalSlobodeckijGrad_sub_mul_ballCutoff_rpow_le hD hs1 hp_pos ht_pos hΛ hP.2.1
      u_bar u hr hx))).trans ?_
  rw [lintegral_const_mul' _ _ h2pt_top, lintegral_add_left' hg1_meas.aemeasurable,
    lintegral_const_mul' _ _ hcut_top]
  refine (by gcongr : _ ≤ (2 : ℝ≥0∞) ^ (p + p / t) *
    (K_cut * ENNReal.ofReal (r ^ (-s * p)) * (C_p * ENNReal.ofReal (r ^ (s * p)) * J) + J)).trans_eq
    ?_
  rw [show K_cut * ENNReal.ofReal (r ^ (-s * p)) * (C_p * ENNReal.ofReal (r ^ (s * p)) * J) =
    K_cut * C_p * (ENNReal.ofReal (r ^ (-s * p)) * ENNReal.ofReal (r ^ (s * p))) * J by ring,
    hr_cancel, mul_one, mazyaCapConst_def, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg (2 : ℝ≥0) (by positivity), ENNReal.coe_ofNat, ENNReal.coe_add,
    ENNReal.coe_mul, ENNReal.coe_one]
  dsimp only [K_cut, C_p, J, B_lamΛ]; ring
/-- Unconditional division-free fractional Maz'ya capacitary Poincaré inequality (`\label{t.Mazya}`,
`main.tex` lines 1180–1299): holds for every continuous `u : X → ℝ` without completeness of `X`
and even when the capacity of `Metric.closedBall x₀ r ∩ {x | u x = 0}` vanishes. -/
theorem SupportsFractionalPoincareWith.relFractionalCapacity_mul_setLAverage_rpow_le
    {c_D c_P : ℝ≥0} {μ : Measure X} {s q p t lam Λ : ℝ}
    (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    (hD : IsOpenBallDoublingWith c_D μ) (hp : 1 ≤ p) (hpq : p ≤ q) (hs1 : s < 1)
    (ht : 1 ≤ t) (hΛ : 2 ≤ Λ) {u : X → ℝ} (hu : Continuous u) (x₀ : X) {r : ℝ} (hr : 0 < r) :
    relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x : X | u x = 0}) *
        (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      (mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) *
        ∫⁻ x in Metric.ball x₀ (lam * (Λ * r)),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * (Λ * r))) u x ^ p ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq; have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hΛ_pos : 0 < Λ := by linarith
  let B_Λ := Metric.ball x₀ (Λ * r); let B_lamΛ := Metric.ball x₀ (lam * (Λ * r))
  have hstep : ∀ k : ℕ,
      relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x : X | u x = 0}) *
        (⨍⁻ x in B_Λ, ‖min |u x| ((k : ℝ) + 1)‖ₑ ^ q ∂μ) ^ (p / q) ≤
      (mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) *
        ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ := fun k ↦ by
    have hZ_eq : {x : X | min |u x| ((k : ℝ) + 1) = 0} = {x : X | u x = 0} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor
      · intro h; rcases min_cases |u x| ((k : ℝ) + 1) with ⟨h0, -⟩ | ⟨h0, -⟩
        · exact abs_eq_zero.mp (h0.symm.trans h)
        · linarith [Nat.cast_nonneg (α := ℝ) k]
      · intro h; simp [h, min_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hgrad_le : ∫⁻ x in B_lamΛ,
        fractionalSlobodeckijGrad μ s t B_lamΛ (fun z ↦ min |u z| ((k : ℝ) + 1)) x ^ p ∂μ ≤
        ∫⁻ x in B_lamΛ, fractionalSlobodeckijGrad μ s t B_lamΛ u x ^ p ∂μ :=
      lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
        (fractionalSlobodeckijGrad_comp_le (Φ := fun a ↦ min |a| ((k : ℝ) + 1)) μ s ht_pos.le
          B_lamΛ u (fun a b ↦ (abs_min_const_sub_le ((k : ℝ) + 1) |a| |b|).trans
            (abs_abs_sub_abs_le_abs_sub a b)) x) hp_pos.le
    have hmaz_k := mazya_mul_le_of_nonneg_bdd (u := fun x ↦ min |u x| ((k : ℝ) + 1)) hD hp hpq
      hs1 ht hΛ_pos hP (hu.abs.min continuous_const)
      (fun _ ↦ le_min (abs_nonneg _) (by positivity)) (fun _ ↦ min_le_right _ _) x₀ hr
    rw [hZ_eq] at hmaz_k; exact hmaz_k.trans (mul_le_mul_right hgrad_le _)
  let g : ℕ → X → ℝ≥0∞ := fun k x ↦ ‖min |u x| ((k : ℝ) + 1)‖ₑ ^ q
  have hg_meas : ∀ k, Measurable (g k) := fun _ ↦
    (((hu.abs.min continuous_const).measurable.eNorm).pow_const q)
  have hg_mono : Monotone g := fun i j hij x ↦ by
    dsimp [g]
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hle : min |u x| ((i : ℝ) + 1) ≤ min |u x| ((j : ℝ) + 1) := min_le_min_left _ hij'
    have h0 : 0 ≤ min |u x| ((i : ℝ) + 1) := le_min (abs_nonneg _) (by positivity)
    refine ENNReal.rpow_le_rpow ?_ hq_pos.le
    rw [Real.eNorm_of_nonneg h0, Real.eNorm_of_nonneg (h0.trans hle)]
    exact ENNReal.ofReal_le_ofReal hle
  have hg_sup : (fun x ↦ ⨆ k : ℕ, g k x) = fun x ↦ ‖u x‖ₑ ^ q := by
    ext x; refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · dsimp [g]; refine ENNReal.rpow_le_rpow ?_ hq_pos.le
      rw [Real.eNorm_of_nonneg (le_min (abs_nonneg _) (by positivity)), Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · let k₀ : ℕ := ⌊|u x|⌋₊
      have heq₀ : g k₀ x = ‖u x‖ₑ ^ q := by
        dsimp [g]
        rw [min_eq_left (Nat.lt_floor_add_one |u x|).le, Real.eNorm_of_nonneg (abs_nonneg _),
          Real.eNorm_eq_ofReal_abs]
      exact heq₀ ▸ le_iSup (fun k ↦ g k x) k₀
  let L : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in B_Λ, g k x ∂μ
  have hL_sup : (⨆ k : ℕ, L k) = ∫⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ := by
    rw [← hg_sup, lintegral_iSup hg_meas hg_mono]
  have hB0 : μ B_Λ ≠ 0 := hD.measure_ball_ne_zero x₀ (mul_pos hΛ_pos hr)
  have hcap_top : relFractionalCapacity μ s p t Λ x₀ r
      (Metric.closedBall x₀ r ∩ {x : X | u x = 0}) < ∞ :=
    hD.relFractionalCapacity_lt_top hs1 hp_pos ht_pos hΛ_pos hr Set.inter_subset_left
  have htend_L : Tendsto L atTop (𝓝 (∫⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ)) :=
    hL_sup ▸ tendsto_atTop_iSup fun i j hij ↦ lintegral_mono (hg_mono hij)
  have htend_avg : Tendsto (fun k ↦ ⨍⁻ x in B_Λ, g k x ∂μ) atTop (𝓝 (⨍⁻ x in B_Λ, ‖u x‖ₑ ^ q ∂μ)) :=
    by
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
      exact ((ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hB0)).tendsto _).comp htend_L
  exact le_of_tendsto' (((ENNReal.continuous_const_mul hcap_top.ne).tendsto _).comp
    ((ENNReal.continuous_rpow_const.tendsto _).comp htend_avg)) hstep
/-- Divided form of the fractional Maz'ya capacitary Poincaré inequality (`\label{t.Mazya}`,
`\eqref{e.fo}`, `main.tex` lines 1180–1197): whenever the relative fractional capacity of
`Metric.closedBall x₀ r ∩ {x | u x = 0}` is strictly positive,
`(⨍⁻_{ΛB} ‖u‖ₑ ^ q) ^ (p / q) ≤ (C / Cp_{s,p,t}(B̄ ∩ Z, 2B, ΛB)) * ∫⁻_{λΛB} g_{u,s,t,λΛB} ^ p`. -/
theorem SupportsFractionalPoincareWith.setLAverage_rpow_le_div_relFractionalCapacity_mul
    {c_D c_P : ℝ≥0} {μ : Measure X} {s q p t lam Λ : ℝ}
    (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    (hD : IsOpenBallDoublingWith c_D μ) (hp : 1 ≤ p) (hpq : p ≤ q) (hs1 : s < 1)
    (ht : 1 ≤ t) (hΛ : 2 ≤ Λ) {u : X → ℝ} (hu : Continuous u) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hcap : 0 < relFractionalCapacity μ s p t Λ x₀ r
      (Metric.closedBall x₀ r ∩ {x : X | u x = 0})) :
    (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      ((mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) /
        relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x : X | u x = 0})) *
        ∫⁻ x in Metric.ball x₀ (lam * (Λ * r)),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * (Λ * r))) u x ^ p ∂μ := by
  let cap := relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x : X | u x = 0})
  have hcap_top : cap < ∞ :=
    hD.relFractionalCapacity_lt_top hs1 (zero_lt_one.trans_le hp) (zero_lt_one.trans_le ht)
      (by linarith) hr Set.inter_subset_left
  have hmul := hP.relFractionalCapacity_mul_setLAverage_rpow_le hD hp hpq hs1 ht hΛ hu x₀ hr
  calc (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q)
    _ = cap⁻¹ * (cap * (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcap.ne' hcap_top.ne, one_mul]
    _ ≤ ((mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) / cap) * ∫⁻ x in Metric.ball x₀ (lam * (Λ * r)),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * (Λ * r))) u x ^ p ∂μ :=
      (mul_le_mul_right hmul cap⁻¹).trans_eq (by rw [ENNReal.div_eq_inv_mul, mul_assoc])
end MazyaPoincare
/-! ### 4. Concrete Instantiation on Euclidean Space -/
section EuclideanInstantiation
/-- Concrete non-vacuity instantiation of the fractional Maz'ya capacitary Poincaré inequality on
`EuclideanSpace ℝ (Fin n)` equipped with Lebesgue `volume` (`1 ≤ q ≤ p ≤ t`, `0 < s < 1`, `2 ≤ Λ`).
-/
theorem mazya_capacitary_poincare_euclideanSpace (n : ℕ) {s q p t Λ : ℝ} (hq : 1 ≤ q)
    (hqp : q ≤ p) (hpt : p ≤ t) (hs0 : 0 < s) (hs1 : s < 1) (hΛ : 2 ≤ Λ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
    let c_D : ℝ≥0 := (2 : ℝ≥0) ^ n; let c_P : ℝ≥0 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
    relFractionalCapacity μ s p t Λ x₀ r (Metric.closedBall x₀ r ∩ {x | u x = 0}) *
        (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      (mazyaCapConst s t p c_D c_P Λ : ℝ≥0∞) * ∫⁻ x in Metric.ball x₀ (Λ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) u x ^ p ∂μ := by
  intro μ c_D c_P
  have hD := isOpenBallDoublingWith_volume_euclideanSpace n
  have hp : 1 ≤ p := hq.trans hqp; have ht : 1 ≤ t := hp.trans hpt
  have hP := hD.supportsFractionalPoincareWith_one hp hp ht (le_min le_rfl hpt) hs0
  have hq_le_p : (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      (⨍⁻ x in Metric.ball x₀ (Λ * r), ‖u x‖ₑ ^ p ∂μ) ^ (p / p) := by
    simpa only [← ENNReal.rpow_mul, one_div_mul_eq_div] using ENNReal.rpow_le_rpow
      (rpow_one_div_setLAverage_rpow_le μ (Metric.ball x₀ (Λ * r)) (fun x ↦ ‖u x‖ₑ)
        (zero_lt_one.trans_le hq) hqp) (zero_lt_one.trans_le hp).le
  exact (mul_le_mul_right hq_le_p _).trans (by simpa only [one_mul] using
    hP.relFractionalCapacity_mul_setLAverage_rpow_le hD hp le_rfl hs1 ht hΛ hu x₀ hr)
end EuclideanInstantiation
end Papers.arxiv_2108_07209
