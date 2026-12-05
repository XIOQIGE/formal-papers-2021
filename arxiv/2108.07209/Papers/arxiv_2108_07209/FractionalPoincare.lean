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
public import Papers.arxiv_2108_07209.Preliminaries

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Fractional Slobodeckij Gradients and Base-Case Fractional Poincaré Inequalities

This module formalizes the second part of Section 2 of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`), developing ball integrability, the localized fractional Slobodeckij
gradient $g_{u,s,t,A}$, the fractional $(s, q, p, t)$-Poincaré inequality on balls, and the
base-case $(s, q, p, t)$-Poincaré inequality for $1 \le q \le \min\{p, t\}$ in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2108_07209.IntegrableOnBalls`: ball integrability for real-valued functions.
* `Papers.arxiv_2108_07209.fractionalSlobodeckijGrad`: localized fractional Slobodeckij gradient
  $g_{u,s,t,A}$.
* `Papers.arxiv_2108_07209.SupportsFractionalPoincareWith`,
  `Papers.arxiv_2108_07209.SupportsFractionalPoincare`: quantitative and existential fractional
  $(s, q, p, t)$-Poincaré inequalities on open balls.
* `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.supportsFractionalPoincareWith_one`,
  `Papers.arxiv_2108_07209.IsOpenBallDoubling.supportsFractionalPoincare_of_le_min`: base-case
  $(s, q, p, t)$-Poincaré inequality for $1 \le q \le \min\{p, t\}$ with $\lambda = 1$.

## Source correspondence

* `main.tex`, Section 2 (`\label{s.preli}`, lines 638–744):
  * Ball integrability, Definition 2.1 (`\label{def.poinc}`, `\eqref{e.poinc}`), and
    $g_{u,s,t,A}$ (lines 638–681): `Papers.arxiv_2108_07209.IntegrableOnBalls`,
    `Papers.arxiv_2108_07209.fractionalSlobodeckijGrad`,
    `Papers.arxiv_2108_07209.SupportsFractionalPoincareWith`,
    `Papers.arxiv_2108_07209.SupportsFractionalPoincare`.
  * Lemma 2.2 (`\label{l.qp}`, lines 694–743):
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.supportsFractionalPoincareWith_one`,
    `Papers.arxiv_2108_07209.IsOpenBallDoubling.supportsFractionalPoincare_of_le_min`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 5. Ball Integrability, Fractional Slobodeckij Gradient, and Poincaré Inequalities -/

section FractionalPoincare

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A real-valued function `u : X → ℝ` is *integrable on balls* (`main.tex`, lines 638–641) if it
is `μ`-integrable on every open ball `Metric.ball x r` of positive radius `0 < r`. -/
def IntegrableOnBalls (μ : Measure X) (u : X → ℝ) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (Metric.ball x r) μ
theorem integrableOnBalls_def (μ : Measure X) (u : X → ℝ) :
    IntegrableOnBalls μ u = (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (Metric.ball x r) μ) := rfl
@[grind =]
theorem integrableOnBalls_iff {μ : Measure X} {u : X → ℝ} :
    IntegrableOnBalls μ u ↔ ∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (Metric.ball x r) μ :=
  Iff.rfl
theorem integrableOnBalls_const {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ∞) (c : ℝ) :
    IntegrableOnBalls μ (fun _ ↦ c) := fun x {_} hr ↦ integrableOn_const (hfin x hr).ne
theorem IntegrableOnBalls.add {μ : Measure X} {u v : X → ℝ} (hu : IntegrableOnBalls μ u)
    (hv : IntegrableOnBalls μ v) : IntegrableOnBalls μ (u + v) :=
  fun x {_} hr ↦ (hu x hr).add (hv x hr)
theorem IntegrableOnBalls.abs {μ : Measure X} {u : X → ℝ} (hu : IntegrableOnBalls μ u) :
    IntegrableOnBalls μ (fun x ↦ |u x|) := fun x {_} hr ↦ (hu x hr).norm
theorem IntegrableOnBalls.of_bound {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ∞) {u : X → ℝ}
    (hu : AEStronglyMeasurable u μ) (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    IntegrableOnBalls μ u :=
  fun x {_} hr ↦ IntegrableOn.of_bound (hfin x hr) hu.restrict M (.of_forall hM)
theorem integrableOnBalls_of_continuous [CompleteSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsOpenBallDoubling μ] {u : X → ℝ} (hu : Continuous u) :
    IntegrableOnBalls μ u := by
  have : ProperSpace X := IsOpenBallDoubling.toProperSpace μ
  intro x r hr
  exact hu.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall x r)
    measurableSet_ball Metric.ball_subset_closedBall
    (IsOpenBallDoubling.measure_ball_lt_top μ x hr).ne

/-- Localized fractional Slobodeckij gradient $g_{u,s,t,A}(x)$ (`main.tex`, line 670). -/
noncomputable def fractionalSlobodeckijGrad (μ : Measure X) (s t : ℝ) (A : Set X) (u : X → ℝ)
    (x : X) : ℝ≥0∞ :=
  (∫⁻ y in A, ‖u x - u y‖ₑ ^ t /
    (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ) ^ (1 / t)
theorem fractionalSlobodeckijGrad_def (μ : Measure X) (s t : ℝ) (A : Set X) (u : X → ℝ) :
    fractionalSlobodeckijGrad μ s t A u = fun x ↦
      (∫⁻ y in A, ‖u x - u y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ) ^ (1 / t) := rfl
@[simp, grind =]
theorem fractionalSlobodeckijGrad_apply (μ : Measure X) (s t : ℝ) (A : Set X) (u : X → ℝ)
    (x : X) : fractionalSlobodeckijGrad μ s t A u x =
      (∫⁻ y in A, ‖u x - u y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ) ^ (1 / t) := rfl
theorem fractionalSlobodeckijGrad_rpow (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 < t) (A : Set X)
    (u : X → ℝ) (x : X) : fractionalSlobodeckijGrad μ s t A u x ^ t =
      ∫⁻ y in A, ‖u x - u y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ := by
  rw [fractionalSlobodeckijGrad_apply, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
    ENNReal.rpow_one]
theorem fractionalSlobodeckijGrad_mono_set (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {A A' : Set X} (hsub : A ⊆ A') (u : X → ℝ) (x : X) :
    fractionalSlobodeckijGrad μ s t A u x ≤ fractionalSlobodeckijGrad μ s t A' u x :=
  ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (one_div_nonneg.mpr ht)
theorem fractionalSlobodeckijGrad_comp_le (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Set X) (u : X → ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ a b : ℝ, |Φ a - Φ b| ≤ |a - b|) (x : X) :
    fractionalSlobodeckijGrad μ s t A (Φ ∘ u) x ≤ fractionalSlobodeckijGrad μ s t A u x := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (one_div_nonneg.mpr ht)
  have hnorm : ‖(Φ ∘ u) x - (Φ ∘ u) y‖ₑ ≤ ‖u x - u y‖ₑ := by
    simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hΦ (u x) (u y))
  gcongr
theorem fractionalSlobodeckijGrad_abs_le (μ : Measure X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Set X) (u : X → ℝ) (x : X) :
    fractionalSlobodeckijGrad μ s t A (fun z ↦ |u z|) x ≤ fractionalSlobodeckijGrad μ s t A u x :=
  fractionalSlobodeckijGrad_comp_le μ s ht A u (fun a b ↦ abs_abs_sub_abs_le_abs_sub a b) x
private lemma measurable_measure_ball_dist [SecondCountableTopology X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] :
    Measurable fun p : X × X ↦ μ (Metric.ball p.1 (dist p.1 p.2)) := by
  have hopen : IsOpen {q : (X × X) × X | dist q.2 q.1.1 < dist q.1.1 q.1.2} :=
    isOpen_lt (continuous_snd.dist (continuous_fst.comp continuous_fst))
      ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst))
  simpa [Metric.ball, Set.preimage] using measurable_measure_prodMk_left hopen.measurableSet
theorem measurable_fractionalSlobodeckijGrad [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] (s t : ℝ) (A : Set X) {u : X → ℝ} (hu : Measurable u) :
    Measurable (fractionalSlobodeckijGrad μ s t A u) := by
  have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
  have : SigmaFinite μ := inferInstance
  have hnum : Measurable fun p : X × X ↦ ‖u p.1 - u p.2‖ₑ ^ t :=
    (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).eNorm).pow_const t
  have hden : Measurable fun p : X × X ↦
      ENNReal.ofReal (dist p.1 p.2) ^ (s * t) * μ (Metric.ball p.1 (dist p.1 p.2)) :=
    ((ENNReal.measurable_ofReal.comp measurable_dist).pow_const (s * t)).mul
      (measurable_measure_ball_dist μ)
  exact ((hnum.div hden).lintegral_prod_right' (ν := μ.restrict A)).pow_const (1 / t)
theorem fractionalSlobodeckijGrad_congr_ae (μ : Measure X) (s t : ℝ) (A : Set X) {u v : X → ℝ}
    (huv : u =ᵐ[μ] v) :
    fractionalSlobodeckijGrad μ s t A u =ᵐ[μ] fractionalSlobodeckijGrad μ s t A v := by
  filter_upwards [huv] with x hx
  simp only [fractionalSlobodeckijGrad_apply]; congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (huv.mono fun y hy ↦ by dsimp only; rw [hx, hy]))
theorem aemeasurable_fractionalSlobodeckijGrad [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] (s t : ℝ) (A : Set X) {u : X → ℝ} (hu : AEMeasurable u μ) :
    AEMeasurable (fractionalSlobodeckijGrad μ s t A u) μ :=
  (measurable_fractionalSlobodeckijGrad μ s t A hu.measurable_mk).aemeasurable.congr
    (fractionalSlobodeckijGrad_congr_ae μ s t A hu.ae_eq_mk).symm

/-- Fractional `(s, q, p, t)`-Poincaré inequality with constants `c_P > 0` and `lam ≥ 1`. -/
def SupportsFractionalPoincareWith (s q p t : ℝ) (c_P : ℝ≥0) (lam : ℝ) (μ : Measure X) : Prop :=
  0 < c_P ∧ 1 ≤ lam ∧ ∀ (x₀ : X) {r : ℝ}, 0 < r → ∀ ⦃u : X → ℝ⦄, IntegrableOnBalls μ u →
    (⨍⁻ x in Metric.ball x₀ r, ‖u x - ⨍ w in Metric.ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
        (⨍⁻ x in Metric.ball x₀ (lam * r),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * r)) u x ^ p ∂μ) ^ (1 / p)
theorem supportsFractionalPoincareWith_def (s q p t : ℝ) (c_P : ℝ≥0) (lam : ℝ) (μ : Measure X) :
    SupportsFractionalPoincareWith s q p t c_P lam μ =
      (0 < c_P ∧ 1 ≤ lam ∧ ∀ (x₀ : X) {r : ℝ}, 0 < r → ∀ ⦃u : X → ℝ⦄, IntegrableOnBalls μ u →
        (⨍⁻ x in Metric.ball x₀ r, ‖u x - ⨍ w in Metric.ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
          (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
            (⨍⁻ x in Metric.ball x₀ (lam * r),
              fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * r)) u x ^ p ∂μ) ^ (1 / p)) :=
  rfl
@[grind =]
theorem supportsFractionalPoincareWith_iff {s q p t : ℝ} {c_P : ℝ≥0} {lam : ℝ} {μ : Measure X} :
    SupportsFractionalPoincareWith s q p t c_P lam μ ↔
      0 < c_P ∧ 1 ≤ lam ∧ ∀ (x₀ : X) {r : ℝ}, 0 < r → ∀ ⦃u : X → ℝ⦄, IntegrableOnBalls μ u →
        (⨍⁻ x in Metric.ball x₀ r, ‖u x - ⨍ w in Metric.ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
          (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
            (⨍⁻ x in Metric.ball x₀ (lam * r),
              fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * r)) u x ^ p ∂μ) ^ (1 / p) :=
  Iff.rfl
/-- `(X, d, μ)` *supports a fractional `(s, q, p, t)`-Poincaré inequality*. -/
def SupportsFractionalPoincare (s q p t : ℝ) (μ : Measure X) : Prop :=
  ∃ (c_P : ℝ≥0) (lam : ℝ), SupportsFractionalPoincareWith s q p t c_P lam μ
theorem supportsFractionalPoincare_def (s q p t : ℝ) (μ : Measure X) :
    SupportsFractionalPoincare s q p t μ =
      ∃ (c_P : ℝ≥0) (lam : ℝ), SupportsFractionalPoincareWith s q p t c_P lam μ := rfl
@[grind =]
theorem supportsFractionalPoincare_iff {s q p t : ℝ} {μ : Measure X} :
    SupportsFractionalPoincare s q p t μ ↔
      ∃ (c_P : ℝ≥0) (lam : ℝ), SupportsFractionalPoincareWith s q p t c_P lam μ := Iff.rfl
theorem SupportsFractionalPoincareWith.supportsFractionalPoincare {s q p t : ℝ} {c_P : ℝ≥0}
    {lam : ℝ} {μ : Measure X} (h : SupportsFractionalPoincareWith s q p t c_P lam μ) :
    SupportsFractionalPoincare s q p t μ := ⟨c_P, lam, h⟩
theorem SupportsFractionalPoincareWith.laverage_lt_top {s q p t : ℝ} {c_P : ℝ≥0} {lam : ℝ}
    {μ : Measure X} (h : SupportsFractionalPoincareWith s q p t c_P lam μ) (x₀ : X) {r : ℝ}
    (hr : 0 < r) {u : X → ℝ} (hu : IntegrableOnBalls μ u)
    (hfin : (⨍⁻ x in Metric.ball x₀ (lam * r),
      fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * r)) u x ^ p ∂μ) ^ (1 / p) < ∞) :
    (⨍⁻ x in Metric.ball x₀ r, ‖u x - ⨍ w in Metric.ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) < ∞ :=
  (h.2.2 x₀ hr hu).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hfin

private lemma rpow_one_div_laverage_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ≥0∞) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    (⨍⁻ z, f z ^ r₁ ∂ν) ^ (1 / r₁) ≤ (⨍⁻ z, f z ^ r₂ ∂ν) ^ (1 / r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  have hj := ENNReal.rpow_le_rpow (TauCeti.rpow_laverage_le_laverage_rpow (μ := ν)
    (u := fun z ↦ f z ^ r₁) ((one_le_div hr₁).mpr hr)) (one_div_nonneg.mpr hr₂.le)
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀' hr₂.ne'] at hj
  exact hj.trans_eq (by simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr₁.ne'])

theorem SupportsFractionalPoincareWith.mono_exp {s q₁ q₂ p₁ p₂ t : ℝ} {c₁ c₂ : ℝ≥0} {lam : ℝ}
    {μ : Measure X} (h : SupportsFractionalPoincareWith s q₂ p₁ t c₁ lam μ)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hc : c₁ ≤ c₂) :
    SupportsFractionalPoincareWith s q₁ p₂ t c₂ lam μ := by
  refine ⟨h.1.trans_le hc, h.2.1, fun x₀ {r} hr u hu ↦ ?_⟩
  refine (rpow_one_div_laverage_rpow_le _ _ hq₁ hq).trans ((h.2.2 x₀ hr hu).trans ?_)
  have hp_le := rpow_one_div_laverage_rpow_le (μ.restrict (Metric.ball x₀ (lam * r)))
    (fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam * r)) u) hp₁ hp
  gcongr

theorem SupportsFractionalPoincare.mono_exp {s q₁ q₂ p₁ p₂ t : ℝ} {μ : Measure X}
    (h : SupportsFractionalPoincare s q₂ p₁ t μ) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) : SupportsFractionalPoincare s q₁ p₂ t μ :=
  let ⟨c_P, lam, hP⟩ := h; ⟨c_P, lam, hP.mono_exp hq₁ hq hp₁ hp le_rfl⟩

theorem SupportsFractionalPoincareWith.mono_lam {s q p t : ℝ} {c_P c_D : ℝ≥0} {lam₁ lam₂ : ℝ}
    {μ : Measure X} (h : SupportsFractionalPoincareWith s q p t c_P lam₁ μ)
    (hD : IsOpenBallDoublingWith c_D μ) (hp : 0 < p) (ht : 0 ≤ t) (hlam : lam₁ ≤ lam₂) :
    ∃ c_P' : ℝ≥0, SupportsFractionalPoincareWith s q p t c_P' lam₂ μ := by
  have hlam₁ : 1 ≤ lam₁ := h.2.1
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  let k : ℕ := Nat.clog 2 (Nat.ceil (lam₂ / lam₁))
  let c_P' : ℝ≥0 := c_P * (c_D ^ k) ^ (1 / p)
  refine ⟨c_P', mul_pos h.1 (NNReal.rpow_pos (pow_pos hD.pos k)), hlam₁.trans hlam,
    fun x₀ {r} hr u hu ↦ ?_⟩
  have hsub : Metric.ball x₀ (lam₁ * r) ⊆ Metric.ball x₀ (lam₂ * r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hlam hr.le)
  have hcov : lam₂ * r ≤ (2 : ℝ) ^ k * (lam₁ * r) := by
    have hpow : lam₂ / lam₁ ≤ (2 : ℝ) ^ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlam₁_pos).mp hpow) hr.le
    linarith
  have hvol : μ (Metric.ball x₀ (lam₂ * r)) ≤ (c_D : ℝ≥0∞) ^ k * μ (Metric.ball x₀ (lam₁ * r)) :=
    (measure_mono (Metric.ball_subset_ball hcov)).trans
      (hD.measure_ball_two_pow_mul_le k x₀ (mul_pos hlam₁_pos hr))
  have havg_le : ⨍⁻ x in Metric.ball x₀ (lam₁ * r),
      fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam₁ * r)) u x ^ p ∂μ ≤
      (c_D : ℝ≥0∞) ^ k * ⨍⁻ x in Metric.ball x₀ (lam₂ * r),
        fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam₂ * r)) u x ^ p ∂μ := by
    refine (setLAverage_mono_ae _ (.of_forall fun x ↦
      ENNReal.rpow_le_rpow (fractionalSlobodeckijGrad_mono_set μ s ht hsub u x) hp.le)).trans
      ((TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub
        (hD.measure_ball_ne_top x₀ (mul_pos (hlam₁_pos.trans_le hlam) hr))).trans ?_)
    have hdiv : μ (Metric.ball x₀ (lam₂ * r)) / μ (Metric.ball x₀ (lam₁ * r)) ≤
        (c_D : ℝ≥0∞) ^ k := ENNReal.div_le_of_le_mul hvol
    gcongr
  have hrpow := (ENNReal.rpow_le_rpow havg_le (one_div_nonneg.mpr hp.le)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le))
  have hc_coe : (c_P' : ℝ≥0∞) = (c_P : ℝ≥0∞) * ((c_D : ℝ≥0∞) ^ k) ^ (1 / p) := by
    change ((c_P * (c_D ^ k) ^ (1 / p) : ℝ≥0) : ℝ≥0∞) = _
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp.le), ENNReal.coe_pow]
  calc (⨍⁻ x in Metric.ball x₀ r, ‖u x - ⨍ w in Metric.ball x₀ r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q)
    _ ≤ (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
          (⨍⁻ x in Metric.ball x₀ (lam₁ * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam₁ * r)) u x ^ p ∂μ) ^ (1 / p) :=
      h.2.2 x₀ hr hu
    _ ≤ (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * (((c_D : ℝ≥0∞) ^ k) ^ (1 / p) *
          (⨍⁻ x in Metric.ball x₀ (lam₂ * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam₂ * r)) u x ^ p ∂μ) ^ (1 / p)) :=
      by gcongr
    _ = (c_P' : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * (⨍⁻ x in Metric.ball x₀ (lam₂ * r),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (lam₂ * r)) u x ^ p ∂μ) ^ (1 / p) := by
      rw [hc_coe]; ring

omit [PseudoMetricSpace X] in
private lemma enorm_sub_setAverage_rpow_le_setLAverage {μ : Measure X} {B : Set X} {u : X → ℝ}
    (hB0 : μ B ≠ 0) (hBtop : μ B ≠ ∞) (hu : IntegrableOn u B μ) {q : ℝ} (hq : 1 ≤ q) (x : X) :
    ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ≤ ⨍⁻ y in B, ‖u x - u y‖ₑ ^ q ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  calc ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q
    _ = ‖(⨍ w in B, u w ∂μ) - u x‖ₑ ^ q := by rw [eNorm_sub_rev]
    _ ≤ (⨍⁻ y in B, ‖u y - u x‖ₑ ∂μ) ^ q := ENNReal.rpow_le_rpow
        (TauCeti.enorm_setAverage_sub_le_setLAverage hu.aestronglyMeasurable hB0 hBtop _) hq0.le
    _ = (⨍⁻ y in B, ‖u x - u y‖ₑ ∂μ) ^ q := by
      congr 1; exact laverage_congr (.of_forall fun y ↦ eNorm_sub_rev (u y) (u x))
    _ ≤ ⨍⁻ y in B, ‖u x - u y‖ₑ ^ q ∂μ :=
      TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict B) hq

/-- Base-case fractional `(s, q, p, t)`-Poincaré inequality (`\label{l.qp}`, `main.tex`
lines 694–743): when `[OpensMeasurableSpace X]`, `1 ≤ q`, `1 ≤ p`, `1 ≤ t`, `q ≤ min p t`, and
`0 < s`, any open-ball doubling measure `IsOpenBallDoublingWith c_D μ` satisfies
`SupportsFractionalPoincareWith s q p t ((2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)) 1 μ`. -/
theorem IsOpenBallDoublingWith.supportsFractionalPoincareWith_one [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {s q p t : ℝ} (hq : 1 ≤ q)
    (hp : 1 ≤ p) (ht : 1 ≤ t) (hq_min : q ≤ min p t) (hs : 0 < s) :
    SupportsFractionalPoincareWith s q p t ((2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)) 1 μ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hst_pos : 0 < s * t := mul_pos hs ht_pos
  have hqp : q ≤ p := hq_min.trans (min_le_left p t)
  have hqt : q ≤ t := hq_min.trans (min_le_right p t)
  let c_P : ℝ≥0 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
  refine ⟨mul_pos (NNReal.rpow_pos zero_lt_two) (NNReal.rpow_pos (pow_pos hD.pos 2)), le_rfl,
    fun x₀ {r} hr u hu ↦ ?_⟩
  rw [one_mul]
  let B : Set X := Metric.ball x₀ r
  have hB0 : μ B ≠ 0 := hD.measure_ball_ne_zero x₀ hr
  have hBtop : μ B ≠ ∞ := hD.measure_ball_ne_top x₀ hr
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 * r) ^ (s * t)) * ((c_D : ℝ≥0∞) ^ 2 * μ B)
  have hK_pos : K ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
    (mul_ne_zero (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hD.pos.ne')) hB0)
  have hinner : ∀ x ∈ B, (⨍⁻ y in B, ‖u x - u y‖ₑ ^ t ∂μ) ^ (1 / t) ≤
      (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * fractionalSlobodeckijGrad μ s t B u x := by
    intro x hx
    have h2B_le : μ (Metric.ball x (2 * r)) ≤ (c_D : ℝ≥0∞) ^ 2 * μ B := by
      have hsub_4 : Metric.ball x (2 * r) ⊆ Metric.ball x₀ ((2 : ℝ) ^ 2 * r) := fun z hz ↦ by
        rw [Metric.mem_ball] at hx hz ⊢; linarith [dist_triangle z x x₀]
      exact (measure_mono hsub_4).trans (hD.measure_ball_two_pow_mul_le 2 x₀ hr)
    have hpt : ∀ y ∈ B, ‖u x - u y‖ₑ ^ t ≤ K * (‖u x - u y‖ₑ ^ t /
        (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y)))) := by
      intro y hy
      by_cases hxy0 : ‖u x - u y‖ₑ = 0
      · simp [hxy0, ENNReal.zero_rpow_of_pos ht_pos]
      · have hpow_ne0 : ‖u x - u y‖ₑ ^ t ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hxy0) eNorm_ne_top).ne'
        rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hd0 | hd_pos
        · rw [← hd0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hst_pos, zero_mul,
            ENNReal.div_zero hpow_ne0, ENNReal.mul_top hK_pos]; exact le_top
        · have hd_lt : dist x y < 2 * r := by
            have hx' := Metric.mem_ball.mp hx; have hy' := Metric.mem_ball.mp hy
            linarith [dist_triangle_right x y x₀]
          let D_xy : ℝ≥0∞ := ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))
          have hDxy_pos : D_xy ≠ 0 := mul_ne_zero
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd_pos) ENNReal.ofReal_ne_top).ne'
            (hD.measure_ball_ne_zero x hd_pos)
          have hDxy_top : D_xy ≠ ∞ := ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hst_pos.le ENNReal.ofReal_ne_top)
            (hD.measure_ball_ne_top x hd_pos)
          have hDxy_le_K : D_xy ≤ K := by
            dsimp [D_xy, K]
            have h1 : ENNReal.ofReal (dist x y) ^ (s * t) ≤
                ENNReal.ofReal ((2 * r) ^ (s * t)) := by
              rw [ENNReal.ofReal_rpow_of_pos hd_pos]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd_pos.le hd_lt.le hst_pos.le)
            have h2 : μ (Metric.ball x (dist x y)) ≤ (c_D : ℝ≥0∞) ^ 2 * μ B :=
              (measure_mono (Metric.ball_subset_ball hd_lt.le)).trans h2B_le
            gcongr
          calc ‖u x - u y‖ₑ ^ t = D_xy * (‖u x - u y‖ₑ ^ t / D_xy) :=
                (ENNReal.mul_div_cancel hDxy_pos hDxy_top).symm
            _ ≤ K * (‖u x - u y‖ₑ ^ t / D_xy) := by gcongr
    have havg_bound : ⨍⁻ y in B, ‖u x - u y‖ₑ ^ t ∂μ ≤
        ENNReal.ofReal ((2 * r) ^ (s * t)) * (c_D : ℝ≥0∞) ^ 2 *
          ∫⁻ y in B, ‖u x - u y‖ₑ ^ t /
            (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ := by
      rw [setLAverage_eq]
      have hK_top : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hBtop)
      have hlint : ∫⁻ y in B, ‖u x - u y‖ₑ ^ t ∂μ ≤ K * ∫⁻ y in B, ‖u x - u y‖ₑ ^ t /
            (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ :=
        (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpt)).trans_eq
          (lintegral_const_mul' K _ hK_top)
      calc (∫⁻ y in B, ‖u x - u y‖ₑ ^ t ∂μ) / μ B
        _ ≤ (K * ∫⁻ y in B, ‖u x - u y‖ₑ ^ t / (ENNReal.ofReal (dist x y) ^ (s * t) *
              μ (Metric.ball x (dist x y))) ∂μ) / μ B := by gcongr
        _ = ENNReal.ofReal ((2 * r) ^ (s * t)) * (c_D : ℝ≥0∞) ^ 2 * ∫⁻ y in B, ‖u x - u y‖ₑ ^ t /
              (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ := by
          dsimp [K]
          rw [show ENNReal.ofReal ((2 * r) ^ (s * t)) * ((c_D : ℝ≥0∞) ^ 2 * μ B) * _ =
            (ENNReal.ofReal ((2 * r) ^ (s * t)) * (c_D : ℝ≥0∞) ^ 2 * ∫⁻ y in B, ‖u x - u y‖ₑ ^ t /
              (ENNReal.ofReal (dist x y) ^ (s * t) * μ (Metric.ball x (dist x y))) ∂μ) * μ B
              by ring, ENNReal.mul_div_cancel_right hB0 hBtop]
    refine (ENNReal.rpow_le_rpow havg_bound (one_div_nonneg.mpr ht_pos.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ht_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ht_pos.le),
      ← fractionalSlobodeckijGrad_apply]
    congr 1
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← Real.rpow_mul (by positivity), mul_assoc, mul_one_div_cancel ht_pos.ne', mul_one,
      Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (r ^ s) *
        ((c_D : ℝ≥0∞) ^ 2) ^ (1 / t) =
      (((2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ s)
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr ht_pos.le),
      ENNReal.coe_rpow_of_nonneg _ hs.le, ENNReal.coe_ofNat, ENNReal.coe_pow,
      ← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    ring
  have hstep_x : ∀ x ∈ B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ≤
      ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * fractionalSlobodeckijGrad μ s t B u x) ^ q :=
    fun x hx ↦ calc ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q
      _ = ((‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q) ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ ((⨍⁻ y in B, ‖u x - u y‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q := by
        have hosc := enorm_sub_setAverage_rpow_le_setLAverage hB0 hBtop (hu x₀ hr) hq x; gcongr
      _ ≤ ((⨍⁻ y in B, ‖u x - u y‖ₑ ^ t ∂μ) ^ (1 / t)) ^ q := by
        have hjt := rpow_one_div_laverage_rpow_le (μ.restrict B) (fun y ↦ ‖u x - u y‖ₑ) hq_pos hqt
        gcongr
      _ ≤ ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * fractionalSlobodeckijGrad μ s t B u x) ^ q := by
        have hin := hinner x hx; gcongr
  calc (⨍⁻ x in B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q)
    _ ≤ (⨍⁻ x in B, ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
          fractionalSlobodeckijGrad μ s t B u x) ^ p ∂μ) ^ (1 / p) := by
      have hmono_x : (⨍⁻ x in B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
          (⨍⁻ x in B, ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
            fractionalSlobodeckijGrad μ s t B u x) ^ q ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow
          (laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono hstep_x))
          (one_div_nonneg.mpr hq_pos.le)
      exact hmono_x.trans (rpow_one_div_laverage_rpow_le (μ.restrict B)
        (fun x ↦ (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) * fractionalSlobodeckijGrad μ s t B u x)
        hq_pos hqp)
    _ = (c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
          (⨍⁻ x in B, fractionalSlobodeckijGrad μ s t B u x ^ p ∂μ) ^ (1 / p) := by
      have hc_top : ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) ^ p ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hp_pos.le
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      have hpull : (fun x ↦ ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
          fractionalSlobodeckijGrad μ s t B u x) ^ p) =
          fun x ↦ ((c_P : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) ^ p *
            fractionalSlobodeckijGrad μ s t B u x ^ p := by
        ext x; exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      rw [hpull, TauCeti.laverage_const_mul hc_top,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Typeclass specialization of the base-case `(s, q, p, t)`-Poincaré inequality (`\label{l.qp}`):
for `1 ≤ q, p, t`, `q ≤ min p t`, and `0 < s`, any `[IsOpenBallDoubling μ]` on an
`[OpensMeasurableSpace X]` satisfies `SupportsFractionalPoincare s q p t μ`. -/
theorem IsOpenBallDoubling.supportsFractionalPoincare_of_le_min [OpensMeasurableSpace X]
    (μ : Measure X) [IsOpenBallDoubling μ] {s q p t : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (hq_min : q ≤ min p t) (hs : 0 < s) : SupportsFractionalPoincare s q p t μ :=
  ((isOpenBallDoublingWith_openBallDoublingConstant μ).supportsFractionalPoincareWith_one
    hq hp ht hq_min hs).supportsFractionalPoincare

end FractionalPoincare

end Papers.arxiv_2108_07209
