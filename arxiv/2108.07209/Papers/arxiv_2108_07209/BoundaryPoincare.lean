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

public import Papers.arxiv_2108_07209.AssouadCodimension
public import Papers.arxiv_2108_07209.CapacityMazya
public import Papers.arxiv_2108_07209.SobolevPoincare

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# Codimension-Capacity Bound and Boundary Fractional Poincaré Inequality

Formalization of Section 4 (`\label{s.capacitary}`, lines 1357–1537) of Dyda, Lehrbäck, and
Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`), using standard Lean axioms:
* Lemma 4.6 (`\label{l.codim}`): `codimCapConst`, `codimCapConst_pos`,
  `IsOpenBallDoublingWith.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity`, and
  `hausdorffContentCodim_le_rpow_mul_relFractionalCapacity`.
* Theorem 4.7 (`\label{t.assouad}`, `\eqref{eq.bdry_poinc}`):
  `SupportsFractionalPoincareWith.exists_boundary_poincare` and
  `SupportsFractionalPoincare.exists_boundary_poincare`.
* Corollary 4.8 (`\label{cor.bdry_poinc}`):
  `IsOpenBallDoublingWith.exists_boundary_poincare_of_le_le`,
  `IsOpenBallDoublingWith.exists_boundary_poincare_of_le_sobolev`,
  `IsOpenBallDoublingWith.exists_boundary_poincare_corollary`, and
  `exists_boundary_poincare_corollary`.
* Non-vacuity instantiations on `(ℝ, volume)` (`E = {0, 1}`) and
  `(EuclideanSpace ℝ (Fin 2), volume)` (`E = {x | x 0 = 0}`):
  `exists_boundary_poincare_pair_zero_one_real`,
  `exists_boundary_poincare_coordZeroHyperplane_fin_two`, and
  `exists_boundary_poincare_corollary_coordZeroHyperplane_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 1. Codimension-Capacity Bound -/

section CodimCapacity

/-- Explicit positive constant $C(s, t, p, \eta, c_R, c_D, \Lambda)$ in `\label{l.codim}`. -/
noncomputable def codimCapConst (s t p η : ℝ) (c_R c_D : ℝ≥0) (Λ : ℝ) : ℝ≥0 :=
  let m₀ := Nat.clog 2 (Nat.ceil (Λ + 1))
  let c_P1 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
  let S_δ := Real.toNNReal ((1 - (2 : ℝ) ^ (-(s * (p - η) / p)))⁻¹)
  let K₀ := S_δ⁻¹ * Real.toNNReal (1 - (c_R : ℝ))
  c_D ^ 3 * (c_D ^ m₀ * c_P1) ^ p * (K₀ ^ p)⁻¹ * Real.toNNReal (Λ ^ (s * (p - η)))

theorem codimCapConst_def (s t p η : ℝ) (c_R c_D : ℝ≥0) (Λ : ℝ) :
    codimCapConst s t p η c_R c_D Λ =
      let m₀ := Nat.clog 2 (Nat.ceil (Λ + 1))
      let c_P1 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
      let S_δ := Real.toNNReal ((1 - (2 : ℝ) ^ (-(s * (p - η) / p)))⁻¹)
      let K₀ := S_δ⁻¹ * Real.toNNReal (1 - (c_R : ℝ))
      c_D ^ 3 * (c_D ^ m₀ * c_P1) ^ p * (K₀ ^ p)⁻¹ * Real.toNNReal (Λ ^ (s * (p - η))) := rfl

/-- Strict positivity of `codimCapConst s t p η c_R c_D Λ` under `\label{l.codim}`. -/
theorem codimCapConst_pos {s : ℝ} (hs0 : 0 < s) {p η : ℝ} (hp : 1 ≤ p) (hηp : η < p)
    {c_R c_D : ℝ≥0} (hcR1 : c_R < 1) (hcD : 0 < c_D) {Λ : ℝ} (hΛ : 2 < Λ) (t : ℝ) :
    0 < codimCapConst s t p η c_R c_D Λ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hδ : 0 < s * (p - η) / p := div_pos (mul_pos hs0 (sub_pos.mpr hηp)) hp0
  have hsub1 : 0 < 1 - (2 : ℝ) ^ (-(s * (p - η) / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
  have hcR1' : (c_R : ℝ) < 1 := hcR1; rw [codimCapConst_def]; positivity

private noncomputable def dyadicCenter {X : Type*} (x₀ x : X) (j : ℕ) : X :=
  if j = 0 then x₀ else x

private noncomputable def dyadicRad (Λ r : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then Λ * r else (2 : ℝ) ^ (-(j : ℤ) + 1) * r

private noncomputable def dyadicBall {X : Type*} [PseudoMetricSpace X] (x₀ x : X) (Λ r : ℝ)
    (j : ℕ) : Set X := Metric.ball (dyadicCenter x₀ x j) (dyadicRad Λ r j)

private lemma dyadicRad_pos {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (j : ℕ) : 0 < dyadicRad Λ r j := by
  by_cases hj : j = 0 <;> simp only [dyadicRad, hj, ↓reduceIte] <;> positivity

private lemma dyadicRad_le {Λ r : ℝ} (hΛ : 2 < Λ) (hr : 0 < r) (j : ℕ) :
    dyadicRad Λ r j ≤ Λ * r := by
  by_cases hj : j = 0
  · simp [dyadicRad, hj]
  · simp only [dyadicRad, hj, ↓reduceIte]
    have hpow1 : (2 : ℝ) ^ (-(j : ℤ) + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    nlinarith

private lemma dyadicBall_subset_base {X : Type*} [PseudoMetricSpace X] {x₀ x : X} {Λ r : ℝ}
    (hx : x ∈ Metric.closedBall x₀ r) (hΛ : 2 < Λ) (hr : 0 < r) (j : ℕ) :
    dyadicBall x₀ x Λ r j ⊆ Metric.ball x₀ (Λ * r) := by
  by_cases hj : j = 0
  · simp [dyadicBall, dyadicCenter, dyadicRad, hj]
  · intro y hy
    simp only [dyadicBall, dyadicCenter, dyadicRad, hj, ↓reduceIte, Metric.mem_ball] at hy ⊢
    have hpow1 : (2 : ℝ) ^ (-(j : ℤ) + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hxx₀ : dist x x₀ ≤ r := Metric.mem_closedBall.mp hx
    linarith [dist_triangle y x x₀, (by nlinarith : dist y x < r), (by nlinarith : 2 * r < Λ * r)]

private lemma dyadicBall_succ_subset {X : Type*} [PseudoMetricSpace X] {x₀ x : X} {Λ r : ℝ}
    (hx : x ∈ Metric.closedBall x₀ r) (hΛ : 2 < Λ) (hr : 0 < r) (j : ℕ) :
    dyadicBall x₀ x Λ r (j + 1) ⊆ dyadicBall x₀ x Λ r j := by
  by_cases hj : j = 0
  · subst hj; simpa [dyadicBall, dyadicCenter, dyadicRad] using dyadicBall_subset_base hx hΛ hr 1
  · simp only [dyadicBall, dyadicCenter, dyadicRad, hj, Nat.succ_ne_zero j, ↓reduceIte]
    exact Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hr.le)

private lemma measure_dyadicBall_le_succ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {x₀ x : X} {Λ r : ℝ}
    (hx : x ∈ Metric.closedBall x₀ r) (hΛ : 2 < Λ) (hr : 0 < r) (j : ℕ) :
    μ (dyadicBall x₀ x Λ r j) ≤
      (c_D : ℝ≥0∞) ^ (Nat.clog 2 (Nat.ceil (Λ + 1))) * μ (dyadicBall x₀ x Λ r (j + 1)) := by
  let m₀ : ℕ := Nat.clog 2 (Nat.ceil (Λ + 1))
  by_cases hj : j = 0
  · subst hj; simp only [dyadicBall, dyadicCenter, dyadicRad, ↓reduceIte]; norm_num
    have hm₀_pow : Λ + 1 ≤ (2 : ℝ) ^ m₀ :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
    have hsub : Metric.ball x₀ (Λ * r) ⊆ Metric.ball x ((2 : ℝ) ^ m₀ * r) := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have hxx₀ : dist x₀ x ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hx
      linarith [dist_triangle y x₀ x, mul_le_mul_of_nonneg_right hm₀_pow hr.le]
    exact (measure_mono hsub).trans (hD.measure_ball_two_pow_mul_le m₀ x hr)
  · simp only [dyadicBall, dyadicCenter, dyadicRad, hj, Nat.succ_ne_zero j, ↓reduceIte]
    rw [show (2 : ℝ) ^ (-(j : ℤ) + 1) * r = 2 * ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ) + 1) * r) by
      rw [show -(j : ℤ) + 1 = 1 + (-((j + 1 : ℕ) : ℤ) + 1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_assoc]]
    have hm₀_ge1 : 1 ≤ m₀ := Nat.clog_pos Nat.one_lt_two (Nat.lt_ceil.mpr (by norm_num; linarith))
    have hc_le : (c_D : ℝ≥0∞) ≤ (c_D : ℝ≥0∞) ^ m₀ := by
      simpa using pow_le_pow_right₀ (ENNReal.one_le_coe_iff.mpr hD.one_le) hm₀_ge1
    exact (hD.measure_ball_two_mul_le x (by positivity)).trans (mul_le_mul_left hc_le _)

private lemma tendsto_setAverage_dyadicBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {φ : X → ℝ} (hφ : Continuous φ) (x₀ x : X) {Λ r : ℝ} (hΛ : 2 < Λ) (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ ⨍ y in dyadicBall x₀ x Λ r k, φ y ∂μ) atTop (𝓝 (φ x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (r / δ) one_lt_two
  refine ⟨N₀ + 2, fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hball_eq : dyadicBall x₀ x Λ r k = Metric.ball x (dyadicRad Λ r k) := by
    simp [dyadicBall, dyadicCenter, hk0]
  have hrad_pos : 0 < dyadicRad Λ r k := dyadicRad_pos (by linarith) hr k
  have hrad_lt : dyadicRad Λ r k < δ := by
    simp only [dyadicRad, hk0, ↓reduceIte]
    rw [show (2 : ℝ) ^ (-(k : ℤ) + 1) = ((2 : ℝ) ^ (k - 1))⁻¹ by
      rw [show -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast],
      inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hδ_pos).mp
      (lt_trans hN₀ (pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (show N₀ < k - 1 by omega)))
    linarith [mul_comm δ ((2 : ℝ) ^ (k - 1))]
  rw [hball_eq, Real.dist_eq]
  have hB0 := hD.measure_ball_ne_zero x hrad_pos; have hBtop := hD.measure_ball_ne_top x hrad_pos
  have hen : ‖(⨍ y in Metric.ball x (dyadicRad Λ r k), φ y ∂μ) - φ x‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
    (TauCeti.enorm_setAverage_sub_le_setLAverage
      hφ.measurable.aestronglyMeasurable.restrict hB0 hBtop (φ x)).trans
      ((laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hδ ((Metric.mem_ball.mp hy).trans hrad_lt)).le)).trans_eq
        (setLAverage_const hB0 hBtop _))
  rw [Real.eNorm_eq_ofReal_abs] at hen
  linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hen]

private lemma one_sub_const_le_enorm_sub_setAverage {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {c_D c_R : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {Λ : ℝ} (hΛ : 2 < Λ)
    (hRD : IsReverseDoublingDecayWith (2 / Λ) c_R μ) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X)) {E : Set X}
    {φ : X → ℝ} (hφ : IsRelCapTestFun μ x₀ r E φ) (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hφE : ∀ y ∈ E, φ y = 1) (hx : x ∈ E) :
    ENNReal.ofReal (1 - (c_R : ℝ)) ≤ ‖φ x - ⨍ y in Metric.ball x₀ (Λ * r), φ y ∂μ‖ₑ := by
  let B₀ : Set X := Metric.ball x₀ (Λ * r); let B₂ : Set X := Metric.ball x₀ (2 * r)
  have hΛr : 0 < Λ * r := mul_pos (by linarith) hr
  have hB0 := hD.measure_ball_ne_zero x₀ hΛr; have hBtop := hD.measure_ball_ne_top x₀ hΛr
  have hφ_ind : φ = B₂.indicator φ := funext fun y ↦ by
    by_cases hy : y ∈ B₂
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hφ.eq_zero_of_notMem hy]
  have hint_le : ∫ y in B₀, φ y ∂μ ≤ (μ B₂).toReal := by
    have h1 := integral_mono_of_nonneg (.of_forall fun y ↦ (hφ01 y).1)
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := hD.measure_ball_ne_top x₀ (mul_pos two_pos hr))))
      (.of_forall fun y ↦ by
        by_cases hy : y ∈ B₂
        · rw [Set.indicator_of_mem hy]; exact (hφ01 y).2
        · rw [Set.indicator_of_notMem hy, hφ.eq_zero_of_notMem hy])
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real] at h1
    have hφ_int : Integrable φ μ := hφ_ind ▸ (integrable_indicator_iff measurableSet_ball).mpr
      (hφ.integrableOnBalls x₀ (mul_pos two_pos hr))
    exact (setIntegral_le_integral hφ_int (.of_forall fun y ↦ (hφ01 y).1)).trans h1
  have havg_le_cR : ⨍ y in B₀, φ y ∂μ ≤ (c_R : ℝ) := by
    rw [setAverage_eq, smul_eq_mul]
    have hμ_pos : 0 < (μ B₀).toReal := ENNReal.toReal_pos hB0 hBtop
    have hrd := hRD.measure_ball_mul_le x₀ hΛr (by simpa [mul_assoc] using hdiam)
    rw [show (2 / Λ) * (Λ * r) = 2 * r by field_simp [(by linarith : Λ ≠ 0)]] at hrd
    have hreal_rd : (μ B₂).toReal ≤ (c_R : ℝ) * (μ B₀).toReal := by
      simpa [ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hBtop) hrd
    exact (mul_le_mul_of_nonneg_left (hint_le.trans hreal_rd) (inv_nonneg.mpr hμ_pos.le)).trans_eq
      (by field_simp [hμ_pos.ne'])
  rw [hφE x hx, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal
    ((by linarith : 1 - (c_R : ℝ) ≤ 1 - ⨍ y in B₀, φ y ∂μ).trans (le_abs_self _))

private lemma exists_dyadic_scale_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {c_D c_R : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    {s t p η Λ : ℝ} (hs0 : 0 < s) (hp : 1 ≤ p) (ht : 1 ≤ t) (hηp : η < p) (hΛ : 2 < Λ)
    (hRD : IsReverseDoublingDecayWith (2 / Λ) c_R μ) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X)) {E : Set X}
    (hE : E ⊆ Metric.closedBall x₀ r) {φ : X → ℝ} (hφ : IsRelCapTestFun μ x₀ r E φ)
    (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) (hφE : ∀ y ∈ E, φ y = 1) {x : X} (hx : x ∈ E) :
    let m₀ := Nat.clog 2 (Nat.ceil (Λ + 1))
    let c_P1 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
    let S_δ := Real.toNNReal ((1 - (2 : ℝ) ^ (-(s * (p - η) / p)))⁻¹)
    let K₀ := S_δ⁻¹ * Real.toNNReal (1 - (c_R : ℝ))
    let C_pt := (c_D ^ m₀ * c_P1) ^ p * (K₀ ^ p)⁻¹ * Real.toNNReal (Λ ^ (s * (p - η)))
    ∃ j : ℕ, μ (dyadicBall x₀ x Λ r j) * ENNReal.ofReal (dyadicRad Λ r j ^ (-(s * η))) ≤
      (C_pt : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) *
        ∫⁻ y in dyadicBall x₀ x Λ r j,
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ y ^ p ∂μ := by
  intro m₀ c_P1 S_δ K₀ C_pt
  let B₀ : Set X := Metric.ball x₀ (Λ * r); let δ : ℝ := s * (p - η) / p
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hΛ0 : 0 < Λ := by linarith
  have hδ : 0 < δ := div_pos (mul_pos hs0 (sub_pos.mpr hηp)) hp0
  have hP1 := hD.supportsFractionalPoincareWith_one le_rfl hp ht (le_min hp ht) hs0
  let a : ℕ → ℝ := fun j ↦ ⨍ y in dyadicBall x₀ x Λ r j, φ y ∂μ
  let rhsSeq : ℕ → ℝ≥0∞ := fun j ↦ ((c_D ^ m₀ * c_P1 : ℝ≥0) : ℝ≥0∞) *
    ENNReal.ofReal (dyadicRad Λ r j ^ s) *
      (⨍⁻ y in dyadicBall x₀ x Λ r j, fractionalSlobodeckijGrad μ s t B₀ φ y ^ p ∂μ) ^ (1 / p)
  have hstep : ∀ j : ℕ, ‖a (j + 1) - a j‖ₑ ≤ rhsSeq j := fun j ↦ by
    have hrj := dyadicRad_pos hΛ0 hr j; have hrj1 := dyadicRad_pos hΛ0 hr (j + 1)
    have hmeas_div : μ (dyadicBall x₀ x Λ r j) / μ (dyadicBall x₀ x Λ r (j + 1)) ≤
        (c_D : ℝ≥0∞) ^ m₀ :=
      ENNReal.div_le_of_le_mul (measure_dyadicBall_le_succ hD (hE hx) hΛ hr j)
    have havg1 := TauCeti.enorm_setAverage_sub_le_of_subset (dyadicBall_succ_subset (hE hx) hΛ hr j)
      (hD.measure_ball_ne_zero _ hrj1) (hD.measure_ball_ne_top _ hrj)
      hφ.continuous.measurable.aestronglyMeasurable.restrict (a j)
    have hpoinc : ⨍⁻ y in dyadicBall x₀ x Λ r j, ‖φ y - a j‖ₑ ∂μ ≤
        (c_P1 : ℝ≥0∞) * ENNReal.ofReal (dyadicRad Λ r j ^ s) *
          (⨍⁻ y in dyadicBall x₀ x Λ r j,
            fractionalSlobodeckijGrad μ s t B₀ φ y ^ p ∂μ) ^ (1 / p) := by
      have hp1 := hP1.2.2 (dyadicCenter x₀ x j) hrj hφ.integrableOnBalls
      simp only [ENNReal.rpow_one, one_div_one, one_mul] at hp1
      refine hp1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (laverage_mono_ae (.of_forall fun y ↦
        ENNReal.rpow_le_rpow (fractionalSlobodeckijGrad_mono_set μ s ht0.le
          (dyadicBall_subset_base (hE hx) hΛ hr j) φ y) hp0.le)) (one_div_nonneg.mpr hp0.le)) _)
    refine (havg1.trans (mul_le_mul' hmeas_div hpoinc)).trans_eq ?_
    dsimp only [rhsSeq, c_P1]; simp only [ENNReal.coe_mul, ENNReal.coe_pow]; ring
  have htel : ENNReal.ofReal (1 - (c_R : ℝ)) ≤ ∑' j : ℕ, rhsSeq j := by
    have hlim : Tendsto (fun k : ℕ ↦ ‖a k - a 0‖ₑ) atTop (𝓝 ‖φ x - a 0‖ₑ) :=
      ((continuous_eNorm.comp (continuous_id.sub continuous_const)).tendsto _).comp
        (tendsto_setAverage_dyadicBall hD hφ.continuous x₀ x hΛ hr)
    have hpart : ∀ k : ℕ, ‖a k - a 0‖ₑ ≤ ∑' j : ℕ, ‖a (j + 1) - a j‖ₑ := fun k ↦ by
      rw [← Finset.sum_range_sub a k]
      exact (eNorm_sum_le (Finset.range k) _).trans (sum_le_tsum (Finset.range k))
    have h1 := one_sub_const_le_enorm_sub_setAverage hD hΛ hRD hr hdiam hφ hφ01 hφE hx
    have ha0 : a 0 = ⨍ y in B₀, φ y ∂μ := by simp [a, B₀, dyadicBall, dyadicCenter, dyadicRad]
    rw [← ha0] at h1; exact h1.trans ((le_of_tendsto' hlim hpart).trans (tsum_le_tsum hstep))
  let q_δ : ℝ := (2 : ℝ) ^ (-δ)
  have hq_pos : 0 < q_δ := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q_δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  let lhsSeq : ℕ → ℝ≥0∞ := fun j ↦ (K₀ : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ))
  have hcR1' : (c_R : ℝ) < 1 := hRD.const_lt_one
  have hK0_sum : ∑' j : ℕ, lhsSeq j = ENNReal.ofReal (1 - (c_R : ℝ)) := by
    have hgeom : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) = (S_δ : ℝ≥0∞) := by
      have hpow_eq : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) = ENNReal.ofReal q_δ ^ j :=
        fun j ↦ by
          rw [← ENNReal.ofReal_pow hq_pos.le]; congr 1; dsimp [q_δ]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul zero_le_two]; ring_nf
      simp_rw [hpow_eq, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hq_pos.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1),
        ← ENNReal.ofReal_coe_nnreal]
      congr 1; exact (Real.coe_toNNReal _ (inv_pos.mpr (sub_pos.mpr hq_lt1)).le).symm
    have hS_pos : 0 < S_δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hq_lt1))
    dsimp only [lhsSeq, K₀]
    rw [ENNReal.tsum_mul_left, hgeom, ENNReal.coe_mul, mul_comm (↑(S_δ⁻¹) : ℝ≥0∞), mul_assoc,
      ← ENNReal.coe_mul, inv_mul_cancel₀ hS_pos.ne', ENNReal.coe_one, mul_one,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sub_pos.mpr hcR1').le]
  have hex_j : ∃ j : ℕ, lhsSeq j ≤ rhsSeq j := by
    by_contra hall; push Not at hall
    have hsplit : lhsSeq 0 + ∑' j : ℕ, lhsSeq (j + 1) = ∑' j : ℕ, lhsSeq j := by
      have hshift : ∀ j : ℕ, lhsSeq (j + 1) = ENNReal.ofReal q_δ * lhsSeq j := fun j ↦ by
        dsimp only [lhsSeq]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal q_δ) (↑K₀ : ℝ≥0∞), mul_assoc (↑K₀ : ℝ≥0∞),
          ← ENNReal.ofReal_mul hq_pos.le]; dsimp only [q_δ]
        rw [← Real.rpow_add zero_lt_two]; congr 3; push_cast; ring
      have hl0 : lhsSeq 0 = ENNReal.ofReal ((1 - q_δ) * (1 - (c_R : ℝ))) := by
        dsimp only [lhsSeq, K₀, S_δ, q_δ, δ]
        rw [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
          ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
          Real.coe_toNNReal _ (inv_pos.mpr (sub_pos.mpr hq_lt1)).le, inv_inv,
          Real.coe_toNNReal _ (sub_pos.mpr hcR1').le, ENNReal.ofReal_mul (sub_pos.mpr hq_lt1).le]
      simp_rw [hshift]; rw [ENNReal.tsum_mul_left, hK0_sum, hl0, ← ENNReal.ofReal_mul hq_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg (sub_pos.mpr hq_lt1).le (sub_pos.mpr hcR1').le)
          (mul_nonneg hq_pos.le (sub_pos.mpr hcR1').le)]
      congr 1; ring
    have hsum_le : ∑' j : ℕ, rhsSeq j ≤ rhsSeq 0 + ∑' j : ℕ, lhsSeq (j + 1) := by
      rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun n ↦ ?_
      cases n with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ']
        exact (add_le_add_left ((Finset.sum_le_sum fun j _ ↦ (hall (j + 1)).le).trans
          (sum_le_tsum (Finset.range m))) (rhsSeq 0)).trans_eq (add_comm _ _)
    have htail_top : ∑' j : ℕ, lhsSeq (j + 1) ≠ ∞ :=
      ne_top_of_le_ne_top (hK0_sum ▸ ENNReal.ofReal_ne_top) (by rw [← hsplit]; exact le_add_self)
    have hlt := ENNReal.add_lt_add_right htail_top (hall 0)
    rw [hsplit] at hlt; exact absurd (htel.trans_lt (hsum_le.trans_lt hlt)) (by rw [hK0_sum]; simp)
  obtain ⟨j, hj⟩ := hex_j; refine ⟨j, ?_⟩
  let Bj := dyadicBall x₀ x Λ r j; let rj := dyadicRad Λ r j
  let G : ℝ≥0∞ := ((c_D ^ m₀ * c_P1 : ℝ≥0) : ℝ≥0∞) ^ p *
    ∫⁻ y in Bj, fractionalSlobodeckijGrad μ s t B₀ φ y ^ p ∂μ
  let Λp : ℝ≥0∞ := ((Real.toNNReal (Λ ^ (s * (p - η))) : ℝ≥0) : ℝ≥0∞)
  have hrj : 0 < rj := dyadicRad_pos hΛ0 hr j
  have hp_pow := ENNReal.rpow_le_rpow hj hp0.le
  dsimp only [lhsSeq, rhsSeq] at hp_pow
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, setLAverage_eq] at hp_pow
  have hmul_B : (K₀ : ℝ≥0∞) ^ p * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ^ p * μ Bj ≤
      ENNReal.ofReal (rj ^ s) ^ p * G :=
    (mul_le_mul_left hp_pow (μ Bj)).trans_eq (by
      dsimp only [G, Bj, rj, dyadicBall]
      rw [mul_assoc _ _ (μ (Metric.ball (dyadicCenter x₀ x j) (dyadicRad Λ r j))),
        ENNReal.div_mul_cancel (hD.measure_ball_ne_zero _ hrj) (hD.measure_ball_ne_top _ hrj)]
      ring)
  have hrj_cancel : ENNReal.ofReal (rj ^ s) ^ p * ENNReal.ofReal (rj ^ (-s * p)) = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hrj _), ← Real.rpow_mul hrj.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hrj.le _), ← Real.rpow_add hrj,
      show s * p + -s * p = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have hscale_real : (Λ ^ (s * (p - η)))⁻¹ * (r ^ (-(s * (p - η))) * rj ^ (-(s * η))) ≤
      (2 : ℝ) ^ (-(j : ℝ) * δ * p) * rj ^ (-s * p) := by
    have hspη : 0 ≤ s * (p - η) := mul_nonneg hs0.le (sub_nonneg.mpr hηp.le)
    rw [show -(j : ℝ) * δ * p = -(j : ℝ) * (s * (p - η)) by dsimp [δ]; field_simp [hp0.ne']]
    by_cases hj0 : j = 0
    · subst hj0
      rw [show rj = Λ * r by simp [rj, dyadicRad], Nat.cast_zero, neg_zero, zero_mul,
        Real.rpow_zero, one_mul, Real.mul_rpow hΛ0.le hr.le, Real.mul_rpow hΛ0.le hr.le,
        ← Real.rpow_neg hΛ0.le]
      refine le_of_eq ?_
      calc Λ ^ (-(s * (p - η))) * (r ^ (-(s * (p - η))) * (Λ ^ (-(s * η)) * r ^ (-(s * η))))
        _ = (Λ ^ (-(s * (p - η))) * Λ ^ (-(s * η))) *
              (r ^ (-(s * (p - η))) * r ^ (-(s * η))) := by ring
        _ = Λ ^ (-s * p) * r ^ (-s * p) := by
          rw [← Real.rpow_add hΛ0, ← Real.rpow_add hr,
            show -(s * (p - η)) + -(s * η) = -s * p by ring]
    · have h2_eq : (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ)⁻¹ * (rj / r) := by
        rw [show rj = (2 : ℝ) ^ (-(j : ℤ) + 1) * r by simp [rj, dyadicRad, hj0],
          ← Real.rpow_intCast (2 : ℝ) (-(j : ℤ) + 1), Int.cast_add, Int.cast_neg, Int.cast_natCast,
          Int.cast_one, Real.rpow_add zero_lt_two, Real.rpow_one]; field_simp [hr.ne']
      have hpow_2 : (2 : ℝ) ^ (-(j : ℝ) * (s * (p - η))) =
          (2 : ℝ) ^ (-(s * (p - η))) * rj ^ (s * (p - η)) * r ^ (-(s * (p - η))) := by
        rw [Real.rpow_mul zero_le_two, h2_eq, Real.mul_rpow (by norm_num) (by positivity),
          Real.div_rpow hrj.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
      have hΛ_le2 : (Λ ^ (s * (p - η)))⁻¹ ≤ (2 : ℝ) ^ (-(s * (p - η))) := by
        rw [Real.rpow_neg zero_le_two]
        exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
          (Real.rpow_le_rpow zero_le_two hΛ.le hspη)
      rw [hpow_2]
      refine (mul_le_mul_of_nonneg_right hΛ_le2 (by positivity)).trans_eq ?_
      rw [show rj ^ (-(s * η)) = rj ^ (s * (p - η)) * rj ^ (-s * p) by
        rw [← Real.rpow_add hrj]; congr 1; ring]; ring
  have hK0_pos : 0 < K₀ := mul_pos
    (inv_pos.mpr (Real.toNNReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hq_lt1))))
    (Real.toNNReal_pos.mpr (sub_pos.mpr hcR1'))
  have hK0p_ne0 : ((K₀ ^ p : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos hK0_pos).ne'
  have hscale_enn :
      Λp⁻¹ * (ENNReal.ofReal (r ^ (-(s * (p - η)))) * ENNReal.ofReal (rj ^ (-(s * η)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ^ p * ENNReal.ofReal (rj ^ (-s * p)) := by
    dsimp only [Λp]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two,
      ← ENNReal.coe_inv (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hΛ0 _)).ne',
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, Real.coe_toNNReal _ (Real.rpow_nonneg hΛ0.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hscale_real
  let A_coeff : ℝ≥0∞ := ((K₀ ^ p : ℝ≥0) : ℝ≥0∞) * Λp⁻¹
  have hcomb : A_coeff * (ENNReal.ofReal (r ^ (-(s * (p - η)))) *
      (μ Bj * ENNReal.ofReal (rj ^ (-(s * η))))) ≤ G := by
    have h1 : A_coeff * (ENNReal.ofReal (r ^ (-(s * (p - η)))) *
        (μ Bj * ENNReal.ofReal (rj ^ (-(s * η))))) ≤
        ((K₀ : ℝ≥0∞) ^ p * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ^ p * μ Bj) *
          ENNReal.ofReal (rj ^ (-s * p)) := by
      calc _ = (K₀ : ℝ≥0∞) ^ p * (Λp⁻¹ * (ENNReal.ofReal (r ^ (-(s * (p - η)))) *
              ENNReal.ofReal (rj ^ (-(s * η))))) * μ Bj := by
            dsimp only [A_coeff]; rw [ENNReal.coe_rpow_of_nonneg _ hp0.le]; ring
        _ ≤ (K₀ : ℝ≥0∞) ^ p * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ^ p *
              ENNReal.ofReal (rj ^ (-s * p))) * μ Bj := by gcongr
        _ = _ := by ring
    exact (h1.trans (mul_le_mul_left hmul_B _)).trans_eq (by
      rw [mul_assoc, mul_comm G, ← mul_assoc, hrj_cancel, one_mul])
  have hr_cancel :
      ENNReal.ofReal (r ^ (s * (p - η))) * ENNReal.ofReal (r ^ (-(s * (p - η)))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hA_ne0 : A_coeff ≠ 0 := mul_ne_zero hK0p_ne0 (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  have hA_top : A_coeff ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr
      (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hΛ0 _)).ne'))
  calc μ Bj * ENNReal.ofReal (rj ^ (-(s * η)))
    _ = (A_coeff⁻¹ * ENNReal.ofReal (r ^ (s * (p - η)))) *
          (A_coeff * (ENNReal.ofReal (r ^ (-(s * (p - η)))) *
            (μ Bj * ENNReal.ofReal (rj ^ (-(s * η)))))) := by
      calc _ = (A_coeff⁻¹ * A_coeff) * (ENNReal.ofReal (r ^ (s * (p - η))) *
              ENNReal.ofReal (r ^ (-(s * (p - η))))) *
              (μ Bj * ENNReal.ofReal (rj ^ (-(s * η)))) := by
            rw [ENNReal.inv_mul_cancel hA_ne0 hA_top, hr_cancel, one_mul, one_mul]
        _ = _ := by ring
    _ ≤ (A_coeff⁻¹ * ENNReal.ofReal (r ^ (s * (p - η)))) * G := mul_le_mul_right hcomb _
    _ = (C_pt : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) *
          ∫⁻ y in Bj, fractionalSlobodeckijGrad μ s t B₀ φ y ^ p ∂μ := by
      dsimp only [C_pt, A_coeff, Λp, G, c_P1]
      rw [ENNReal.mul_inv (Or.inl hK0p_ne0) (Or.inl ENNReal.coe_ne_top), inv_inv]
      simp only [ENNReal.coe_mul, ENNReal.coe_inv (NNReal.rpow_pos hK0_pos).ne',
        ENNReal.coe_rpow_of_nonneg _ hp0.le]; ring

private lemma hausdorffContentCodim_le_of_isRelCapTestFun {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {c_D c_R : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s t p η Λ : ℝ} (hs0 : 0 < s) (hp : 1 ≤ p) (ht : 1 ≤ t)
    (hη0 : 0 ≤ η) (hηp : η < p) (hΛ : 2 < Λ) (hRD : IsReverseDoublingDecayWith (2 / Λ) c_R μ)
    {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X)) {E : Set X}
    (hE : E ⊆ Metric.closedBall x₀ r) {φ : X → ℝ} (hφ : IsRelCapTestFun μ x₀ r E φ)
    (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) (hφE : ∀ y ∈ E, φ y = 1) :
    hausdorffContentCodim μ (s * η) (5 * Λ * r) E ≤
      (codimCapConst s t p η c_R c_D Λ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) *
        ∫⁻ y in Metric.ball x₀ (Λ * r),
          fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ y ^ p ∂μ := by
  classical
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : TopologicalSpace.SeparableSpace X := IsOpenBallDoubling.toSeparableSpace μ
  have hΛ0 : 0 < Λ := by linarith
  let C₀ : ℝ≥0∞ := (codimCapConst s t p η c_R c_D Λ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η)))
  let J : Set X → ℝ≥0∞ := fun S ↦
    ∫⁻ z in S, fractionalSlobodeckijGrad μ s t (Metric.ball x₀ (Λ * r)) φ z ^ p ∂μ
  have hhex : ∀ x : E, ∃ j : ℕ,
      μ (dyadicBall x₀ x.1 Λ r j) * ENNReal.ofReal (dyadicRad Λ r j ^ (-(s * η))) ≤
        (((codimCapConst s t p η c_R c_D Λ / c_D ^ 3 : ℝ≥0) : ℝ≥0∞)) *
          ENNReal.ofReal (r ^ (s * (p - η))) * J (dyadicBall x₀ x.1 Λ r j) := fun x ↦ by
    obtain ⟨j, hj⟩ :=
      exists_dyadic_scale_bound hD hs0 hp ht hηp hΛ hRD hr hdiam hE hφ hφ01 hφE x.2
    refine ⟨j, hj.trans_eq ?_⟩; congr 2; dsimp only [codimCapConst]
    rw [mul_assoc (c_D ^ 3), mul_assoc (c_D ^ 3), mul_div_cancel_left₀ _ (pow_pos hD.pos 3).ne']
  choose j_x hj_x using hhex
  let c_x : X → X := fun x ↦ if hx : x ∈ E then dyadicCenter x₀ x (j_x ⟨x, hx⟩) else x
  let r_x : X → ℝ := fun x ↦ if hx : x ∈ E then dyadicRad Λ r (j_x ⟨x, hx⟩) else r
  have hr_x_pos : ∀ x ∈ E, 0 < r_x x := fun x hx ↦ by
    simp only [r_x, hx, ↓reduceDIte]; exact dyadicRad_pos hΛ0 hr _
  have hr_x_le : ∀ x ∈ E, r_x x ≤ Λ * r := fun x hx ↦ by
    simp only [r_x, hx, ↓reduceDIte]; exact dyadicRad_le hΛ hr _
  have hball_eq : ∀ x (hx : x ∈ E), Metric.ball (c_x x) (r_x x) =
      dyadicBall x₀ x Λ r (j_x ⟨x, hx⟩) := fun x hx ↦ by
    simp only [c_x, r_x, hx, ↓reduceDIte, dyadicBall]
  have hx_mem : ∀ x ∈ E, x ∈ Metric.ball (c_x x) (r_x x) := fun x hx ↦ by
    rw [hball_eq x hx]; by_cases hj0 : j_x ⟨x, hx⟩ = 0
    · simp only [dyadicBall, dyadicCenter, dyadicRad, hj0, ↓reduceIte, Metric.mem_ball]
      have hxx₀ : dist x x₀ ≤ r := Metric.mem_closedBall.mp (hE hx); nlinarith
    · simp only [dyadicBall, dyadicCenter, dyadicRad, hj0, ↓reduceIte, Metric.mem_ball, dist_self]
      positivity
  obtain ⟨u, huE, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    E c_x r_x (Λ * r) hr_x_le 5 (by norm_num)
  have hu_count : Countable u := (hu_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    fun y hy ↦ Metric.nonempty_ball.mpr (hr_x_pos y (huE hy))).to_subtype
  have hE_cov : E ⊆ ⋃ y : u, Metric.ball (c_x y.1) (5 * r_x y.1) := fun x hx ↦ by
    obtain ⟨y, hyu, hxy⟩ := hu_cov x hx; exact mem_iUnion.mpr ⟨⟨y, hyu⟩, hxy (hx_mem x hx)⟩
  have h5_rad : ∀ y : u, 0 < 5 * r_x y.1 ∧ 5 * r_x y.1 ≤ 5 * Λ * r := fun y ↦
    ⟨mul_pos (by norm_num) (hr_x_pos y.1 (huE y.2)), by linarith [hr_x_le y.1 (huE y.2)]⟩
  have hterm : ∀ y : u, μ (Metric.ball (c_x y.1) (5 * r_x y.1)) *
      ENNReal.ofReal ((5 * r_x y.1) ^ (-(s * η))) ≤ C₀ * J (Metric.ball (c_x y.1) (r_x y.1)) :=
    fun y ↦ by
      have hry := hr_x_pos y.1 (huE y.2)
      have hmeas5 : μ (Metric.ball (c_x y.1) (5 * r_x y.1)) ≤
          (c_D : ℝ≥0∞) ^ 3 * μ (Metric.ball (c_x y.1) (r_x y.1)) :=
        (measure_mono (Metric.ball_subset_ball (by linarith : 5 * r_x y.1 ≤ (2 : ℝ) ^ 3 * r_x y.1)))
          |>.trans (hD.measure_ball_two_pow_mul_le 3 (c_x y.1) hry)
      have hrpow5 : ENNReal.ofReal ((5 * r_x y.1) ^ (-(s * η))) ≤
          ENNReal.ofReal (r_x y.1 ^ (-(s * η))) := by
        refine ENNReal.ofReal_le_ofReal ?_; rw [Real.mul_rpow (by norm_num) hry.le]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hry.le _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (mul_nonneg hs0.le hη0)))
      have hpt := hj_x ⟨y.1, huE y.2⟩
      rw [← hball_eq y.1 (huE y.2), show dyadicRad Λ r (j_x ⟨y.1, huE y.2⟩) = r_x y.1 by
        simp only [r_x, huE y.2, ↓reduceDIte]] at hpt
      calc μ (Metric.ball (c_x y.1) (5 * r_x y.1)) * ENNReal.ofReal ((5 * r_x y.1) ^ (-(s * η)))
        _ ≤ ((c_D : ℝ≥0∞) ^ 3 * μ (Metric.ball (c_x y.1) (r_x y.1))) *
              ENNReal.ofReal (r_x y.1 ^ (-(s * η))) := mul_le_mul' hmeas5 hrpow5
        _ ≤ (c_D : ℝ≥0∞) ^ 3 * (((codimCapConst s t p η c_R c_D Λ / c_D ^ 3 : ℝ≥0) : ℝ≥0∞) *
              ENNReal.ofReal (r ^ (s * (p - η))) * J (Metric.ball (c_x y.1) (r_x y.1))) := by
          rw [mul_assoc]; exact mul_le_mul_right hpt _
        _ = C₀ * J (Metric.ball (c_x y.1) (r_x y.1)) := by
          dsimp only [C₀]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
            mul_div_cancel₀ _ (pow_pos hD.pos 3).ne']
  have hdisj_sub : Pairwise fun y₁ y₂ : u ↦
      Disjoint (Metric.ball (c_x y₁.1) (r_x y₁.1)) (Metric.ball (c_x y₂.1) (r_x y₂.1)) :=
    fun y₁ y₂ hne ↦ hu_disj y₁.2 y₂.2 (Subtype.coe_injective.ne hne)
  have hunion_sub : (⋃ y : u, Metric.ball (c_x y.1) (r_x y.1)) ⊆ Metric.ball x₀ (Λ * r) :=
    iUnion_subset fun y ↦ (hball_eq y.1 (huE y.2)).symm ▸
      dyadicBall_subset_base (hE (huE y.2)) hΛ hr _
  calc hausdorffContentCodim μ (s * η) (5 * Λ * r) E
    _ ≤ ∑' y : u, μ (Metric.ball (c_x y.1) (5 * r_x y.1)) *
          ENNReal.ofReal ((5 * r_x y.1) ^ (-(s * η))) :=
      hausdorffContentCodim_le_tsum (fun y : u ↦ c_x y.1) (fun y : u ↦ 5 * r_x y.1) h5_rad hE_cov
    _ ≤ ∑' y : u, C₀ * J (Metric.ball (c_x y.1) (r_x y.1)) := tsum_le_tsum hterm
    _ = C₀ * J (⋃ y : u, Metric.ball (c_x y.1) (r_x y.1)) := by
      dsimp only [J]
      rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj_sub]
    _ ≤ C₀ * J (Metric.ball x₀ (Λ * r)) := by dsimp only [J]; gcongr

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Codimension-capacity bound (`\label{l.codim}`, `main.tex` lines 1357–1423). -/
theorem IsOpenBallDoublingWith.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity
    {c_D c_R : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {s t p η Λ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) (ht : 1 ≤ t) (hη0 : 0 ≤ η) (hηp : η < p)
    (hΛ : 2 < Λ) (hRD : IsReverseDoublingDecayWith (2 / Λ) c_R μ) {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hdiam : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X))
    {E : Set X} (hE : E ⊆ Metric.closedBall x₀ r) :
    hausdorffContentCodim μ (s * η) (5 * Λ * r) E ≤
      (codimCapConst s t p η c_R c_D Λ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) *
        relFractionalCapacity μ s p t Λ x₀ r E := by
  have _ := hs1
  let C : ℝ≥0∞ := (codimCapConst s t p η c_R c_D Λ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η)))
  have hC_ne0 : C ≠ 0 := mul_ne_zero
    (ENNReal.coe_ne_zero.mpr (codimCapConst_pos hs0 hp hηp hRD.const_lt_one hD.pos hΛ t).ne')
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  have hC_top : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  rw [relFractionalCapacity_eq_iInf_unitInterval (zero_le_one.trans hp) (zero_le_one.trans ht),
    ENNReal.mul_iInf_of_ne hC_ne0 hC_top]
  refine le_iInf fun φ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hC_ne0 hC_top]
  exact le_iInf fun ⟨hφ, hφ01, hφE⟩ ↦
    hausdorffContentCodim_le_of_isRelCapTestFun hD hs0 hp ht hη0 hηp hΛ hRD hr hdiam hE
      hφ hφ01 hφE

/-- Typeclass specialization of
`IsOpenBallDoublingWith.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity`. -/
theorem hausdorffContentCodim_le_rpow_mul_relFractionalCapacity (μ : Measure X)
    [IsOpenBallDoubling μ] {c_R : ℝ≥0} {s t p η Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 1 ≤ p) (ht : 1 ≤ t) (hη0 : 0 ≤ η) (hηp : η < p) (hΛ : 2 < Λ)
    (hRD : IsReverseDoublingDecayWith (2 / Λ) c_R μ) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X)) {E : Set X}
    (hE : E ⊆ Metric.closedBall x₀ r) :
    hausdorffContentCodim μ (s * η) (5 * Λ * r) E ≤
      (codimCapConst s t p η c_R (openBallDoublingConstant μ) Λ : ℝ≥0∞) *
        ENNReal.ofReal (r ^ (s * (p - η))) * relFractionalCapacity μ s p t Λ x₀ r E :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ)
    |>.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity hs0 hs1 hp ht hη0 hηp hΛ hRD hr
      hdiam hE

end CodimCapacity

/-! ### 2. Boundary Fractional Poincaré Inequality -/

section BoundaryPoincare

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Boundary fractional `(s, q, p, t)`-Poincaré inequality (`\label{t.assouad}`,
`\eqref{eq.bdry_poinc}`, `main.tex` lines 1447–1506). -/
theorem SupportsFractionalPoincareWith.exists_boundary_poincare {c_D c_P c_R : ℝ≥0}
    {μ : Measure X} {s q p t lam κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 1 ≤ t) (hD : IsOpenBallDoublingWith c_D μ)
    (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) {E : Set X} (hE : IsClosed E)
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (lam * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * R)) u x ^ p ∂μ := by
  obtain ⟨Q, hQ0, hQ_lt, _, hQ_bound⟩ :=
    exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt_ofReal hcodim
  let η : ℝ := (Q / s + p) / 2
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hηp : η < p := by
    have hQs : Q / s < p := (div_lt_iff₀ hs0).mpr (by simpa [mul_comm] using hQ_lt)
    dsimp [η]; linarith
  have hcodim_η : upperAssouadCodim μ E < ENNReal.ofReal (s * η) := by
    refine (upperAssouadCodim_le_of_isAssouadCodimBoundWith hQ_bound).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hQ0).mpr ?_)
    have hsη : s * η = (Q + s * p) / 2 := by dsimp [η]; field_simp [hs0.ne']
    linarith
  let Λ : ℝ := 2 / κ
  have hκ0 : 0 < κ := hRD.kappa_pos; have hκ1 : κ < 1 := hRD.kappa_lt_one
  have hΛ : 2 < Λ := by dsimp [Λ]; rw [lt_div_iff₀ hκ0]; linarith
  have hΛ0 : 0 < Λ := by linarith
  have hRD' : IsReverseDoublingDecayWith (2 / Λ) c_R μ := by
    simpa [Λ, div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using hRD
  obtain ⟨C₁, hC₁, hb₁⟩ := hD.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul hE
    hcodim_η (by linarith : (1 : ℝ) ≤ 5 * Λ)
  let C₂ := codimCapConst s t p η c_R c_D Λ
  have hC₂ : 0 < C₂ := codimCapConst_pos hs0 hp hηp hRD.const_lt_one hD.pos hΛ t
  let C₃ := mazyaCapConst s t p c_D c_P Λ
  have hC₃ : 0 < C₃ := mazyaCapConst_pos s t p c_D c_P Λ
  let k_lam := Nat.clog 2 (Nat.ceil (lam * Λ))
  let C : ℝ≥0 := C₁ * C₂ * C₃ * c_D ^ k_lam * Real.toNNReal (Λ ^ (-(s * p)))
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (mul_pos hC₁ hC₂) hC₃) (pow_pos hD.pos k_lam))
    (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hΛ0 _))
  refine ⟨C, hC_pos, fun u hu huE w hwE {R} hR hR_diam ↦ ?_⟩
  let r : ℝ := R / Λ
  have hr : 0 < r := div_pos hR hΛ0
  have hΛr : Λ * r = R := mul_div_cancel₀ R hΛ0.ne'
  have hdiam_univ : ENNReal.ofReal (2 * Λ * r) < Metric.ediam (Set.univ : Set X) := by
    rw [show 2 * Λ * r = 2 * R by rw [mul_assoc, hΛr]]
    exact hR_diam.trans_le (Metric.ediam_mono (Set.subset_univ E))
  have hr_diam : ENNReal.ofReal r < Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by
      have hrR : r ≤ R := (div_le_iff₀ hΛ0).mpr (by nlinarith); linarith)).trans_lt hR_diam
  have hstep1 := hb₁ w hwE hr hr_diam
  have hstep2 := hD.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity hs0 hs1 hp ht hη0 hηp
    hΛ hRD' hr hdiam_univ (Set.inter_subset_left (s := Metric.closedBall w r) (t := E))
  have hcap_mono : relFractionalCapacity μ s p t Λ w r (Metric.closedBall w r ∩ E) ≤
      relFractionalCapacity μ s p t Λ w r (Metric.closedBall w r ∩ {x : X | u x = 0}) :=
    relFractionalCapacity_mono (Set.inter_subset_inter_right _ fun x hx ↦ huE x hx)
  have hmazya := hP.relFractionalCapacity_mul_setLAverage_rpow_le hD hp hpq hs1 ht hΛ.le hu w hr
  let U : ℝ≥0∞ := (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q)
  let I : ℝ≥0∞ := ∫⁻ x in Metric.ball w (lam * R),
    fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * R)) u x ^ p ∂μ
  let J_avg : ℝ≥0∞ := ⨍⁻ x in Metric.ball w (lam * R),
    fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * R)) u x ^ p ∂μ
  let Cap0 : ℝ≥0∞ :=
    relFractionalCapacity μ s p t Λ w r (Metric.closedBall w r ∩ {x : X | u x = 0})
  have hchain : ENNReal.ofReal (r ^ (-(s * η))) * μ (Metric.ball w r) * U ≤
      (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * (C₃ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) * I := by
    have hm' : Cap0 * U ≤ (C₃ : ℝ≥0∞) * I := by
      simpa only [Cap0, U, I, hΛr, show lam * (Λ * r) = lam * R by rw [hΛr]] using hmazya
    calc ENNReal.ofReal (r ^ (-(s * η))) * μ (Metric.ball w r) * U
      _ ≤ ((C₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) * Cap0)) * U :=
        mul_le_mul_left
          (hstep1.trans (mul_le_mul_right (hstep2.trans (mul_le_mul_right hcap_mono _)) _)) U
      _ = (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) * (Cap0 * U) := by ring
      _ ≤ (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * (C₃ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) * I :=
        (mul_le_mul_right hm' _).trans_eq (by ring)
  have hlamR_pos : 0 < lam * R := mul_pos (zero_lt_one.trans_le hP.2.1) hR
  have hint_eq : I = μ (Metric.ball w (lam * R)) * J_avg := by
    dsimp only [I, J_avg]; rw [setLAverage_eq,
      ENNReal.mul_div_cancel (hD.measure_ball_ne_zero w hlamR_pos)
        (hD.measure_ball_ne_top w hlamR_pos)]
  have hmeas_lam : μ (Metric.ball w (lam * R)) ≤ (c_D : ℝ≥0∞) ^ k_lam * μ (Metric.ball w r) := by
    have hpow : lam * Λ ≤ (2 : ℝ) ^ k_lam :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
    exact (measure_mono (Metric.ball_subset_ball (by
      rw [← hΛr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow hr.le))).trans
      (hD.measure_ball_two_pow_mul_le k_lam w hr)
  have hBr0 := hD.measure_ball_ne_zero w hr; have hBrtop := hD.measure_ball_ne_top w hr
  have hrη_cancel : ENNReal.ofReal (r ^ (s * η)) * ENNReal.ofReal (r ^ (-(s * η))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hr_to_R : ENNReal.ofReal (r ^ (s * η)) * ENNReal.ofReal (r ^ (s * (p - η))) =
      ((Real.toNNReal (Λ ^ (-(s * p))) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show s * η + s * (p - η) = s * p by ring, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (Real.rpow_nonneg hΛ0.le _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [r]; rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hΛ0.le) hR.le,
      Real.inv_rpow hΛ0.le, Real.rpow_neg hΛ0.le]
  calc U
    _ = (ENNReal.ofReal (r ^ (-(s * η))) * μ (Metric.ball w r) * U) *
          (ENNReal.ofReal (r ^ (s * η)) * (μ (Metric.ball w r))⁻¹) := by
      calc _ = (ENNReal.ofReal (r ^ (s * η)) * ENNReal.ofReal (r ^ (-(s * η)))) *
              ((μ (Metric.ball w r))⁻¹ * μ (Metric.ball w r)) * U := by
            rw [hrη_cancel, ENNReal.inv_mul_cancel hBr0 hBrtop, one_mul, one_mul]
        _ = _ := by ring
    _ ≤ ((C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * (C₃ : ℝ≥0∞) * ENNReal.ofReal (r ^ (s * (p - η))) *
          ((c_D : ℝ≥0∞) ^ k_lam * μ (Metric.ball w r) * J_avg)) *
          (ENNReal.ofReal (r ^ (s * η)) * (μ (Metric.ball w r))⁻¹) := by
      refine mul_le_mul_left (hchain.trans ?_) _; rw [hint_eq]; gcongr
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) * J_avg := by
      calc _ = (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * (C₃ : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ k_lam *
              (ENNReal.ofReal (r ^ (s * η)) * ENNReal.ofReal (r ^ (s * (p - η)))) *
              ((μ (Metric.ball w r))⁻¹ * μ (Metric.ball w r)) * J_avg := by ring
        _ = _ := by
          rw [hr_to_R, ENNReal.inv_mul_cancel hBr0 hBrtop, mul_one]; dsimp only [C]
          simp only [ENNReal.coe_mul, ENNReal.coe_pow]; ring

/-- Typeclass specialization of `SupportsFractionalPoincareWith.exists_boundary_poincare`. -/
theorem SupportsFractionalPoincare.exists_boundary_poincare (μ : Measure X)
    [IsOpenBallDoubling μ] [IsReverseDoubling μ] {s q p t : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hs0 : 0 < s) (hs1 : s < 1) (ht : 1 ≤ t) (hP : SupportsFractionalPoincare s q p t μ)
    {E : Set X} (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ (C : ℝ≥0) (lam : ℝ), 0 < C ∧ 1 ≤ lam ∧ ∀ (u : X → ℝ), Continuous u →
      (∀ x ∈ E, u x = 0) → ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (lam * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * R)) u x ^ p ∂μ := by
  obtain ⟨c_P, lam, hPw⟩ := hP
  obtain ⟨κ, c_R, hRD⟩ := IsReverseDoubling.exists_isReverseDoublingDecayWith (μ := μ)
  obtain ⟨C, hC, hbdry⟩ := hPw.exists_boundary_poincare hp hpq hs0 hs1 ht
    (isOpenBallDoublingWith_openBallDoublingConstant μ) hRD hE hcodim
  exact ⟨C, lam, hC, hPw.2.1, hbdry⟩

end BoundaryPoincare

/-! ### 3. Corollary 4.8 (`\label{cor.bdry_poinc}`) -/

section BoundaryPoincareCorollary

private lemma laverage_enorm_rpow_le_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} {u : X → ℝ} {q q₀ p : ℝ} (hq : 0 < q) (hqq₀ : q ≤ q₀) (hp : 0 ≤ p) :
    (⨍⁻ x in B, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
      ((⨍⁻ x in B, ‖u x‖ₑ ^ q₀ ∂μ) ^ (p / q₀)) := by
  have hq₀ : 0 < q₀ := hq.trans_le hqq₀
  have h1 : (⨍⁻ x in B, ‖u x‖ₑ ^ q ∂μ) ^ (q₀ / q) ≤ ⨍⁻ x in B, ‖u x‖ₑ ^ q₀ ∂μ := by
    have hj := TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict B)
      (u := fun x ↦ ‖u x‖ₑ ^ q) ((one_le_div hq).mpr hqq₀)
    refine hj.trans_eq (laverage_congr (.of_forall fun x ↦ ?_))
    dsimp only; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
  have h2 := ENNReal.rpow_le_rpow h1 (div_nonneg hp hq₀.le)
  rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀' hq₀.ne'] at h2

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [MeasurableSpace X]

/-- First case of Corollary 4.8 (`\label{cor.bdry_poinc}`, `main.tex` lines 1508–1533):
when `1 ≤ q ≤ p ≤ t` and `0 < s < 1`, the boundary fractional Poincaré inequality holds with
dilation `λ = 1`. -/
theorem IsOpenBallDoublingWith.exists_boundary_poincare_of_le_le [OpensMeasurableSpace X]
    {c_D c_R : ℝ≥0} {κ s q p t : ℝ} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hpt : p ≤ t) (hs0 : 0 < s) (hs1 : s < 1) {E : Set X} (hE : IsClosed E)
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w R,
              fractionalSlobodeckijGrad μ s t (Metric.ball w R) u x ^ p ∂μ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp : 1 ≤ p := hq.trans hqp; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have ht : 1 ≤ t := hp.trans hpt
  have hP := hD.supportsFractionalPoincareWith_one hp hp ht (le_min le_rfl hpt) hs0
  obtain ⟨C, hC, hbdry⟩ := hP.exists_boundary_poincare hp le_rfl hs0 hs1 ht hD hRD hE hcodim
  refine ⟨C, hC, fun u hu huE w hw {R} hR hdiam ↦ ?_⟩
  have hres := hbdry u hu huE w hw hR hdiam
  rw [div_self hp_pos.ne', ENNReal.rpow_one, one_mul] at hres
  exact (laverage_enorm_rpow_le_rpow hq_pos hqp hp_pos.le).trans
    (by simpa only [div_self hp_pos.ne', ENNReal.rpow_one] using hres)

/-- Second case of Corollary 4.8 (`\label{cor.bdry_poinc}`, `main.tex` lines 1508–1537):
under quantitative doubling with exponent `Q > s * p` and `1 ≤ q ≤ p^* = Q * p / (Q - s * p)`
with `t = p`, the boundary fractional Poincaré inequality holds with dilation `λ = 2`. -/
theorem IsOpenBallDoublingWith.exists_boundary_poincare_of_le_sobolev [BorelSpace X]
    {c_D c_Q c_R : ℝ≥0} {κ Q s q p : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hQD : IsQuantDoublingWith Q c_Q μ)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) (hq : 1 ≤ q) (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) (hspQ : s * p < Q) (hq_le : q ≤ Q * p / (Q - s * p))
    {E : Set X} (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad μ s p (Metric.ball w (2 * R)) u x ^ p ∂μ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_le_pStar : p ≤ Q * p / (Q - s * p) := by
    rw [le_div_iff₀ (sub_pos.mpr hspQ)]
    nlinarith [mul_pos hs0 (sq_pos_of_pos hp_pos)]
  have hP := hD.supportsFractionalPoincareWith_sobolev_of_decay hRD hQD hp hs0 hs1 hspQ
  obtain ⟨C, hC, hbdry⟩ := hP.exists_boundary_poincare hp hp_le_pStar hs0 hs1 hp hD hRD hE hcodim
  refine ⟨C, hC, fun u hu huE w hw {R} hR hdiam ↦ ?_⟩
  exact (laverage_enorm_rpow_le_rpow hq_pos hq_le hp_pos.le).trans
    (hbdry u hu huE w hw hR hdiam)

/-- Unified Corollary 4.8 (`\label{cor.bdry_poinc}`, `main.tex` lines 1508–1537):
if `(X, d, μ)` is complete, open-ball doubling, quantitatively doubling with constants `Q, c_Q`,
and reverse doubling, and `1 ≤ q, p`, `0 < s < 1`, `1 ≤ t` satisfy either `q ≤ p ≤ t` or
`(s * p < Q ∧ q ≤ Q * p / (Q - s * p) ∧ t = p)`, then any closed `E` with
`upperAssouadCodim μ E < ENNReal.ofReal (s * p)` supports the boundary fractional Poincaré
inequality `\eqref{eq.bdry_poinc}` with `λ = 2`. -/
theorem IsOpenBallDoublingWith.exists_boundary_poincare_corollary [BorelSpace X]
    {c_D c_Q c_R : ℝ≥0} {κ Q s q p t : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hQD : IsQuantDoublingWith Q c_Q μ)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) (hq : 1 ≤ q) (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) (ht : 1 ≤ t)
    (hcase : (q ≤ p ∧ p ≤ t) ∨ (s * p < Q ∧ q ≤ Q * p / (Q - s * p) ∧ t = p))
    {E : Set X} (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ := by
  rcases hcase with ⟨hqp, hpt⟩ | ⟨hspQ, hq_le, rfl⟩
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have ht_nonneg : 0 ≤ t := zero_le_one.trans ht
    obtain ⟨C₁, hC₁, hbdry⟩ :=
      hD.exists_boundary_poincare_of_le_le hRD hq hqp hpt hs0 hs1 hE hcodim
    refine ⟨c_D * C₁, mul_pos hD.pos hC₁, fun u hu huE w hw {R} hR hdiam ↦ ?_⟩
    have hsub : Metric.ball w R ⊆ Metric.ball w (2 * R) :=
      Metric.ball_subset_ball (by linarith)
    have havg_mono : ⨍⁻ x in Metric.ball w R,
        fractionalSlobodeckijGrad μ s t (Metric.ball w R) u x ^ p ∂μ ≤
        (c_D : ℝ≥0∞) * ⨍⁻ x in Metric.ball w (2 * R),
          fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ := by
      have h1 : ⨍⁻ x in Metric.ball w R,
          fractionalSlobodeckijGrad μ s t (Metric.ball w R) u x ^ p ∂μ ≤
          ⨍⁻ x in Metric.ball w R,
            fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun x ↦ ENNReal.rpow_le_rpow
          (fractionalSlobodeckijGrad_mono_set μ s ht_nonneg hsub u x) hp_pos.le)
      refine h1.trans ((TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub
        (hD.measure_ball_ne_top w (by positivity))).trans ?_)
      have hdiv : μ (Metric.ball w (2 * R)) / μ (Metric.ball w R) ≤ (c_D : ℝ≥0∞) :=
        ENNReal.div_le_of_le_mul (hD.measure_ball_two_mul_le w hR)
      gcongr
    calc (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q)
      _ ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) * ⨍⁻ x in Metric.ball w R,
            fractionalSlobodeckijGrad μ s t (Metric.ball w R) u x ^ p ∂μ :=
          hbdry u hu huE w hw hR hdiam
      _ ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) * ((c_D : ℝ≥0∞) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ) := by
          gcongr
      _ = ((c_D * C₁ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ := by
          rw [ENNReal.coe_mul]; ring
  · exact hD.exists_boundary_poincare_of_le_sobolev hQD hRD hq hp hs0 hs1 hspQ hq_le hE hcodim

/-- Typeclass specialization of `IsOpenBallDoublingWith.exists_boundary_poincare_corollary`
(`\label{cor.bdry_poinc}`). -/
theorem exists_boundary_poincare_corollary [BorelSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] [IsReverseDoubling μ] {c_Q : ℝ≥0} {Q s q p t : ℝ}
    (hQD : IsQuantDoublingWith Q c_Q μ) (hq : 1 ≤ q) (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 1 ≤ t) (hcase : (q ≤ p ∧ p ≤ t) ∨ (s * p < Q ∧ q ≤ Q * p / (Q - s * p) ∧ t = p))
    {E : Set X} (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂μ) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (2 * R)) u x ^ p ∂μ := by
  obtain ⟨κ, c_R, hRD⟩ := IsReverseDoubling.exists_isReverseDoublingDecayWith (μ := μ)
  exact (isOpenBallDoublingWith_openBallDoublingConstant μ).exists_boundary_poincare_corollary
    hQD hRD hq hp hs0 hs1 ht hcase hE hcodim

end BoundaryPoincareCorollary

/-! ### 4. Concrete Non-Vacuity Instantiations -/

section ConcreteExamples

private lemma exists_boundary_poincare_of_doubling_codim_le_one {X : Type*} [PseudoMetricSpace X]
    [ConnectedSpace X] [CompleteSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {E : Set X} (hE : IsClosed E)
    (hcodim1 : upperAssouadCodim μ E ≤ 1) {s p t : ℝ} (hp : 1 ≤ p) (hpt : p ≤ t)
    (hs0 : 0 < s) (hs1 : s < 1) (hsp : 1 < s * p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → ENNReal.ofReal (2 * R) < Metric.ediam E →
        ⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ p ∂μ ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w R,
              fractionalSlobodeckijGrad μ s t (Metric.ball w R) u x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hRD := hD.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p) := by
    refine hcodim1.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hsp
  obtain ⟨C, hC, hbdry⟩ :=
    hD.exists_boundary_poincare_of_le_le hRD hp le_rfl hpt hs0 hs1 hE hcodim
  refine ⟨C, hC, fun u hu huE w hw {R} hR hdiam ↦ ?_⟩
  have hres := hbdry u hu huE w hw hR hdiam
  rwa [div_self hp0.ne', ENNReal.rpow_one] at hres

/-- Boundary fractional Poincaré inequality (`\label{t.assouad}`) on `(ℝ, volume)` for
`E = {0, 1}` (`upperAssouadCodim volume {0, 1} ≤ 1 < s * p`, `Metric.ediam {0, 1} = 1`, so
`0 < R < 1 / 2` is non-vacuous). -/
theorem exists_boundary_poincare_pair_zero_one_real {s p t : ℝ} (hp : 1 ≤ p) (hpt : p ≤ t)
    (hs0 : 0 < s) (hs1 : s < 1) (hsp : 1 < s * p) :
    let E : Set ℝ := {0, 1}
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : ℝ → ℝ), Continuous u → u 0 = 0 → u 1 = 0 →
      ∀ w ∈ E, ∀ {R : ℝ}, 0 < R → R < 1 / 2 →
        ⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ p ∂volume ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w R,
              fractionalSlobodeckijGrad (volume : Measure ℝ) s t
                (Metric.ball w R) u x ^ p ∂volume := by
  obtain ⟨C, hC, hbdry⟩ := exists_boundary_poincare_of_doubling_codim_le_one
    isOpenBallDoublingWith_two_volume_real isClosed_pair_zero_one_real
    upperAssouadCodim_volume_pair_zero_one_real_le_one hp hpt hs0 hs1 hsp
  refine ⟨C, hC, fun u hu hu0 hu1 w hw {R} hR hR2 ↦ hbdry u hu (fun x hx ↦ ?_) w hw hR ?_⟩
  · rcases hx with rfl | rfl <;> assumption
  · rw [ediam_pair_zero_one_real, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)

/-- Boundary fractional Poincaré inequality (`\label{t.assouad}`) on
`(EuclideanSpace ℝ (Fin 2), volume)` for the closed coordinate line `E = {x | x 0 = 0}`
(`upperAssouadCodim volume E = 1 < s * p` and `Metric.ediam E = ⊤`). -/
theorem exists_boundary_poincare_coordZeroHyperplane_fin_two {s p t : ℝ} (hp : 1 ≤ p) (hpt : p ≤ t)
    (hs0 : 0 < s) (hs1 : s < 1) (hsp : 1 < s * p) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous u →
      (∀ x ∈ E, u x = 0) → ∀ w ∈ E, ∀ {R : ℝ}, 0 < R →
        ⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ p ∂volume ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w R,
              fractionalSlobodeckijGrad (volume : Measure (EuclideanSpace ℝ (Fin 2))) s t
                (Metric.ball w R) u x ^ p ∂volume := by
  obtain ⟨C, hC, hbdry⟩ := exists_boundary_poincare_of_doubling_codim_le_one
    (isOpenBallDoublingWith_volume_euclideanSpace 2) isClosed_coordZeroHyperplane_fin_two
    upperAssouadCodim_volume_coordZeroHyperplane_fin_two_le_one hp hpt hs0 hs1 hsp
  exact ⟨C, hC, fun u hu huE w hw {R} hR ↦
    hbdry u hu huE w hw hR (ediam_coordZeroHyperplane_fin_two ▸ ENNReal.ofReal_lt_top)⟩

/-- Concrete non-vacuous Sobolev-exponent witness for Corollary 4.8 (`\label{cor.bdry_poinc}`) on
`(EuclideanSpace ℝ (Fin 2), volume)` with `E = {x | x 0 = 0}`, `Q = 2`, and
`1 < s * p < 2`, `1 ≤ q ≤ 2 * p / (2 - s * p)`. -/
theorem exists_boundary_poincare_corollary_coordZeroHyperplane_fin_two {s q p : ℝ} (hq : 1 ≤ q)
    (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) (hsp1 : 1 < s * p) (hsp2 : s * p < 2)
    (hq_le : q ≤ 2 * p / (2 - s * p)) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous u →
      (∀ x ∈ E, u x = 0) → ∀ w ∈ E, ∀ {R : ℝ}, 0 < R →
        (⨍⁻ x in Metric.ball w R, ‖u x‖ₑ ^ q ∂volume) ^ (p / q) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (R ^ (s * p)) *
            ⨍⁻ x in Metric.ball w (2 * R),
              fractionalSlobodeckijGrad (volume : Measure (EuclideanSpace ℝ (Fin 2))) s p
                (Metric.ball w (2 * R)) u x ^ p ∂volume := by
  have hD := isOpenBallDoublingWith_volume_euclideanSpace 2
  have hRD := hD.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨_, _, hreg⟩ := isOpenBallAhlforsRegularWith_volume_euclideanSpace 2
  obtain ⟨_, _, ⟨c_Q, hQD⟩, _⟩ := IsAhlforsRegularWith.all_doubling_on_nontrivial hreg zero_lt_two
  have hcodim : upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} < ENNReal.ofReal (s * p) := by
    rw [upperAssouadCodim_volume_coordZeroHyperplane_fin_two, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hsp1
  obtain ⟨C, hC, hbdry⟩ := hD.exists_boundary_poincare_corollary hQD hRD hq hp hs0 hs1 hp
    (.inr ⟨by simpa using hsp2, by simpa using hq_le, rfl⟩)
    isClosed_coordZeroHyperplane_fin_two hcodim
  exact ⟨C, hC, fun u hu huE w hw {R} hR ↦
    hbdry u hu huE w hw hR (ediam_coordZeroHyperplane_fin_two ▸ ENNReal.ofReal_lt_top)⟩

end ConcreteExamples

end Papers.arxiv_2108_07209
