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

public import Papers.arxiv_2108_07209.RestrictedMaximal
public import Papers.arxiv_2108_07209.Truncation
public import PaperLib.Analysis.MetricMeasure.PoincareInequality

import TauCeti.MeasureTheory.Integral.Average

/-!
# Sobolev–Poincaré Constants and Dyadic Ball Chain Estimate

This module defines the quantitative constants `sobolevOscillationConst` and
`sobolevPoincareConst` together with the telescoping dyadic ball chain estimate needed in the
proof of Theorem 3.4 (`\label{t.qp_impro}`) of Bartłomiej Dyda, Juha Lehrbäck, and
Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`, Section 3, lines 1015–1048).

## Main declarations

* `Papers.«arxiv-2108.07209».sobolevOscillationConst`,
  `Papers.«arxiv-2108.07209».sobolevOscillationConst_pos`,
  `Papers.«arxiv-2108.07209».sobolevPoincareConst`,
  `Papers.«arxiv-2108.07209».coe_sobolevPoincareConst`,
  `Papers.«arxiv-2108.07209».sobolevPoincareConst_pos`.
* `Papers.«arxiv-2108.07209».sobolevChainBall`,
  `Papers.«arxiv-2108.07209».sobolevChainBall_measure_rev_le`,
  `Papers.«arxiv-2108.07209».sobolev_dyadic_chain_le`.

## Formalization notes

None.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

section SobolevConst

/-- Quantitative oscillation constant appearing in the pointwise maximal bound for
`|u(x) - u_{2B}|`. -/
noncomputable def sobolevOscillationConst (Q p s σ : ℝ) (c_D c_Q c_σ : ℝ≥0) : ℝ :=
  let pStar : ℝ := Q * p / (Q - s * p)
  let c_σ' : ℝ := max 1 (c_σ : ℝ)
  let kSum1 : ℝ := (2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) / (1 - 2 ^ (-(σ / pStar)))
  let kSum2 : ℝ := c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))
  (c_D : ℝ) ^ 3 * 2 ^ (2 * s) * ((c_D : ℝ) ^ 2) ^ (1 / p) *
    (1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (kSum1 + kSum2)

/-- Definitional unfolding of `Papers.«arxiv-2108.07209».sobolevOscillationConst`. -/
theorem sobolevOscillationConst_def (Q p s σ : ℝ) (c_D c_Q c_σ : ℝ≥0) :
    sobolevOscillationConst Q p s σ c_D c_Q c_σ =
      let pStar : ℝ := Q * p / (Q - s * p)
      let c_σ' : ℝ := max 1 (c_σ : ℝ)
      let kSum1 : ℝ := (2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) / (1 - 2 ^ (-(σ / pStar)))
      let kSum2 : ℝ := c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))
      (c_D : ℝ) ^ 3 * 2 ^ (2 * s) * ((c_D : ℝ) ^ 2) ^ (1 / p) *
        (1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (kSum1 + kSum2) := by rfl

/-- Explicit quantitative constant $c_P(Q, p, s, \sigma, c_D, c_Q, c_\sigma) > 0$ in the
fractional $(s, p^*, p, p)$-Sobolev–Poincaré inequality (`\label{t.qp_impro}`, `main.tex` line
978). -/
noncomputable def sobolevPoincareConst (Q p s σ : ℝ) (c_D c_Q c_σ : ℝ≥0) : ℝ≥0 :=
  let pStar : ℝ := Q * p / (Q - s * p)
  Real.toNNReal (2 * (truncationConst p pStar : ℝ) ^ (1 / pStar) *
    ((c_D : ℝ) ^ 3) ^ (1 / pStar) * sobolevOscillationConst Q p s σ c_D c_Q c_σ *
    (c_D : ℝ) ^ (1 / p))

/-- Definitional unfolding of `Papers.«arxiv-2108.07209».sobolevPoincareConst`. -/
theorem sobolevPoincareConst_def (Q p s σ : ℝ) (c_D c_Q c_σ : ℝ≥0) :
    sobolevPoincareConst Q p s σ c_D c_Q c_σ =
      let pStar : ℝ := Q * p / (Q - s * p)
      let c_σ' : ℝ := max 1 (c_σ : ℝ)
      let kSum1 : ℝ := (2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) / (1 - 2 ^ (-(σ / pStar)))
      let kSum2 : ℝ := c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))
      let k1 : ℝ := (c_D : ℝ) ^ 3 * 2 ^ (2 * s) * ((c_D : ℝ) ^ 2) ^ (1 / p) *
        (1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (kSum1 + kSum2)
      Real.toNNReal (2 * (truncationConst p pStar : ℝ) ^ (1 / pStar) *
        ((c_D : ℝ) ^ 3) ^ (1 / pStar) * k1 * (c_D : ℝ) ^ (1 / p)) := by
  unfold sobolevPoincareConst sobolevOscillationConst; rfl

/-- Positivity of `1 - 2 ^ (-α)` for `0 < α`. -/
theorem one_sub_two_rpow_neg_pos {α : ℝ} (hα : 0 < α) : 0 < 1 - (2 : ℝ) ^ (-α) :=
  sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hα))

/-- Positivity of `sobolevOscillationConst Q p s σ c_D c_Q c_σ`. -/
theorem sobolevOscillationConst_pos {Q p s σ : ℝ} (hQ : 0 < Q) (hp : 0 < p) (hs : 0 < s)
    (hspQ : s * p < Q) (hσ : 0 < σ) {c_D c_Q c_σ : ℝ≥0} (hcD : 0 < c_D) :
    0 < sobolevOscillationConst Q p s σ c_D c_Q c_σ := by
  rw [sobolevOscillationConst_def]
  have hpStar : 0 < Q * p / (Q - s * p) := div_pos (mul_pos hQ hp) (sub_pos.mpr hspQ)
  have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD
  have hcσ' : (0 : ℝ) < max 1 (c_σ : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := one_sub_two_rpow_neg_pos (div_pos hσ hpStar)
  have h2 := one_sub_two_rpow_neg_pos (div_pos (mul_pos hσ hs) hQ)
  positivity

/-- Coercion of `sobolevPoincareConst Q p s σ c_D c_Q c_σ` to `ℝ`. -/
theorem coe_sobolevPoincareConst {Q p s σ : ℝ} (hQ : 0 < Q) (hp : 0 < p) (hs : 0 < s)
    (hspQ : s * p < Q) (hσ : 0 < σ) {c_D c_Q c_σ : ℝ≥0} (hcD : 0 < c_D) :
    (sobolevPoincareConst Q p s σ c_D c_Q c_σ : ℝ) =
      let pStar : ℝ := Q * p / (Q - s * p)
      let c_σ' : ℝ := max 1 (c_σ : ℝ)
      let kSum1 : ℝ := (2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) / (1 - 2 ^ (-(σ / pStar)))
      let kSum2 : ℝ := c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))
      let k1 : ℝ := (c_D : ℝ) ^ 3 * 2 ^ (2 * s) * ((c_D : ℝ) ^ 2) ^ (1 / p) *
        (1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (kSum1 + kSum2)
      2 * (truncationConst p pStar : ℝ) ^ (1 / pStar) *
        ((c_D : ℝ) ^ 3) ^ (1 / pStar) * k1 * (c_D : ℝ) ^ (1 / p) := by
  have hk1 := sobolevOscillationConst_pos hQ hp hs hspQ hσ hcD (c_Q := c_Q) (c_σ := c_σ)
  unfold sobolevPoincareConst; exact Real.coe_toNNReal _ (by positivity)

/-- `sobolevPoincareConst Q p s σ c_D c_Q c_σ` is strictly positive whenever all parameters are
positive and `s * p < Q`. -/
theorem sobolevPoincareConst_pos {Q p s σ : ℝ} (hQ : 0 < Q) (hp : 0 < p) (hs : 0 < s)
    (hspQ : s * p < Q) (hσ : 0 < σ) {c_D c_Q c_σ : ℝ≥0} (hcD : 0 < c_D) :
    0 < sobolevPoincareConst Q p s σ c_D c_Q c_σ := by
  rw [← NNReal.coe_pos]
  have hpStar : 0 < Q * p / (Q - s * p) := div_pos (mul_pos hQ hp) (sub_pos.mpr hspQ)
  have ht : (0 : ℝ) < truncationConst p (Q * p / (Q - s * p)) :=
    NNReal.coe_pos.mpr (truncationConst_pos hp (Q * p / (Q - s * p)))
  have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD
  have hcD3_r : (0 : ℝ) < (c_D : ℝ) ^ 3 := pow_pos hcD_r 3
  have hcD2_r : (0 : ℝ) < (c_D : ℝ) ^ 2 := pow_pos hcD_r 2
  have hcσ' : (0 : ℝ) < max 1 (c_σ : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := one_sub_two_rpow_neg_pos (div_pos hσ hpStar)
  have h2 := one_sub_two_rpow_neg_pos (div_pos (mul_pos hσ hs) hQ)
  rw [coe_sobolevPoincareConst hQ hp hs hspQ hσ hcD]; dsimp only; positivity

end SobolevConst

section DyadicChain

variable {X : Type*} [PseudoMetricSpace X]

/-- Dyadic ball chain `B₀ = ball x₀ (2r)`, `B_j = ball x (2^{-j} r)` (`j ≥ 1`). -/
noncomputable def sobolevChainBall (x₀ x : X) (r : ℝ) (j : ℕ) : Set X :=
  if j = 0 then ball x₀ (2 * r) else ball x ((2 : ℝ) ^ (-(j : ℤ)) * r)

/-- Definitional unfolding of `Papers.«arxiv-2108.07209».sobolevChainBall`. -/
theorem sobolevChainBall_def (x₀ x : X) (r : ℝ) (j : ℕ) :
    sobolevChainBall x₀ x r j =
      if j = 0 then ball x₀ (2 * r) else ball x ((2 : ℝ) ^ (-(j : ℤ)) * r) := by rfl

/-- Evaluation of `sobolevChainBall` at `j = 0`. -/
@[simp]
theorem sobolevChainBall_zero (x₀ x : X) (r : ℝ) :
    sobolevChainBall x₀ x r 0 = ball x₀ (2 * r) := by
  simp [sobolevChainBall]

/-- Evaluation of `sobolevChainBall` at `j = 1`. -/
@[simp]
theorem sobolevChainBall_one (x₀ x : X) (r : ℝ) :
    sobolevChainBall x₀ x r 1 = ball x ((2 : ℝ) ^ (-1 : ℤ) * r) := by
  simp [sobolevChainBall]

/-- Evaluation of `sobolevChainBall` at positive indices `j ≠ 0`. -/
theorem sobolevChainBall_of_ne_zero (x₀ x : X) (r : ℝ) {j : ℕ} (hj : j ≠ 0) :
    sobolevChainBall x₀ x r j = ball x ((2 : ℝ) ^ (-(j : ℤ)) * r) := by
  simp [sobolevChainBall, hj]

/-- Nestedness of successive balls in the dyadic chain. -/
theorem sobolevChainBall_succ_subset {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hxB : x ∈ ball x₀ r) (j : ℕ) :
    sobolevChainBall x₀ x r (j + 1) ⊆ sobolevChainBall x₀ x r j := fun z hz ↦ by
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [sobolevChainBall, ↓reduceIte, zpow_neg, mem_ball] at hz ⊢; norm_num at hz
    linarith [dist_triangle z x x₀, mem_ball.mp hxB]
  · simp only [sobolevChainBall, hj, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, mem_ball] at hz ⊢
    have hpow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(j : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    nlinarith

/-- Every ball in `sobolevChainBall` is contained in `ball x₀ (2 * r)`. -/
theorem sobolevChainBall_subset_two_ball {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hxB : x ∈ ball x₀ r) (j : ℕ) :
    sobolevChainBall x₀ x r j ⊆ ball x₀ (2 * r) := by
  induction j with
  | zero => simp [sobolevChainBall]
  | succ j ih => exact (sobolevChainBall_succ_subset hr hxB j).trans ih

/-- Reverse doubling measure comparison between scales `1 ≤ k ≤ j` of `sobolevChainBall`. -/
theorem sobolevChainBall_measure_rev_le [MeasurableSpace X] {c_σ : ℝ≥0} {σ : ℝ} {μ : Measure X}
    (hRD : IsQuantReverseDoublingWith σ c_σ μ) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X)) {j k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) :
    μ (sobolevChainBall x₀ x r j) ≤
      ((max 1 c_σ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ (j - k)) *
        μ (sobolevChainBall x₀ x r k) := by
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, mul_one]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_max_left (1 : ℝ≥0) c_σ)
  · have hk0 : k ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    simp only [sobolevChainBall, hj0, hk0, ↓reduceIte]
    have hpow : (2 : ℝ) ^ (-(j : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by omega)
    have hpow1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hratio : ((2 : ℝ) ^ (-(j : ℤ)) * r) / ((2 : ℝ) ^ (-(k : ℤ)) * r) =
        (2 : ℝ) ^ (-((j - k : ℕ) : ℝ)) := by
      rw [mul_div_mul_right _ _ hr.ne', ← zpow_sub₀ two_ne_zero, ← Real.rpow_intCast]
      congr 1; exact_mod_cast (show -(j : ℤ) - -(k : ℤ) = -((j - k : ℕ) : ℤ) by omega)
    have hc_le : (c_σ : ℝ≥0∞) ≤ (max 1 c_σ : ℝ≥0) := ENNReal.coe_le_coe.mpr (le_max_right _ _)
    refine (hRD.measure_ball_le x (by positivity) (mul_lt_mul_of_pos_right hpow hr)
      ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hr.le hpow1)).trans_lt hdiam)).trans ?_
    rw [hratio, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) (j - k),
      ← Real.rpow_mul zero_le_two, show -((j - k : ℕ) : ℝ) * σ = -σ * ((j - k : ℕ) : ℝ) by ring]
    gcongr

/-- Telescoping dyadic chain estimate bounding `‖u x - u_{2B}‖ₑ` by the dyadic series
`∑' j, μ(B_j)^{s/Q - 1/p} * (∫_{B_j} g₀^p)^{1/p}` (`main.tex`, `\eqref{eq.sigmat}`). -/
theorem sobolev_dyadic_chain_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {c_D c_Q : ℝ≥0} {Q p s : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hQD : IsQuantDoublingWith Q c_Q μ)
    (hp : 1 ≤ p) (hs : 0 < s) {x₀ x : X} {r : ℝ} (hr : 0 < r) (hxB : x ∈ ball x₀ r)
    {u : X → ℝ} (hu_int : IntegrableOnBalls μ u) (hx_leb : IsOpenBallLebesguePoint μ u x) :
    let B₀ := ball x₀ (2 * r)
    let g₀ := fractionalSlobodeckijGrad μ s p B₀ u
    ‖u x - ⨍ w in B₀, u w ∂μ‖ₑ ≤
      ((c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p)) *
        ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) * (μ B₀) ^ (-(s / Q))) *
        ∑' j : ℕ, μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
          (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) := by
  intro B₀ g₀
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < Q := hQD.exp_pos; have hcQ_pos : 0 < c_Q := hQD.const_pos
  let center : ℕ → X := fun j ↦ if j = 0 then x₀ else x
  let rad : ℕ → ℝ := fun j ↦ if j = 0 then 2 * r else (2 : ℝ) ^ (-(j : ℤ)) * r
  have hB_eq : ∀ j : ℕ, sobolevChainBall x₀ x r j = ball (center j) (rad j) := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj <;> simp [sobolevChainBall, center, rad, *]
  have hrad_pos : ∀ j : ℕ, 0 < rad j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj <;> simp only [rad, *, ↓reduceIte] <;> positivity
  have hB0_eq : sobolevChainBall x₀ x r 0 = B₀ := by simp [sobolevChainBall, B₀]
  have hμB_doub : ∀ j : ℕ,
      μ (sobolevChainBall x₀ x r j) ≤ (c_D : ℝ≥0∞) ^ 3 * μ (sobolevChainBall x₀ x r (j + 1)) := by
    intro j; rcases eq_or_ne j 0 with rfl | hj
    · have hsub8 : B₀ ⊆ ball x ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ (-1 : ℤ) * r)) := fun z hz ↦ by
        simp only [mem_ball, B₀] at hz ⊢
        have hxx0 : dist x₀ x < r := by rw [dist_comm]; exact mem_ball.mp hxB
        have htri := dist_triangle z x₀ x; norm_num; linarith
      rw [hB0_eq, show sobolevChainBall x₀ x r 1 = ball x ((2 : ℝ) ^ (-1 : ℤ) * r) by
        simp [sobolevChainBall]]
      exact (measure_mono hsub8).trans (hD.measure_ball_two_pow_mul_le 3 x (by positivity))
    · rw [hB_eq, hB_eq]
      have hr_eq : rad j = 2 * rad (j + 1) := by
        simp only [rad, hj, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]
        rw [show -((j : ℤ) + 1) = -(j : ℤ) + (-1 : ℤ) by omega, zpow_add₀ two_ne_zero,
          zpow_neg_one]; ring
      have h1 : μ (ball (center j) (rad j)) ≤
          (c_D : ℝ≥0∞) * μ (ball (center (j + 1)) (rad (j + 1))) := by
        rw [show center (j + 1) = center j by simp [center, hj], hr_eq]
        exact hD.measure_ball_two_mul_le (center j) (hrad_pos _)
      have hcD_ge1 : (1 : ℝ≥0∞) ≤ c_D := by exact_mod_cast hD.one_le
      calc μ (ball (center j) (rad j))
        _ ≤ 1 * (c_D : ℝ≥0∞) * μ (ball (center (j + 1)) (rad (j + 1))) := h1.trans_eq (by ring)
        _ ≤ ((c_D : ℝ≥0∞) ^ 2) * (c_D : ℝ≥0∞) * μ (ball (center (j + 1)) (rad (j + 1))) := by
            gcongr; exact one_le_pow₀ hcD_ge1
        _ = (c_D : ℝ≥0∞) ^ 3 * μ (ball (center (j + 1)) (rad (j + 1))) := by ring
  let a : ℕ → ℝ := fun j ↦ ⨍ w in sobolevChainBall x₀ x r j, u w ∂μ
  have hpoinc1 := hD.supportsFractionalPoincareWith_one (s := s) (q := 1) (p := p) (t := p)
    le_rfl hp hp (le_min hp hp) hs
  have hqd_rad : ∀ j : ℕ, ENNReal.ofReal (rad j ^ s) ≤
      ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) *
        (μ (sobolevChainBall x₀ x r j) / μ B₀) ^ (s / Q) := fun j ↦ by
    have hcQ_r : (0 : ℝ) < c_Q := by exact_mod_cast hcQ_pos
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hB0_eq, ENNReal.div_self (hD.measure_ball_ne_zero x₀ (by positivity))
        (hD.measure_ball_ne_top x₀ (by positivity)), ENNReal.one_rpow, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1_le : 1 ≤ (1 + (c_Q : ℝ)⁻¹) ^ (s / Q) :=
        Real.one_le_rpow (by linarith [inv_nonneg.mpr hcQ_r.le]) (div_nonneg hs.le hQ_pos.le)
      rw [show rad 0 = 2 * r by simp [rad]]
      nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 2 * r) s]
    · have hpow_lt1 : (2 : ℝ) ^ (-(j : ℤ)) < 1 := zpow_lt_one_of_neg₀ one_lt_two (by omega)
      have hr_lt : rad j < 2 * r := by simp only [rad, hj, ↓reduceIte]; nlinarith
      have hx_in_B0 : center j ∈ B₀ := by
        simp only [center, hj, ↓reduceIte]; exact ball_subset_ball (by linarith) hxB
      have hqd_j := hQD.le_measure_ball_div hx_in_B0 (hrad_pos j) hr_lt
        (hD.measure_ball_pos x₀ (by positivity)) (hD.measure_ball_lt_top x₀ (by positivity))
      rw [← hB_eq j] at hqd_j
      let q_rat : ℝ := rad j / (2 * r)
      have hq_pos : 0 < q_rat := div_pos (hrad_pos j) (by positivity)
      have hpow_le : ENNReal.ofReal q_rat ^ Q ≤
          ENNReal.ofReal ((c_Q : ℝ)⁻¹) * (μ (sobolevChainBall x₀ x r j) / μ B₀) := by
        have hcancel : ((c_Q : ℝ≥0∞))⁻¹ * ((c_Q : ℝ≥0∞) * ENNReal.ofReal q_rat ^ Q) =
            ENNReal.ofReal q_rat ^ Q := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hcQ_pos.ne')
            ENNReal.coe_ne_top, one_mul]
        rw [ENNReal.ofReal_inv_of_pos hcQ_r, ENNReal.ofReal_coe_nnreal]
        exact hcancel.symm.trans_le (mul_le_mul_right hqd_j _)
      have hrpow_sQ := ENNReal.rpow_le_rpow hpow_le (div_nonneg hs.le hQ_pos.le)
      rw [ENNReal.ofReal_rpow_of_pos hq_pos,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hq_pos Q),
        ← Real.rpow_mul hq_pos.le, mul_div_cancel₀ _ hQ_pos.ne',
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hcQ_r)] at hrpow_sQ
      have hradj_eq : rad j ^ s = (2 * r) ^ s * q_rat ^ s := by
        dsimp [q_rat]; rw [← Real.mul_rpow (by positivity) hq_pos.le,
          mul_div_cancel₀ _ (by positivity)]
      rw [hradj_eq, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal ((2 * r) ^ s))]
      have hcq_mono : ENNReal.ofReal ((c_Q : ℝ)⁻¹ ^ (s / Q)) ≤
          ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith)
          (div_nonneg hs.le hQ_pos.le))
      calc ENNReal.ofReal (q_rat ^ s) * ENNReal.ofReal ((2 * r) ^ s)
        _ ≤ (ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q)) *
              (μ (sobolevChainBall x₀ x r j) / μ B₀) ^ (s / Q)) * ENNReal.ofReal ((2 * r) ^ s) := by
            gcongr; exact hrpow_sQ.trans (mul_le_mul_left hcq_mono _)
        _ = ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) *
              (μ (sobolevChainBall x₀ x r j) / μ B₀) ^ (s / Q) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  let C_pre : ℝ≥0∞ := (c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p)) *
    ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) * (μ B₀) ^ (-(s / Q))
  have hstep : ∀ j : ℕ, ‖a (j + 1) - a j‖ₑ ≤
      C_pre * μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) := fun j ↦ by
    have hμj0 : μ (sobolevChainBall x₀ x r j) ≠ 0 := by
      rw [hB_eq]; exact hD.measure_ball_ne_zero _ (hrad_pos j)
    have hμjtop : μ (sobolevChainBall x₀ x r j) ≠ ∞ := by
      rw [hB_eq]; exact hD.measure_ball_ne_top _ (hrad_pos j)
    have hosc := hpoinc1.2.2 (center j) (hrad_pos j) hu_int
    simp only [one_mul, ENNReal.coe_mul,
      ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.coe_rpow_of_nonneg _ hs.le, ENNReal.coe_ofNat, ENNReal.coe_pow,
      ENNReal.rpow_one, one_div_one] at hosc
    rw [← hB_eq j] at hosc
    have hmono_g : (⨍⁻ y in sobolevChainBall x₀ x r j,
        fractionalSlobodeckijGrad μ s p (sobolevChainBall x₀ x r j) u y ^ p ∂μ) ^ (1 / p) ≤
        (⨍⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (laverage_mono_ae (.of_forall fun y ↦
        ENNReal.rpow_le_rpow (fractionalSlobodeckijGrad_mono_set μ s hp_pos.le
          (sobolevChainBall_subset_two_ball hr hxB j) u y) hp_pos.le))
        (one_div_nonneg.mpr hp_pos.le)
    have hsub_avg : ‖a (j + 1) - a j‖ₑ ≤
        (c_D : ℝ≥0∞) ^ 3 * ⨍⁻ y in sobolevChainBall x₀ x r j, ‖u y - a j‖ₑ ∂μ :=
      (TauCeti.enorm_setAverage_sub_le_of_subset (sobolevChainBall_succ_subset hr hxB j)
        (by rw [hB_eq]; exact hD.measure_ball_ne_zero _ (hrad_pos (j + 1)))
        (by rw [hB_eq]; exact hD.measure_ball_ne_top _ (hrad_pos j))
        (by rw [hB_eq]; exact (hu_int (center (j + 1)) (hrad_pos (j + 1))).aestronglyMeasurable)
        (a j)).trans (mul_le_mul_left (ENNReal.div_le_of_le_mul (hμB_doub j)) _)
    have hdiv1 : (μ (sobolevChainBall x₀ x r j) / μ B₀) ^ (s / Q) =
        μ (sobolevChainBall x₀ x r j) ^ (s / Q) * (μ B₀) ^ (-(s / Q)) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_comm]
    have hdiv2 : (⨍⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) =
        μ (sobolevChainBall x₀ x r j) ^ (-(1 / p)) *
          (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    calc ‖a (j + 1) - a j‖ₑ
      _ ≤ (c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p) *
            ENNReal.ofReal (rad j ^ s) *
            (⨍⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)) :=
          hsub_avg.trans (mul_le_mul_right (hosc.trans (by gcongr)) _)
      _ ≤ (c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p) *
            (ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) *
              (μ (sobolevChainBall x₀ x r j) / μ B₀) ^ (s / Q)) *
            (⨍⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)) := by
          gcongr; exact hqd_rad j
      _ = C_pre * μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
            (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) := by
          dsimp [C_pre]; rw [hdiv1, hdiv2, sub_eq_add_neg, ENNReal.rpow_add _ _ hμj0 hμjtop]; ring
  have hrad_tend : Tendsto (fun N : ℕ ↦ rad N) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hrad_pos⟩
    have hpow : Tendsto (fun N : ℕ ↦ ((2⁻¹ : ℝ) ^ N) * r) atTop (𝓝 (0 * r)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const r
    rw [zero_mul] at hpow; refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : N ≠ 0 := by omega
    simp only [rad, hN0, ↓reduceIte, zpow_neg, zpow_natCast, inv_pow]
  have ha_tend : Tendsto a atTop (𝓝 (u x)) := by
    refine (hx_leb.comp hrad_tend).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : N ≠ 0 := by omega
    simp [a, hB_eq, center, hN0]
  have hnorm_tend : Tendsto (fun N : ℕ ↦ ‖a N - a 0‖ₑ) atTop (𝓝 ‖u x - a 0‖ₑ) := by
    simp_rw [← eDist_eq_eNorm_sub]; exact ha_tend.edist tendsto_const_nhds
  have hfin_sum : ∀ N : ℕ, ‖a N - a 0‖ₑ ≤ ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ₑ := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, show a (N + 1) - a 0 = (a N - a 0) + (a (N + 1) - a N) by abel]
      exact (eNorm_add_le _ _).trans (add_le_add_left ih _)
  rw [← show a 0 = ⨍ w in B₀, u w ∂μ by simp [a, hB0_eq]]
  refine le_of_tendsto' hnorm_tend fun N ↦ (hfin_sum N).trans ?_
  calc ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ₑ
    _ ≤ C_pre * ∑ j ∈ Finset.range N, μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
          (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hstep j).trans_eq (by ring)
    _ ≤ C_pre * ∑' j : ℕ, μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
          (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) :=
        mul_le_mul_right (sum_le_tsum _) _

end DyadicChain

end Papers.arxiv_2108_07209
