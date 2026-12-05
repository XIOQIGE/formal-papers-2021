module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_13175.RegularExpr
public import Papers.arxiv_2103_13175.TransferTheorem

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Singularity Analysis: Stirling Bounds, Rouché's Theorem, and `η_k`

This module formalizes the foundational singularity analysis of Section 3.1
(`main.tex:468-645`, `arXiv:2103.13175`), together with reusable
power-series and Gamma helpers:

* Exact Gamma values `Γ(±1/2)`, power-series Cauchy-product helpers, and the nonnegative-coefficient
  boundary modulus bound `norm_le_re_at_boundary`.
* Elementary and Stirling bounds (`eq_EstCk`, `main.tex:534-536`) on `C_k = (2k-2)! / (k-1)!`.
* Rouché's theorem on `|z| = R_k = 1 / √(8 + 8k)` for all `k ≥ 1`, establishing the unique simple
  dominant singularity `η_k ∈ (ρ_k, R_k)` of `R_k(z)` (`eq:EtaBounds`, `eq:lim_Eta_k`).
* Quotient polynomial `ψ_k(z) = Δ_k(z) / (1 - z / η_k)`, exact derivative formula
  `ψ_k(η_k) = -η_k Δ_k'(η_k)` (`eq:psik`), non-vanishing on `closedBall 0 R_k`, and strict
  positivity `ψ_k(x) > 0` on `[0, η_k]`.

## Main definitions

* `rho k`, `radR k`, `eta k` — the dominant singularities `ρ_k`, `η_k` and Rouché radius `R_k`.
* `pPoly k`, `rPoly k`, `sPoly k`, `hPoly k`, `deltaPoly k`, `psiPoly k` — the algebraic
  polynomials of Section 3.1.

## Main results

* `eq_EstCk` — two-sided Stirling estimate (`main.tex:534-536`).
* `norm_pPoly_ge_on_sphere`, `norm_delta_sub_p_lt`, `deltaPoly_zero_count` — Rouché's theorem
  for all `k ≥ 1`.
* `eta_mem_Ioo` (`eq:EtaBounds`), `tendsto_mul_eta_sq` (`eq:lim_Eta_k`), `psiPoly_eval_eta`
  (`eq:psik`), `psiPoly_ne_zero_on_closedBall`, `psiReal_pos_on_Icc`.
-/

public section

open Complex Filter Metric Polynomial Set
open scoped Topology Real BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Reusable Power-Series, Cauchy-Product, and Gamma Helpers -/

/-- Exact value `Γ(-1/2) = -2√π`. -/
public lemma gamma_neg_one_half :
    Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have h1 := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  have hhalf : -(1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) := by ring
  rw [hhalf, Complex.Gamma_one_half_eq] at h1
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [hsqrt] at h1
  linear_combination 2 * h1

/-- Exact value `Γ(1/2) = √π`. -/
public lemma gamma_one_half :
    Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
  norm_num

/-- Complex squaring of principal `1 / 2`-power: `(w ^ (1 / 2 : ℂ)) ^ 2 = w` for all `w : ℂ`. -/
public lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num

/-- A complex power series `∑' n, a n * z^n` with geometric coefficient bound `‖a n‖ ≤ M^n`
(`M > 0`) defines an analytic function with `HasFPowerSeriesOnBall` of radius `M⁻¹`. -/
public theorem hasFPowerSeriesOnBall_tsum_of_bound {a : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ n : ℕ, ‖a n‖ ≤ M ^ n) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal M⁻¹) := by
  set p := FormalMultilinearSeries.ofScalars ℂ a
  set r : NNReal := ⟨M⁻¹, inv_nonneg.mpr (le_of_lt hM)⟩
  have hr_eq : (r : ENNReal) = ENNReal.ofReal M⁻¹ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (le_of_lt hM))]
    rfl
  have hr_le : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, show (r : ℝ) = M⁻¹ from rfl]
    calc ‖a n‖ * (M⁻¹) ^ n ≤ M ^ n * (M⁻¹) ^ n := by gcongr; exact hbound n
      _ = (M * M⁻¹) ^ n := by rw [mul_pow]
      _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hM), one_pow]
  have hpos : (0 : ENNReal) < (r : ENNReal) := by
    rw [hr_eq]; exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hM)
  have hrad : 0 < p.radius := lt_of_lt_of_le hpos hr_le
  have hball := (p.hasFPowerSeriesOnBall hrad).mono hpos hr_le
  rw [hr_eq] at hball
  refine hball.congr fun z _ ↦ ?_
  simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]

/-- Absolute summability of `∑ a n * z^n` when `‖a n‖ ≤ M^n` and `‖z‖ < M⁻¹`. -/
public lemma summable_norm_mul_pow_of_bound {a : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ n : ℕ, ‖a n‖ ≤ M ^ n) {z : ℂ} (hz : ‖z‖ < M⁻¹) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  have hq : M * ‖z‖ < 1 := by
    have := mul_lt_mul_of_pos_left hz hM
    rwa [mul_inv_cancel₀ (ne_of_gt hM)] at this
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) hq)
  rw [norm_mul, norm_pow, mul_pow]
  gcongr
  exact hbound n

/-- Summability of the unshifted Cauchy product for geometrically bounded coefficients on
`‖z‖ < (2 * M)⁻¹`. -/
public lemma summable_cauchy_of_bound {a b : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ M ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ M ^ m)
    {z : ℂ} (hz : ‖z‖ < (2 * M)⁻¹) :
    Summable (fun m : ℕ ↦
      (∑ i ∈ Finset.range (m + 1), a i * b (m - i)) * z ^ m) := by
  have h2q : 2 * M * ‖z‖ < 1 := by
    have := mul_lt_mul_of_pos_left hz (show 0 < 2 * M by positivity)
    rwa [mul_inv_cancel₀ (by positivity : 2 * M ≠ 0)] at this
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) h2q).mul_left (2 : ℝ))
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have h1 : m + 1 ≤ 2 ^ (m + 1) := le_of_lt (Nat.lt_two_pow_self (n := m + 1))
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [pow_succ'] using h2
  have hsum_le : ‖∑ i ∈ Finset.range (m + 1), a i * b (m - i)‖ ≤ ((m + 1 : ℕ) : ℝ) * M ^ m := by
    calc ‖∑ i ∈ Finset.range (m + 1), a i * b (m - i)‖
        ≤ ∑ i ∈ Finset.range (m + 1), ‖a i * b (m - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (m + 1), M ^ m := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [norm_mul]
          calc ‖a i‖ * ‖b (m - i)‖ ≤ M ^ i * M ^ (m - i) :=
                mul_le_mul (ha i) (hb (m - i)) (norm_nonneg _) (by positivity)
            _ = M ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ = ((m + 1 : ℕ) : ℝ) * M ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [norm_mul, norm_pow]
  calc ‖∑ i ∈ Finset.range (m + 1), a i * b (m - i)‖ * ‖z‖ ^ m
      ≤ (((m + 1 : ℕ) : ℝ) * M ^ m) * ‖z‖ ^ m := by gcongr
    _ ≤ (2 * (2 : ℝ) ^ m * M ^ m) * ‖z‖ ^ m := by gcongr
    _ = 2 * (2 * M * ‖z‖) ^ m := by rw [mul_pow, mul_pow]; ring

/-- Summability of the shifted Cauchy product
`(∑ i ∈ Finset.range m, a (i + 1) * b (m - i)) * z^(m + 2)` on `‖z‖ < (2 * M)⁻¹`. -/
public lemma summable_cauchy_shift_of_bound {a b : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ M ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ M ^ m)
    {z : ℂ} (hz : ‖z‖ < (2 * M)⁻¹) :
    Summable (fun m : ℕ ↦
      (∑ i ∈ Finset.range m, a (i + 1) * b (m - i)) * z ^ (m + 2)) := by
  have h2q : 2 * M * ‖z‖ < 1 := by
    have := mul_lt_mul_of_pos_left hz (show 0 < 2 * M by positivity)
    rwa [mul_inv_cancel₀ (by positivity : 2 * M ≠ 0)] at this
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) h2q).mul_left (M * ‖z‖ ^ 2))
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : m ≤ 2 ^ m := le_of_lt (Nat.lt_two_pow_self (n := m))
    exact_mod_cast h1
  have hsum_le : ‖∑ i ∈ Finset.range m, a (i + 1) * b (m - i)‖ ≤ (m : ℝ) * M ^ (m + 1) := by
    calc ‖∑ i ∈ Finset.range m, a (i + 1) * b (m - i)‖
        ≤ ∑ i ∈ Finset.range m, ‖a (i + 1) * b (m - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range m, M ^ (m + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [norm_mul]
          calc ‖a (i + 1)‖ * ‖b (m - i)‖ ≤ M ^ (i + 1) * M ^ (m - i) :=
                mul_le_mul (ha (i + 1)) (hb (m - i)) (norm_nonneg _) (by positivity)
            _ = M ^ (m + 1) := by rw [← pow_add]; congr 1; omega
      _ = (m : ℝ) * M ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [norm_mul, norm_pow]
  calc ‖∑ i ∈ Finset.range m, a (i + 1) * b (m - i)‖ * ‖z‖ ^ (m + 2)
      ≤ ((m : ℝ) * M ^ (m + 1)) * ‖z‖ ^ (m + 2) := by gcongr
    _ ≤ ((2 : ℝ) ^ m * M ^ (m + 1)) * ‖z‖ ^ (m + 2) := by gcongr
    _ = M * ‖z‖ ^ 2 * (2 * M * ‖z‖) ^ m := by
        rw [pow_succ, pow_add, mul_pow, mul_pow]; ring

/-- Shifted Cauchy product identity for generating functions with `a 0 = b 0 = 0`:
`z * (∑' m, a m * z^m) * (∑' m, b m * z^m) = ∑' m, (∑ i ∈ range m, a (i+1) * b (m-i)) * z^(m+2)`. -/
public theorem mul_tsum_mul_tsum_of_bound {a b : ℕ → ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ M ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ M ^ m)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) {z : ℂ} (hz : ‖z‖ < (2 * M)⁻¹) :
    z * ((∑' m : ℕ, a m * z ^ m) * (∑' m : ℕ, b m * z ^ m)) =
      ∑' m : ℕ, (∑ i ∈ Finset.range m, a (i + 1) * b (m - i)) * z ^ (m + 2) := by
  have hzM : ‖z‖ < M⁻¹ := by
    have hinv : (2 * M)⁻¹ < M⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hM]; linarith
    exact lt_trans hz hinv
  have ha_norm := summable_norm_mul_pow_of_bound hM ha hzM
  have hb_norm := summable_norm_mul_pow_of_bound hM hb hzM
  have hc_sum := summable_cauchy_of_bound hM ha hb hz
  have hprod : (∑' m : ℕ, a m * z ^ m) * (∑' m : ℕ, b m * z ^ m) =
      ∑' m : ℕ, (∑ i ∈ Finset.range (m + 1), a i * b (m - i)) * z ^ m := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : z ^ i * z ^ (m - i) = z ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc a i * z ^ i * (b (m - i) * z ^ (m - i))
        = a i * b (m - i) * (z ^ i * z ^ (m - i)) := by ring
      _ = a i * b (m - i) * z ^ m := by rw [hpow]
  rw [hprod, ← tsum_mul_left, (hc_sum.mul_left z).tsum_eq_zero_add]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, ha0, zero_mul, mul_zero,
    zero_add]
  refine tsum_congr fun m ↦ ?_
  have hrange : ∑ i ∈ Finset.range (m + 1 + 1), a i * b (m + 1 - i) =
      ∑ i ∈ Finset.range m, a (i + 1) * b (m - i) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp [ha0, hb0]
  rw [hrange]; ring

/-- If `f` is holomorphic on `Metric.ball 0 R`, then
`HasSum (fun n ↦ taylorCoeff f n * z^n) (f z)` throughout `Metric.ball 0 R`. -/
public theorem hasSum_taylorCoeff_on_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) := by
  rw [mem_ball_zero_iff] at hz
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hz
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt
  set r' : NNReal := ⟨r, le_of_lt hr_pos⟩
  have hclosed : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hr_lt
  have hball := (hf.mono hclosed).hasFPowerSeriesOnBall (show (0 : NNReal) < r' from hr_pos)
  have hmem : z ∈ Metric.eball (0 : ℂ) (r' : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    exact hr_gt
  have hsum := hball.hasSum hmem
  simp only [zero_add] at hsum
  have hpeq : cauchyPowerSeries f 0 r' =
      FormalMultilinearSeries.ofScalars ℂ (fun k ↦ cauchyPowerSeries f 0 r' k (fun _ ↦ 1)) := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    have hm := (cauchyPowerSeries f 0 r' k).map_smul_univ v (fun _ : Fin k ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one] at hm
    rw [hm, FormalMultilinearSeries.ofScalars]
    simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, mul_comm]
  have hhat : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ cauchyPowerSeries f 0 r' k (fun _ ↦ 1))) 0 := by
    have h0 := hball.hasFPowerSeriesAt
    rwa [hpeq] at h0
  have hcoeff : ∀ n : ℕ, cauchyPowerSeries f 0 r' n (fun _ ↦ z) = taylorCoeff f n * z ^ n := by
    intro n
    have h1 : cauchyPowerSeries f 0 r' n (fun _ ↦ z) =
        z ^ n * cauchyPowerSeries f 0 r' n (fun _ ↦ 1) := by
      have hm := (cauchyPowerSeries f 0 r' n).map_smul_univ (fun _ : Fin n ↦ z)
        (fun _ : Fin n ↦ (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
      exact hm
    rw [h1, ← taylorCoeff_eq_of_hasFPowerSeriesAt hhat n, mul_comm]
  simpa only [hcoeff] using hsum

/-- Maximum modulus via nonnegative Taylor coefficients: if `f` is holomorphic on `ball 0 R`
(`R > 0`), continuous on `closedBall 0 R`, and has nonnegative real Taylor coefficients at `0`,
then `‖f z‖ ≤ (f (R : ℂ)).re` for every `z ∈ closedBall 0 R`. -/
public theorem norm_le_re_at_boundary {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    {a : ℕ → ℝ} (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (ha_coeff : ∀ n : ℕ, taylorCoeff f n = (a n : ℂ))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ (f (R : ℂ)).re := by
  have hinner : ∀ t : ℝ, 0 ≤ t → t < 1 → ‖f ((t : ℂ) * z)‖ ≤ (f ((t * R : ℝ) : ℂ)).re := by
    intro t ht0 ht1
    have htz_norm : ‖(t : ℂ) * z‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have htR_norm : ‖((t * R : ℝ) : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (le_of_lt hR))]
      nlinarith
    have hsum_z := hasSum_taylorCoeff_on_ball hf_diff (mem_ball_zero_iff.mpr htz_norm)
    have hsum_R := hasSum_taylorCoeff_on_ball hf_diff (mem_ball_zero_iff.mpr htR_norm)
    simp_rw [ha_coeff] at hsum_z hsum_R
    have hsum_R_real : HasSum (fun n : ℕ ↦ a n * (t * R) ^ n) (f ((t * R : ℝ) : ℂ)).re := by
      have hre := Complex.reCLM.hasSum hsum_R
      refine hre.congr_fun fun n ↦ ?_
      simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hle_term : ∀ n : ℕ, ‖(a n : ℂ) * ((t : ℂ) * z) ^ n‖ ≤ a n * (t * R) ^ n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg n),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      have ha0 := ha_nonneg n
      gcongr
    have hsum_norm : Summable (fun n : ℕ ↦ ‖(a n : ℂ) * ((t : ℂ) * z) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hsum_R_real.summable
    calc ‖f ((t : ℂ) * z)‖ = ‖∑' n : ℕ, (a n : ℂ) * ((t : ℂ) * z) ^ n‖ := by rw [hsum_z.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖(a n : ℂ) * ((t : ℂ) * z) ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, a n * (t * R) ^ n :=
          hsum_norm.tsum_le_tsum hle_term hsum_R_real.summable
      _ = (f ((t * R : ℝ) : ℂ)).re := hsum_R_real.tsum_eq
  have ht_z : Tendsto (fun t : ℝ ↦ ‖f ((t : ℂ) * z)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖f z‖) := by
    have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall 0 R] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * z) := by fun_prop
        have ht1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 1))
        simpa using ht1
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht.1]
        have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
        nlinarith [ht.1, ht.2, norm_nonneg z]
    exact ((hf_cont z hz).tendsto.comp hmap).norm
  have ht_R : Tendsto (fun t : ℝ ↦ (f ((t * R : ℝ) : ℂ)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (f (R : ℂ)).re) := by
    have hR_mem : (R : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hmap : Tendsto (fun t : ℝ ↦ ((t * R : ℝ) : ℂ)) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall 0 R] (R : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ ((t * R : ℝ) : ℂ)) := by fun_prop
        have ht1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 1))
        simpa using ht1
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos ht.1 hR)]
        nlinarith [ht.2]
    exact Complex.continuous_re.continuousAt.tendsto.comp ((hf_cont _ hR_mem).tendsto.comp hmap)
  refine le_of_tendsto_of_tendsto ht_z ht_R ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact hinner t (le_of_lt ht.1) ht.2

/-! ### Elementary and Stirling Bounds on `C_k` -/

/-- Exact step recurrence `C_{k+1} = 2(2k - 1) C_k` for `k ≥ 1`. -/
public lemma C_k_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    C_k (k + 1) = 2 * (2 * k - 1) * C_k k := by
  have h1 := C_k_mul_factorial (k := k + 1) (by omega)
  have h2 := C_k_mul_factorial (k := k) hk
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hleft : C_k (k + 1) * k.factorial = (2 * k).factorial := by
    simpa [Nat.add_sub_cancel, show 2 * (k + 1) - 2 = 2 * k by omega] using h1
  have hfac2 : (2 * k).factorial = 2 * k * (2 * k - 1) * (2 * k - 2).factorial := by
    have hstep1 : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
      cases h : 2 * k with
      | zero => omega
      | succ m => rw [Nat.factorial_succ]; simp
    have hstep2 : (2 * k - 1).factorial = (2 * k - 1) * (2 * k - 2).factorial := by
      cases h : 2 * k - 1 with
      | zero => omega
      | succ m =>
        rw [Nat.factorial_succ]
        congr 2; omega
    rw [hstep1, hstep2]; ring
  have hfac_k : k.factorial = k * (k - 1).factorial := by
    cases h : k with
    | zero => omega
    | succ m => rw [Nat.factorial_succ]; simp
  have heq : C_k (k + 1) * k.factorial = (2 * (2 * k - 1) * C_k k) * k.factorial := by
    rw [hleft, hfac2]
    have : (2 * (2 * k - 1) * C_k k) * k.factorial =
        2 * k * (2 * k - 1) * (C_k k * (k - 1).factorial) := by
      rw [hfac_k]; ring
    rw [this, h2]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne) heq

/-- Positivity `0 < C_k k` for all `k ≥ 1`. -/
public lemma C_k_pos {k : ℕ} (hk : 1 ≤ k) : 0 < C_k k := by
  have h := C_k_mul_factorial hk
  have hne : C_k k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h
    exact Nat.factorial_ne_zero (2 * k - 2) h.symm
  exact Nat.pos_of_ne_zero hne

/-- Elementary upper bound `C_k ≤ (4 k)^(k - 1)` for all `k ≥ 1`. -/
public theorem C_k_le_pow {k : ℕ} (hk : 1 ≤ k) :
    (C_k k : ℝ) ≤ (4 * (k : ℝ)) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
      have h1 := C_k_mul_factorial (k := 1) (le_refl 1)
      have hC1 : C_k 1 = 1 := by simpa using h1
      simp [hC1]
  | succ m hm ih =>
      rw [C_k_succ_eq hm, Nat.add_sub_cancel]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      push_cast
      rw [hsub]
      have h1 : 2 * (2 * (m : ℝ) - 1) ≤ 4 * ((m : ℝ) + 1) := by linarith
      have h2 : (4 * (m : ℝ)) ^ (m - 1) ≤ (4 * ((m : ℝ) + 1)) ^ (m - 1) := by
        gcongr; linarith
      calc 2 * (2 * (m : ℝ) - 1) * (C_k m : ℝ)
          ≤ (4 * ((m : ℝ) + 1)) * (4 * (m : ℝ)) ^ (m - 1) := by
            have hC0 : (0 : ℝ) ≤ (C_k m : ℝ) := Nat.cast_nonneg _
            nlinarith
        _ ≤ (4 * ((m : ℝ) + 1)) * (4 * ((m : ℝ) + 1)) ^ (m - 1) := by gcongr
        _ = (4 * ((m : ℝ) + 1)) ^ m := by
            rw [← pow_succ', show (m - 1) + 1 = m by omega]

/-- Key ratio bound `C_k / (8 + 8k)^k ≤ 1 / (4 * 2^k * (k + 1))` for all `k ≥ 1`. -/
public theorem C_k_div_eight_add_pow_le {k : ℕ} (hk : 1 ≤ k) :
    (C_k k : ℝ) / (8 + 8 * (k : ℝ)) ^ k ≤ 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h8 : (8 + 8 * (k : ℝ)) ^ k = (8 * ((k : ℝ) + 1)) ^ k := by congr 1; ring
  rw [h8]
  have hpow : (8 * ((k : ℝ) + 1)) ^ k = (8 * ((k : ℝ) + 1)) ^ (k - 1) * (8 * ((k : ℝ) + 1)) := by
    rw [← pow_succ, show (k - 1) + 1 = k by omega]
  have hfrac : (4 * (k : ℝ)) ^ (k - 1) / (8 * ((k : ℝ) + 1)) ^ (k - 1) ≤
      (1 / 2 : ℝ) ^ (k - 1) := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ (k - 1)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htwo : (1 / 2 : ℝ) ^ (k - 1) / (8 * ((k : ℝ) + 1)) = 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := by
    rw [one_div_pow, div_div]
    have h2k : (2 : ℝ) ^ (k - 1) * 8 = 4 * 2 ^ k := by
      have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        rw [← pow_succ, show (k - 1) + 1 = k by omega]
      rw [this]; ring
    congr 1; linear_combination ((k : ℝ) + 1) * h2k
  calc (C_k k : ℝ) / (8 * ((k : ℝ) + 1)) ^ k
      ≤ (4 * (k : ℝ)) ^ (k - 1) / (8 * ((k : ℝ) + 1)) ^ k := by
        gcongr; exact C_k_le_pow hk
    _ = ((4 * (k : ℝ)) ^ (k - 1) / (8 * ((k : ℝ) + 1)) ^ (k - 1)) / (8 * ((k : ℝ) + 1)) := by
        rw [hpow, div_mul_eq_div_div]
    _ ≤ (1 / 2 : ℝ) ^ (k - 1) / (8 * ((k : ℝ) + 1)) := by gcongr
    _ = 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := htwo

/-- Upper Stirling bound `n! ≤ n^(n + 1/2) * exp (1 - n)` for all `n ≥ 1` (`main.tex:518`). -/
public lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (1 - (n : ℝ)) := by
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    cases n with
    | zero => omega
    | succ m => exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hanti
  have hrhs : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) =
      (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (1 - (n : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, Real.rpow_add hn_pos,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_sub, ← Real.exp_nat_mul, mul_one]
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hexp : Real.exp (n : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hsq2, hexp]
  linarith

/-- Two-sided Stirling estimate (`eq:EstCk`, `main.tex:534-536`):
for all `k ≥ 2`,
`√(2π) * 2^(2k - 3/2) * (k - 1)^(k - 1) / exp k ≤ C_k` and
`C_k ≤ 2^(2k - 3/2) * (k - 1)^(k - 1) / (√(2π) * exp (k - 2))`. -/
public theorem eq_EstCk {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (2 * (k : ℝ) - 3 / 2) * ((k : ℝ) - 1) ^ (k - 1) /
        Real.exp (k : ℝ) ≤ (C_k k : ℝ) ∧
    (C_k k : ℝ) ≤
      (2 : ℝ) ^ (2 * (k : ℝ) - 3 / 2) * ((k : ℝ) - 1) ^ (k - 1) /
        (Real.sqrt (2 * Real.pi) * Real.exp ((k : ℝ) - 2)) := by
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
    simp only [m]; rw [Nat.cast_sub (by omega)]; simp
  have h2m_eq : 2 * k - 2 = 2 * m := by omega
  have hC : (C_k k : ℝ) = ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
    have hmul := C_k_mul_factorial (k := k) (by omega)
    rw [h2m_eq] at hmul
    have hcast : (C_k k : ℝ) * (m.factorial : ℝ) = ((2 * m).factorial : ℝ) := by
      exact_mod_cast hmul
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hcast
  have h2_pow : (2 : ℝ) ^ (2 * (k : ℝ) - 3 / 2) = (2 : ℝ) ^ (2 * m) * Real.sqrt 2 := by
    rw [show 2 * (k : ℝ) - 3 / 2 = (2 * (m : ℝ)) + 1 / 2 by linarith,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hlow_2m := Stirling.le_factorial_stirling (2 * m)
  have hup_m := factorial_le_stirling_upper hm1
  have hup_2m := factorial_le_stirling_upper (show 1 ≤ 2 * m by omega)
  have hlow_m := Stirling.le_factorial_stirling m
  have hsqrt_m : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  constructor
  · rw [hC, ← hm_cast]
    have hnum : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
        (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
        Real.sqrt (2 * Real.pi) * Real.sqrt 2 * Real.sqrt (m : ℝ) *
          ((2 : ℝ) ^ (2 * m) * (m : ℝ) ^ (2 * m) / Real.exp (2 * (m : ℝ))) := by
      rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl,
        show 2 * Real.pi * (2 * (m : ℝ)) = (2 * Real.pi) * 2 * (m : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        div_pow, mul_pow, ← Real.exp_nat_mul]
      rw [show ((2 * m : ℕ) : ℝ) * 1 = 2 * (m : ℝ) by push_cast; ring]
    have hden : (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (1 - (m : ℝ)) =
        (m : ℝ) ^ m * Real.sqrt (m : ℝ) * (Real.exp 1 / Real.exp (m : ℝ)) := by
      rw [Real.rpow_add hm_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_sub]
    have hstep : (Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
        (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) /
        ((m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (1 - (m : ℝ))) ≤
        ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
      gcongr
    refine le_trans (le_of_eq ?_) hstep
    rw [hnum, hden, h2_pow, show (k : ℝ) = (m : ℝ) + 1 by linarith,
      Real.exp_add, show 2 * (m : ℝ) = (m : ℝ) + (m : ℝ) by ring, Real.exp_add,
      show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m by rw [two_mul, pow_add]]
    have hmp : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
    have hexp_m : Real.exp (m : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hexp_1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp [hsqrt_m, hmp, hexp_m, hexp_1]
  · rw [hC, ← hm_cast]
    have hnum : ((2 * m : ℕ) : ℝ) ^ (((2 * m : ℕ) : ℝ) + 1 / 2) *
        Real.exp (1 - ((2 * m : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * m) * (m : ℝ) ^ (2 * m) * Real.sqrt 2 * Real.sqrt (m : ℝ) *
          (Real.exp 1 / Real.exp (2 * (m : ℝ))) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_sub,
        show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      ring
    have hden : Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m =
        Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) * ((m : ℝ) ^ m / Real.exp (m : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), div_pow, ← Real.exp_nat_mul, mul_one]
    have hstep : ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ≤
        (((2 * m : ℕ) : ℝ) ^ (((2 * m : ℕ) : ℝ) + 1 / 2) *
          Real.exp (1 - ((2 * m : ℕ) : ℝ))) /
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
      gcongr
    refine le_trans hstep (le_of_eq ?_)
    rw [hnum, hden, h2_pow, show (k : ℝ) - 2 = (m : ℝ) - 1 by linarith,
      Real.exp_sub, show 2 * (m : ℝ) = (m : ℝ) + (m : ℝ) by ring, Real.exp_add,
      show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m by rw [two_mul, pow_add]]
    have hmp : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
    have hexp_m : Real.exp (m : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hexp_1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp [hsqrt_m, hsqrt_2pi, hmp, hexp_m, hexp_1]

/-! ### Polynomials of Section 3.1 and Rouché's Theorem -/

/-- Dominant singularity `ρ_k = 1 / (1 + √(8 + 8k))` of standard regular expressions `B_k(z)`. -/
public noncomputable def rho (k : ℕ) : ℝ :=
  (1 + Real.sqrt (8 + 8 * (k : ℝ)))⁻¹

/-- Rouché circle radius `R_k = 1 / √(8 + 8k)`. -/
public noncomputable def radR (k : ℕ) : ℝ :=
  (Real.sqrt (8 + 8 * (k : ℝ)))⁻¹

/-- Discriminant polynomial `p_k(z) = 1 - 2z - (7 + 8k)z²` of `B_k(z)`. -/
public noncomputable def pPoly (k : ℕ) : Polynomial ℂ :=
  1 - Polynomial.C 2 * Polynomial.X - Polynomial.C (7 + 8 * (k : ℂ)) * Polynomial.X ^ 2

/-- Polynomial `r_k(z) = 1 - z + 2 C_k z^(2k+1)` (`main.tex:480`). -/
public noncomputable def rPoly (k : ℕ) : Polynomial ℂ :=
  1 - Polynomial.X + Polynomial.C (2 * (C_k k : ℂ)) * Polynomial.X ^ (2 * k + 1)

/-- Polynomial `s_k(z) = (1 + k) + C_k² z^(4k)` (`main.tex:481`). -/
public noncomputable def sPoly (k : ℕ) : Polynomial ℂ :=
  Polynomial.C (1 + (k : ℂ)) + Polynomial.C ((C_k k : ℂ) ^ 2) * Polynomial.X ^ (4 * k)

/-- Polynomial `h_k(z) = 1 - z - C_k z^(2k+1)` (`main.tex:491`). -/
public noncomputable def hPoly (k : ℕ) : Polynomial ℂ :=
  1 - Polynomial.X - Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k + 1)

/-- Discriminant polynomial `Δ_k(z) = p_k(z) + 4 C_k z^(2k+1) h_k(z)` (`main.tex:486`). -/
public noncomputable def deltaPoly (k : ℕ) : Polynomial ℂ :=
  pPoly k + 4 * Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k + 1) * hPoly k

/-- Real-valued version of `p_k(x)`. -/
public noncomputable def pReal (k : ℕ) (x : ℝ) : ℝ :=
  1 - 2 * x - (7 + 8 * (k : ℝ)) * x ^ 2

/-- Real-valued version of `h_k(x)`. -/
public noncomputable def hReal (k : ℕ) (x : ℝ) : ℝ :=
  1 - x - (C_k k : ℝ) * x ^ (2 * k + 1)

/-- Real-valued version of `Δ_k(x)`. -/
public noncomputable def deltaReal (k : ℕ) (x : ℝ) : ℝ :=
  pReal k x + 4 * (C_k k : ℝ) * x ^ (2 * k + 1) * hReal k x

/-- Evaluation formula for `pPoly`. -/
public lemma pPoly_eval (k : ℕ) (z : ℂ) :
    (pPoly k).eval z = 1 - 2 * z - (7 + 8 * (k : ℂ)) * z ^ 2 := by
  simp [pPoly]

/-- Evaluation formula for `rPoly`. -/
public lemma rPoly_eval (k : ℕ) (z : ℂ) :
    (rPoly k).eval z = 1 - z + 2 * (C_k k : ℂ) * z ^ (2 * k + 1) := by
  simp [rPoly]

/-- Evaluation formula for `sPoly`. -/
public lemma sPoly_eval (k : ℕ) (z : ℂ) :
    (sPoly k).eval z = 1 + (k : ℂ) + (C_k k : ℂ) ^ 2 * z ^ (4 * k) := by
  simp [sPoly]

/-- Evaluation formula for `hPoly`. -/
public lemma hPoly_eval (k : ℕ) (z : ℂ) :
    (hPoly k).eval z = 1 - z - (C_k k : ℂ) * z ^ (2 * k + 1) := by
  simp [hPoly]

/-- Evaluation formula for `deltaPoly`. -/
public lemma deltaPoly_eval (k : ℕ) (z : ℂ) :
    (deltaPoly k).eval z =
      (pPoly k).eval z + 4 * (C_k k : ℂ) * z ^ (2 * k + 1) * (hPoly k).eval z := by
  simp [deltaPoly, mul_assoc]

/-- Evaluation formula for the real polynomial `hReal`. -/
public lemma hReal_apply (k : ℕ) (x : ℝ) :
    hReal k x = 1 - x - (C_k k : ℝ) * x ^ (2 * k + 1) := by rfl

/-- Reciprocal of `rho k`: `(rho k)⁻¹ = 1 + √(8 + 8k)`. -/
public lemma inv_rho (k : ℕ) : (rho k)⁻¹ = 1 + Real.sqrt (8 + 8 * (k : ℝ)) := by
  rw [rho, inv_inv]

/-- Reciprocal of `radR k`: `(radR k)⁻¹ = √(8 + 8k)`. -/
public lemma inv_radR (k : ℕ) : (radR k)⁻¹ = Real.sqrt (8 + 8 * (k : ℝ)) := by
  rw [radR, inv_inv]

/-- Evaluation formula for the derivative of `deltaPoly k`. -/
public lemma derivative_deltaPoly_eval (k : ℕ) (z : ℂ) :
    (Polynomial.derivative (deltaPoly k)).eval z =
      (-2 - 2 * (7 + 8 * (k : ℂ)) * z) +
      4 * (C_k k : ℂ) * (((2 * k + 1 : ℕ) : ℂ) * z ^ (2 * k) * (hPoly k).eval z +
        z ^ (2 * k + 1) * (-1 - (C_k k : ℂ) * (((2 * k + 1 : ℕ) : ℂ) * z ^ (2 * k)))) := by
  simp only [deltaPoly, pPoly, hPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_one, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.derivative_ofNat,
    zero_sub, zero_mul, mul_zero, zero_add, add_zero, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_ofNat, Nat.add_sub_cancel]
  ring

/-- Exact discriminant identity `r_k(z)² - 8 z² s_k(z) = Δ_k(z)`. -/
public lemma rPoly_sq_sub_eq_deltaPoly (k : ℕ) (z : ℂ) :
    ((rPoly k).eval z) ^ 2 - 8 * z ^ 2 * (sPoly k).eval z = (deltaPoly k).eval z := by
  rw [rPoly_eval, sPoly_eval, deltaPoly_eval, pPoly_eval, hPoly_eval]
  have hpow : (z ^ (2 * k + 1)) ^ 2 = z ^ 2 * z ^ (4 * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  calc (1 - z + 2 * (C_k k : ℂ) * z ^ (2 * k + 1)) ^ 2 -
        8 * z ^ 2 * (1 + (k : ℂ) + (C_k k : ℂ) ^ 2 * z ^ (4 * k))
      = 1 - 2 * z - (7 + 8 * (k : ℂ)) * z ^ 2 +
          4 * (C_k k : ℂ) * z ^ (2 * k + 1) * (1 - z) +
          4 * (C_k k : ℂ) ^ 2 * (z ^ (2 * k + 1)) ^ 2 -
          8 * (C_k k : ℂ) ^ 2 * (z ^ 2 * z ^ (4 * k)) := by ring
    _ = 1 - 2 * z - (7 + 8 * (k : ℂ)) * z ^ 2 +
          4 * (C_k k : ℂ) * z ^ (2 * k + 1) * (1 - z) -
          4 * (C_k k : ℂ) ^ 2 * (z ^ (2 * k + 1)) ^ 2 := by rw [hpow]; ring
    _ = 1 - 2 * z - (7 + 8 * (k : ℂ)) * z ^ 2 +
          4 * (C_k k : ℂ) * z ^ (2 * k + 1) *
            (1 - z - (C_k k : ℂ) * z ^ (2 * k + 1)) := by ring

/-- `deltaPoly` evaluated at a real number equals `(deltaReal k x : ℂ)`. -/
public lemma deltaPoly_eval_ofReal (k : ℕ) (x : ℝ) :
    (deltaPoly k).eval (x : ℂ) = (deltaReal k x : ℂ) := by
  rw [deltaPoly_eval, pPoly_eval, hPoly_eval, deltaReal, pReal, hReal]
  push_cast
  ring

/-- Positivity of `rho k`. -/
public lemma rho_pos (k : ℕ) : 0 < rho k := by
  rw [rho]; positivity

/-- Positivity of `radR k`. -/
public lemma radR_pos (k : ℕ) : 0 < radR k := by
  rw [radR]; positivity

/-- Ordering `rho k < radR k`. -/
public lemma rho_lt_radR (k : ℕ) : rho k < radR k := by
  rw [rho, radR]
  have hs : 0 < Real.sqrt (8 + 8 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  exact inv_strictAnti₀ hs (by linarith)

/-- Upper bound `radR k ≤ 1 / 4` for `k ≥ 1`. -/
public lemma radR_le_quarter {k : ℕ} (hk : 1 ≤ k) : radR k ≤ 1 / 4 := by
  rw [radR, one_div, inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
  have h16 : (16 : ℝ) ≤ 8 + 8 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (8 + 8 * (k : ℝ)) := Real.sqrt_le_sqrt h16

/-- Square of `radR k`: `(radR k)^2 = (8 + 8k)⁻¹`. -/
public lemma radR_sq (k : ℕ) : (radR k) ^ 2 = (8 + 8 * (k : ℝ))⁻¹ := by
  rw [radR, inv_pow, Real.sq_sqrt (by positivity)]

/-- `rho k` is a root of `pReal k`. -/
public lemma pReal_rho (k : ℕ) : pReal k (rho k) = 0 := by
  set s := Real.sqrt (8 + 8 * (k : ℝ))
  have hs2 : s ^ 2 = 8 + 8 * (k : ℝ) := Real.sq_sqrt (by positivity)
  have h1s : 1 + s ≠ 0 := by positivity
  have hrho : rho k = (1 + s)⁻¹ := rfl
  rw [pReal, hrho, inv_pow]
  have h78 : 7 + 8 * (k : ℝ) = s ^ 2 - 1 := by linarith
  rw [h78]
  field_simp [h1s]
  ring

/-- `rho k` is a root of `pPoly k`. -/
public lemma pPoly_eval_rho (k : ℕ) : (pPoly k).eval (rho k : ℂ) = 0 := by
  rw [pPoly_eval]
  have h : (1 : ℂ) - 2 * (rho k : ℂ) - (7 + 8 * (k : ℂ)) * (rho k : ℂ) ^ 2 =
      ((pReal k (rho k) : ℝ) : ℂ) := by
    rw [pReal]; push_cast; ring
  rw [h, pReal_rho, Complex.ofReal_zero]

/-- Elementary lower bound `2 R_k - R_k² ≤ ‖p_k(z)‖` on `‖z‖ = R_k` for ALL `k ≥ 1`. -/
public theorem norm_pPoly_ge_on_sphere {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) (radR k)) :
    2 * radR k - (radR k) ^ 2 ≤ ‖(pPoly k).eval z‖ := by
  set R := radR k
  have hR_pos : 0 < R := radR_pos k
  have hR_le : R ≤ 1 / 4 := radR_le_quarter hk
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
  set w : ℂ := z / (R : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_div, hz_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      div_self (ne_of_gt hR_pos)]
  set c : ℝ := w.re
  set s : ℝ := w.im
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 := Complex.normSq_apply w
    rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow] at h1
    nlinarith
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_sq_le : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have h78 : (7 + 8 * (k : ℝ)) * R ^ 2 = 1 - R ^ 2 := by
    have hR2 : R ^ 2 = (8 + 8 * (k : ℝ))⁻¹ := radR_sq k
    have h8pos : (8 + 8 * (k : ℝ)) ≠ 0 := by positivity
    rw [hR2]; field_simp [h8pos]; ring
  have hz_eq : z = (R : ℂ) * w := by rw [mul_div_cancel₀ _ hR_ne]
  have h78C : (7 + 8 * (k : ℂ)) * (R : ℂ) ^ 2 = 1 - (R : ℂ) ^ 2 := by
    exact_mod_cast h78
  have hrewrite : (pPoly k).eval z =
      1 - ((2 * R : ℝ) : ℂ) * w - ((1 - R ^ 2 : ℝ) : ℂ) * w ^ 2 := by
    rw [pPoly_eval, hz_eq, mul_pow]
    push_cast
    linear_combination -w ^ 2 * h78C
  have hre : ((pPoly k).eval z).re = 1 - 2 * R * c - (1 - R ^ 2) * (2 * c ^ 2 - 1) := by
    rw [hrewrite]
    simp only [sub_re, one_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      sq, c]
    have hs_eq : w.im = s := rfl
    rw [hs_eq]
    linear_combination (1 - R ^ 2) * hcs
  have him : ((pPoly k).eval z).im = -(2 * R * s + (1 - R ^ 2) * (2 * c * s)) := by
    rw [hrewrite]
    simp only [sub_im, one_im, mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      sq, c, s]
    ring
  have hnorm_sq : ‖(pPoly k).eval z‖ ^ 2 =
      (2 * R - R ^ 2) ^ 2 + 4 * R ^ 3 * (1 - c) + 4 * (1 - R ^ 2) * (1 - c ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    linear_combination (2 * R + 2 * (1 - R ^ 2) * c) ^ 2 * hs2
  have hpos_lhs : 0 ≤ 2 * R - R ^ 2 := by nlinarith
  have hsq_ge : (2 * R - R ^ 2) ^ 2 ≤ ‖(pPoly k).eval z‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : 0 ≤ 4 * R ^ 3 * (1 - c) := by nlinarith [pow_nonneg (le_of_lt hR_pos) 3]
    have h2 : 0 ≤ 4 * (1 - R ^ 2) * (1 - c ^ 2) := by nlinarith
    linarith
  nlinarith [norm_nonneg ((pPoly k).eval z)]

/-- Rouché strict inequality `‖Δ_k(z) - p_k(z)‖ < ‖p_k(z)‖` on `‖z‖ = R_k` for ALL `k ≥ 1`. -/
public theorem norm_delta_sub_p_lt {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) (radR k)) :
    ‖(deltaPoly k).eval z - (pPoly k).eval z‖ < ‖(pPoly k).eval z‖ := by
  set R := radR k
  have hR_pos : 0 < R := radR_pos k
  have hR_le : R ≤ 1 / 4 := radR_le_quarter hk
  have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
  have hR2k : R ^ (2 * k) = ((8 + 8 * (k : ℝ)) ^ k)⁻¹ := by
    rw [pow_mul, radR_sq, inv_pow]
  have hCR2k : (C_k k : ℝ) * R ^ (2 * k) ≤ 1 / 16 := by
    rw [hR2k, ← div_eq_mul_inv]
    refine le_trans (C_k_div_eight_add_pow_le hk) ?_
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCR2k1 : (C_k k : ℝ) * R ^ (2 * k + 1) ≤ R / 16 := by
    rw [pow_succ]; nlinarith
  have hh_norm : ‖(hPoly k).eval z‖ ≤ 1 + R + R / 16 := by
    rw [hPoly_eval]
    calc ‖1 - z - (C_k k : ℂ) * z ^ (2 * k + 1)‖
        ≤ ‖1 - z‖ + ‖(C_k k : ℂ) * z ^ (2 * k + 1)‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z‖) + ‖(C_k k : ℂ) * z ^ (2 * k + 1)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 1 + R + (C_k k : ℝ) * R ^ (2 * k + 1) := by
          rw [norm_one, hz_norm, norm_mul, norm_pow, hz_norm, Complex.norm_natCast]
      _ ≤ 1 + R + R / 16 := by linarith
  have hdiff : ‖(deltaPoly k).eval z - (pPoly k).eval z‖ ≤ (4 * (R / 16)) * (1 + R + R / 16) := by
    rw [deltaPoly_eval, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast, norm_pow, hz_norm]
    have h0 : 0 ≤ 4 * ((C_k k : ℝ) * R ^ (2 * k + 1)) := by positivity
    calc 4 * (C_k k : ℝ) * R ^ (2 * k + 1) * ‖(hPoly k).eval z‖
        = 4 * ((C_k k : ℝ) * R ^ (2 * k + 1)) * ‖(hPoly k).eval z‖ := by ring
      _ ≤ 4 * (R / 16) * (1 + R + R / 16) := by gcongr
  have hp_ge := norm_pPoly_ge_on_sphere hk hz
  nlinarith

/-- On `ball 0 (radR k)`, `pPoly k` has exactly one zero (counted with multiplicity),
namely `rho k`. -/
private lemma pPoly_zero_count {k : ℕ} (hk : 1 ≤ k) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) (radR k),
      analyticOrderNatAt (fun w ↦ (pPoly k).eval w) z) = 1 := by
  set R := radR k
  have hR_pos : 0 < R := radR_pos k
  have hrho_mem : (rho k : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rho_pos k)]
    exact rho_lt_radR k
  set s := Real.sqrt (8 + 8 * (k : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ge4 : 4 ≤ s := by
    have h16 : (16 : ℝ) ≤ 8 + 8 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ s := Real.sqrt_le_sqrt h16
  have hs2 : s ^ 2 = 8 + 8 * (k : ℝ) := Real.sq_sqrt (by positivity)
  have h78_eq : 7 + 8 * (k : ℝ) = s ^ 2 - 1 := by linarith
  set rNeg : ℝ := -(1 + s) / (7 + 8 * (k : ℝ))
  have hfactor : ∀ w : ℂ,
      (pPoly k).eval w = -(7 + 8 * (k : ℂ)) * (w - (rho k : ℂ)) * (w - (rNeg : ℂ)) := by
    intro w
    rw [pPoly_eval]
    have h1 : 1 + s ≠ 0 := by linarith
    have h2 : 7 + 8 * (k : ℝ) ≠ 0 := by positivity
    have hrho_s : rho k = (1 + s)⁻¹ := rfl
    have hsum : rho k + rNeg = -2 / (7 + 8 * (k : ℝ)) := by
      rw [hrho_s, show rNeg = -(1 + s) / (7 + 8 * (k : ℝ)) from rfl, h78_eq]
      have h2' : s ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [h1, h2']
      ring
    have hprod : rho k * rNeg = -1 / (7 + 8 * (k : ℝ)) := by
      rw [hrho_s, show rNeg = -(1 + s) / (7 + 8 * (k : ℝ)) from rfl]
      field_simp [h1, h2]
    have hsumC : (rho k : ℂ) + (rNeg : ℂ) = -2 / (7 + 8 * (k : ℂ)) := by exact_mod_cast hsum
    have hprodC : (rho k : ℂ) * (rNeg : ℂ) = -1 / (7 + 8 * (k : ℂ)) := by exact_mod_cast hprod
    have h78C : (7 + 8 * (k : ℂ)) ≠ 0 := by
      exact_mod_cast h2
    calc 1 - 2 * w - (7 + 8 * (k : ℂ)) * w ^ 2
        = -(7 + 8 * (k : ℂ)) *
            (w ^ 2 - (-2 / (7 + 8 * (k : ℂ))) * w + (-1 / (7 + 8 * (k : ℂ)))) := by
          field_simp [h78C]; ring
      _ = -(7 + 8 * (k : ℂ)) *
            (w ^ 2 - ((rho k : ℂ) + (rNeg : ℂ)) * w + (rho k : ℂ) * (rNeg : ℂ)) := by
          rw [hsumC, hprodC]
      _ = -(7 + 8 * (k : ℂ)) * (w - (rho k : ℂ)) * (w - (rNeg : ℂ)) := by ring
  have hrNeg_out : R < |(rNeg : ℝ)| := by
    have hneg : rNeg < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [abs_of_neg hneg]
    dsimp only [R, rNeg, radR]
    rw [neg_div, neg_neg, inv_eq_one_div, div_lt_div_iff₀ hs_pos (by positivity)]
    nlinarith
  have honly : ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ (rho k : ℂ) → (pPoly k).eval w ≠ 0 := by
    intro w hw hne
    rw [hfactor w]
    have h78C : -(7 + 8 * (k : ℂ)) ≠ 0 := neg_ne_zero.mpr (by
      exact_mod_cast (show (7 + 8 * (k : ℝ)) ≠ 0 by positivity))
    have hw_ne2 : w - (rNeg : ℂ) ≠ 0 := by
      intro h0
      have hweq : w = (rNeg : ℂ) := sub_eq_zero.mp h0
      rw [mem_ball_zero_iff, hweq, Complex.norm_real, Real.norm_eq_abs] at hw
      linarith
    exact mul_ne_zero (mul_ne_zero h78C (sub_ne_zero.mpr hne)) hw_ne2
  have hderiv : deriv (fun w ↦ (pPoly k).eval w) (rho k : ℂ) ≠ 0 := by
    have hd : HasDerivAt (fun w ↦ (pPoly k).eval w)
        (-2 - 2 * (7 + 8 * (k : ℂ)) * (rho k : ℂ)) (rho k : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w - (7 + 8 * (k : ℂ)) * w ^ 2)
          (-2 - 2 * (7 + 8 * (k : ℂ)) * (rho k : ℂ)) (rho k : ℂ) := by
        have ha : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w) (-2) (rho k : ℂ) := by
          simpa using ((hasDerivAt_id (rho k : ℂ)).const_mul 2).const_sub 1
        have hb : HasDerivAt (fun w : ℂ ↦ (7 + 8 * (k : ℂ)) * w ^ 2)
            ((7 + 8 * (k : ℂ)) * (2 * (rho k : ℂ))) (rho k : ℂ) := by
          simpa using ((hasDerivAt_pow 2 (rho k : ℂ)).const_mul (7 + 8 * (k : ℂ)))
        convert ha.sub hb using 1; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ pPoly_eval k w)
    rw [hd.deriv]
    have hreal : -2 - 2 * (7 + 8 * (k : ℂ)) * (rho k : ℂ) =
        ((-2 - 2 * (7 + 8 * (k : ℝ)) * rho k : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.ofReal_ne_zero]
    have := rho_pos k
    nlinarith
  have hana : AnalyticOnNhd ℂ (fun w ↦ (pPoly k).eval w) (Metric.closedBall 0 R) :=
    fun w _ ↦ AnalyticOnNhd.eval_polynomial (pPoly k) w (Set.mem_univ w)
  have hord : analyticOrderAt (fun w ↦ (pPoly k).eval w) (rho k : ℂ) = 1 :=
    (hana _ (ball_subset_closedBall hrho_mem)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (pPoly_eval_rho k) hderiv
  have hzm := AnalyticOnNhd.zeroMultiset_eq_replicate hana hrho_mem (d := 1) (by simpa using hord)
    honly
  have hcard := AnalyticOnNhd.card_zeroMultiset hana
  rw [hzm, Multiset.card_replicate] at hcard
  exact hcard.symm

/-- By Rouché's theorem, `Δ_k` has zero count `1` (counted with multiplicity) in
`ball 0 (radR k)`. -/
public theorem deltaPoly_zero_count {k : ℕ} (hk : 1 ≤ k) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) (radR k),
      analyticOrderNatAt (fun w ↦ (deltaPoly k).eval w) z) = 1 := by
  have hp : AnalyticOnNhd ℂ (fun w ↦ (pPoly k).eval w) (Metric.closedBall 0 (radR k)) :=
    fun w _ ↦ AnalyticOnNhd.eval_polynomial (pPoly k) w (Set.mem_univ w)
  have hd : AnalyticOnNhd ℂ (fun w ↦ (deltaPoly k).eval w) (Metric.closedBall 0 (radR k)) :=
    fun w _ ↦ AnalyticOnNhd.eval_polynomial (deltaPoly k) w (Set.mem_univ w)
  have hrouche := TauCeti.rouche hp hd (fun z hz ↦ by
    rw [norm_sub_rev]
    exact norm_delta_sub_p_lt hk hz)
  rw [← hrouche]
  exact pPoly_zero_count hk

/-- `h_k(ρ_k) > 0` for all `k ≥ 1`. -/
public lemma hReal_rho_pos {k : ℕ} (hk : 1 ≤ k) : 0 < hReal k (rho k) := by
  have hrho_pos : 0 < rho k := rho_pos k
  have hrho_lt : rho k < radR k := rho_lt_radR k
  have hR_le : radR k ≤ 1 / 4 := radR_le_quarter hk
  have hrho_le : rho k ≤ 1 / 4 := le_trans (le_of_lt hrho_lt) hR_le
  have hCR : (C_k k : ℝ) * (radR k) ^ (2 * k) ≤ 1 / 16 := by
    rw [pow_mul, radR_sq, inv_pow, ← div_eq_mul_inv]
    refine le_trans (C_k_div_eight_add_pow_le hk) ?_
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCrho : (C_k k : ℝ) * (rho k) ^ (2 * k + 1) ≤ 1 / 64 := by
    rw [pow_succ]
    have hpow : (rho k) ^ (2 * k) ≤ (radR k) ^ (2 * k) :=
      pow_le_pow_left₀ (le_of_lt hrho_pos) (le_of_lt hrho_lt) _
    have hC0 : (0 : ℝ) ≤ (C_k k : ℝ) := Nat.cast_nonneg _
    have h1 : (C_k k : ℝ) * (rho k) ^ (2 * k) ≤ 1 / 16 :=
      le_trans (mul_le_mul_of_nonneg_left hpow hC0) hCR
    have h2 : 0 ≤ (C_k k : ℝ) * (rho k) ^ (2 * k) := by positivity
    calc (C_k k : ℝ) * (rho k ^ (2 * k) * rho k)
        = ((C_k k : ℝ) * rho k ^ (2 * k)) * rho k := by ring
      _ ≤ (1 / 16) * (1 / 4) := mul_le_mul h1 hrho_le (le_of_lt hrho_pos) (by norm_num)
      _ = 1 / 64 := by norm_num
  rw [hReal]
  linarith

/-- `Δ_k(ρ_k) > 0` for all `k ≥ 1`. -/
public lemma deltaReal_rho_pos {k : ℕ} (hk : 1 ≤ k) : 0 < deltaReal k (rho k) := by
  rw [deltaReal, pReal_rho, zero_add]
  have hCpos : 0 < (C_k k : ℝ) := Nat.cast_pos.mpr (C_k_pos hk)
  have hrho_pos := rho_pos k
  have hh := hReal_rho_pos hk
  positivity

/-- `Δ_k(R_k) < 0` for all `k ≥ 1` (immediate from Rouché at `z = R_k`). -/
public lemma deltaReal_radR_neg {k : ℕ} (hk : 1 ≤ k) : deltaReal k (radR k) < 0 := by
  set R := radR k
  have hR_pos : 0 < R := radR_pos k
  have hR_le : R ≤ 1 / 4 := radR_le_quarter hk
  have hpR : pReal k R = -(2 * R - R ^ 2) := by
    rw [pReal]
    have h78 : (7 + 8 * (k : ℝ)) * R ^ 2 = 1 - R ^ 2 := by
      have hR2 : R ^ 2 = (8 + 8 * (k : ℝ))⁻¹ := radR_sq k
      have h8pos : (8 + 8 * (k : ℝ)) ≠ 0 := by positivity
      rw [hR2]; field_simp [h8pos]; ring
    linarith
  have hmem : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hlt := norm_delta_sub_p_lt hk hmem
  have hpC : (pPoly k).eval (R : ℂ) = (pReal k R : ℂ) := by
    rw [pPoly_eval, pReal]; push_cast; ring
  rw [deltaPoly_eval_ofReal, hpC, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, hpR,
    abs_of_neg (by nlinarith : -(2 * R - R ^ 2) < 0)] at hlt
  have hle := le_abs_self (deltaReal k R - -(2 * R - R ^ 2))
  linarith

/-- Existence and uniqueness of the real dominant singularity `η_k ∈ (ρ_k, R_k)`. -/
private lemma exists_unique_eta {k : ℕ} (hk : 1 ≤ k) :
    ∃! x : ℝ, x ∈ Set.Ioo (rho k) (radR k) ∧ deltaReal k x = 0 := by
  have hcont : ContinuousOn (deltaReal k) (Set.Icc (rho k) (radR k)) := by
    unfold deltaReal pReal hReal
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (deltaReal k (radR k)) (deltaReal k (rho k)) :=
    ⟨le_of_lt (deltaReal_radR_neg hk), le_of_lt (deltaReal_rho_pos hk)⟩
  obtain ⟨x, hx_mem, hx_zero⟩ := intermediate_value_Icc' (le_of_lt (rho_lt_radR k)) hcont h0_mem
  have hx_ioo : x ∈ Set.Ioo (rho k) (radR k) := by
    refine ⟨lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_⟩
    · intro heq; rw [← heq] at hx_zero; exact ne_of_gt (deltaReal_rho_pos hk) hx_zero
    · intro heq; rw [heq] at hx_zero; exact ne_of_lt (deltaReal_radR_neg hk) hx_zero
  refine ⟨x, ⟨hx_ioo, hx_zero⟩, ?_⟩
  intro y ⟨hy_ioo, hy_zero⟩
  by_contra hne
  have hd_ana : AnalyticOnNhd ℂ (fun w ↦ (deltaPoly k).eval w) (Metric.closedBall 0 (radR k)) :=
    fun w _ ↦ AnalyticOnNhd.eval_polynomial (deltaPoly k) w (Set.mem_univ w)
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) (radR k), (deltaPoly k).eval ζ ≠ 0 := by
    intro ζ hζ h0
    have hlt := norm_delta_sub_p_lt hk hζ
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hxm : (x : ℂ) ∈ Metric.ball (0 : ℂ) (radR k) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (rho_pos k) hx_ioo.1)]
    exact hx_ioo.2
  have hym : (y : ℂ) ∈ Metric.ball (0 : ℂ) (radR k) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (rho_pos k) hy_ioo.1)]
    exact hy_ioo.2
  have hmx : (x : ℂ) ∈ AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
      (Metric.ball 0 (radR k)) :=
    (AnalyticOnNhd.mem_zeroMultiset_iff hd_ana hsphere).mpr
      ⟨hxm, by rw [deltaPoly_eval_ofReal, hx_zero, Complex.ofReal_zero]⟩
  have hmy : (y : ℂ) ∈ AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
      (Metric.ball 0 (radR k)) :=
    (AnalyticOnNhd.mem_zeroMultiset_iff hd_ana hsphere).mpr
      ⟨hym, by rw [deltaPoly_eval_ofReal, hy_zero, Complex.ofReal_zero]⟩
  have hcard : Multiset.card (AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
      (Metric.ball 0 (radR k))) = 1 := by
    rw [AnalyticOnNhd.card_zeroMultiset hd_ana, deltaPoly_zero_count hk]
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hcard
  rw [hz₀, Multiset.mem_singleton] at hmx hmy
  exact hne (Complex.ofReal_injective (hmy.trans hmx.symm))

/-- The unique dominant singularity `η_k ∈ (ρ_k, R_k)` of `R_k(z)`
(`main.tex:636`, `eq:EtaBounds`). -/
public noncomputable def eta (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (exists_unique_eta hk).choose else 0

/-- **Bounds (`eq:EtaBounds`, `main.tex:871`)**: `ρ_k < η_k < R_k` for all `k ≥ 1`. -/
public theorem eta_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    rho k < eta k ∧ eta k < radR k := by
  have hspec := (exists_unique_eta hk).choose_spec
  simp only [eta, hk, ↓reduceDIte]
  exact hspec.1.1

/-- Positivity `0 < η_k` for `k ≥ 1`. -/
public lemma eta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < eta k :=
  lt_trans (rho_pos k) (eta_mem_Ioo hk).1

/-- Upper bound `η_k < 1 / 4` for `k ≥ 1`. -/
public lemma eta_lt_quarter {k : ℕ} (hk : 1 ≤ k) : eta k < 1 / 4 :=
  lt_of_lt_of_le (eta_mem_Ioo hk).2 (radR_le_quarter hk)

/-- `Δ_k(η_k) = 0` (real form). -/
public theorem deltaReal_eta {k : ℕ} (hk : 1 ≤ k) : deltaReal k (eta k) = 0 := by
  have hspec := (exists_unique_eta hk).choose_spec
  simp only [eta, hk, ↓reduceDIte]
  exact hspec.1.2

/-- `Δ_k(η_k) = 0` (complex form). -/
public theorem deltaPoly_eval_eta {k : ℕ} (hk : 1 ≤ k) : (deltaPoly k).eval (eta k : ℂ) = 0 := by
  rw [deltaPoly_eval_ofReal, deltaReal_eta hk, Complex.ofReal_zero]

/-- `η_k` is the unique complex root of `Δ_k` in `closedBall 0 (radR k)`. -/
public theorem deltaPoly_ne_zero_of_ne_eta {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (radR k)) (hne : z ≠ (eta k : ℂ)) :
    (deltaPoly k).eval z ≠ 0 := by
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) (radR k), (deltaPoly k).eval ζ ≠ 0 := by
    intro ζ hζ h0
    have hlt := norm_delta_sub_p_lt hk hζ
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with heq | hlt
  · exact hsphere z (by simpa [Metric.mem_sphere] using heq)
  · intro h0
    have hd_ana : AnalyticOnNhd ℂ (fun w ↦ (deltaPoly k).eval w) (Metric.closedBall 0 (radR k)) :=
      fun w _ ↦ AnalyticOnNhd.eval_polynomial (deltaPoly k) w (Set.mem_univ w)
    have hmz : z ∈ AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
        (Metric.ball 0 (radR k)) :=
      (AnalyticOnNhd.mem_zeroMultiset_iff hd_ana hsphere).mpr ⟨mem_ball_zero_iff.mpr hlt, h0⟩
    have hmeta : (eta k : ℂ) ∈ AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
        (Metric.ball 0 (radR k)) :=
      (AnalyticOnNhd.mem_zeroMultiset_iff hd_ana hsphere).mpr ⟨by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eta_pos hk)]
        exact (eta_mem_Ioo hk).2, deltaPoly_eval_eta hk⟩
    have hcard : Multiset.card (AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
        (Metric.ball 0 (radR k))) = 1 := by
      rw [AnalyticOnNhd.card_zeroMultiset hd_ana, deltaPoly_zero_count hk]
    obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hcard
    rw [hz₀, Multiset.mem_singleton] at hmz hmeta
    exact hne (hmz.trans hmeta.symm)

/-- **Limit (`eq:lim_Eta_k`, `main.tex:807`)**: `lim_{k → ∞} k * η_k² = 1 / 8`. -/
public theorem tendsto_mul_eta_sq :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (eta k) ^ 2) atTop (𝓝 (1 / 8)) := by
  have hup : Tendsto (fun k : ℕ ↦ (k : ℝ) * (radR k) ^ 2) atTop (𝓝 (1 / 8)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (8 * (k : ℝ)⁻¹ + 8 : ℝ)⁻¹) atTop (𝓝 (0 + 8 : ℝ)⁻¹) := by
      refine Tendsto.inv₀ ?_ (by norm_num)
      have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (h0.const_mul 8).add_const 8
    rw [zero_add, ← one_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [radR_sq]
    field_simp [hk_ne]
  have hlo : Tendsto (fun k : ℕ ↦ (k : ℝ) * (rho k) ^ 2) atTop (𝓝 (1 / 8)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (Real.sqrt (k : ℝ)⁻¹ + Real.sqrt (8 * (k : ℝ)⁻¹ + 8)) ^ 2)
        atTop (𝓝 ((0 + Real.sqrt (0 + 8)) ^ 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsq1 : Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h0
      have hsq2 : Tendsto (fun k : ℕ ↦ Real.sqrt (8 * (k : ℝ)⁻¹ + 8)) atTop
          (𝓝 (Real.sqrt (0 + 8))) := by
        refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
        simpa using (h0.const_mul 8).add_const 8
      exact (hsq1.add hsq2).pow 2
    have h2 : Tendsto
        (fun k : ℕ ↦ ((Real.sqrt (k : ℝ)⁻¹ + Real.sqrt (8 * (k : ℝ)⁻¹ + 8)) ^ 2)⁻¹)
        atTop (𝓝 (1 / 8)) := by
      have hval : ((0 + Real.sqrt (0 + 8)) ^ 2)⁻¹ = (1 / 8 : ℝ) := by
        rw [zero_add, zero_add, Real.sq_sqrt (by norm_num), one_div]
      rw [← hval]
      exact h1.inv₀ (by rw [zero_add, zero_add, Real.sq_sqrt (by norm_num)]; norm_num)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqk : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
    have hden : 1 + Real.sqrt (8 + 8 * (k : ℝ)) ≠ 0 := by positivity
    rw [rho, inv_pow, Real.sqrt_inv]
    have hsqrt_eq : Real.sqrt (8 * (k : ℝ)⁻¹ + 8) =
        Real.sqrt (8 + 8 * (k : ℝ)) / Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [ne_of_gt hk_pos]
    rw [hsqrt_eq, inv_eq_one_div (Real.sqrt (k : ℝ)), ← add_div, div_pow,
      Real.sq_sqrt (le_of_lt hk_pos), inv_div, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hlt := (eta_mem_Ioo hk).1
    have := rho_pos k
    gcongr
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hlt := (eta_mem_Ioo hk).2
    have := eta_pos hk
    gcongr

/-! ### Factorization `Δ_k(z) = (1 - z / η_k) ψ_k(z)` -/

/-- The quotient polynomial `ψ_k(z) = Δ_k(z) / (1 - z / η_k)` (`main.tex:638`). -/
public noncomputable def psiPoly (k : ℕ) : Polynomial ℂ :=
  Polynomial.C (-(eta k : ℂ)) * ((deltaPoly k) /ₘ (Polynomial.X - Polynomial.C (eta k : ℂ)))

/-- Real part `ψ_k(x)` of `psiPoly k` on `ℝ`. -/
public noncomputable def psiReal (k : ℕ) (x : ℝ) : ℝ :=
  ((psiPoly k).eval (x : ℂ)).re

/-- Exact polynomial factorization `Δ_k(z) = (1 - z / η_k) * ψ_k(z)`. -/
public theorem deltaPoly_eq_one_sub_mul_psi {k : ℕ} (hk : 1 ≤ k) :
    deltaPoly k = (1 - Polynomial.C ((eta k : ℂ)⁻¹) * Polynomial.X) * psiPoly k := by
  have hroot : Polynomial.IsRoot (deltaPoly k) (eta k : ℂ) := deltaPoly_eval_eta hk
  have hdiv : (Polynomial.X - Polynomial.C (eta k : ℂ)) *
      ((deltaPoly k) /ₘ (Polynomial.X - Polynomial.C (eta k : ℂ))) = deltaPoly k :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hη : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (eta_pos hk))
  have hfac : (1 - Polynomial.C ((eta k : ℂ)⁻¹) * Polynomial.X) * Polynomial.C (-(eta k : ℂ)) =
      Polynomial.X - Polynomial.C (eta k : ℂ) := by
    simp only [sub_mul, one_mul, mul_comm (Polynomial.C ((eta k : ℂ)⁻¹)) Polynomial.X, mul_assoc,
      ← Polynomial.C_mul, mul_neg, inv_mul_cancel₀ hη, map_neg, map_one]
    ring
  rw [psiPoly, ← mul_assoc, hfac, hdiv]

/-- Evaluation form of `Δ_k(z) = (1 - z / η_k) * ψ_k(z)`. -/
public lemma deltaPoly_eval_eq_one_sub_mul_psi {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (deltaPoly k).eval z = (1 - z / (eta k : ℂ)) * (psiPoly k).eval z := by
  have h := congr_arg (Polynomial.eval z) (deltaPoly_eq_one_sub_mul_psi hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X] at h
  rw [h, div_eq_mul_inv, mul_comm z]

/-- `ψ_k(0) = 1`. -/
public lemma psiPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) : (psiPoly k).eval 0 = 1 := by
  have h := deltaPoly_eval_eq_one_sub_mul_psi hk 0
  have hd0 : (deltaPoly k).eval 0 = 1 := by
    rw [deltaPoly_eval, pPoly_eval, hPoly_eval]
    simp [zero_pow (show 2 * k + 1 ≠ 0 by omega)]
  simpa [hd0] using h.symm

/-- **Equation (`eq:psik`, `main.tex:643`)**: `ψ_k(η_k) = -η_k * Δ_k'(η_k)`. -/
public theorem psiPoly_eval_eta {k : ℕ} (hk : 1 ≤ k) :
    (psiPoly k).eval (eta k : ℂ) =
      -(eta k : ℂ) * (Polynomial.derivative (deltaPoly k)).eval (eta k : ℂ) := by
  have hη : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (eta_pos hk))
  have hd := congr_arg Polynomial.derivative (deltaPoly_eq_one_sub_mul_psi hk)
  have hev := congr_arg (Polynomial.eval (eta k : ℂ)) hd
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, zero_mul, mul_one, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, inv_mul_cancel₀ hη,
    sub_self, add_zero] at hev
  rw [hev]
  field_simp [hη]

/-- `ψ_k(z) ≠ 0` everywhere on `closedBall 0 (radR k)` (including at `z = η_k`). -/
public theorem psiPoly_ne_zero_on_closedBall {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (radR k)) :
    (psiPoly k).eval z ≠ 0 := by
  by_cases hze : z = (eta k : ℂ)
  · subst hze
    intro h0
    have hd_ana : AnalyticOnNhd ℂ (fun w ↦ (deltaPoly k).eval w) (Metric.closedBall 0 (radR k)) :=
      fun w _ ↦ AnalyticOnNhd.eval_polynomial (deltaPoly k) w (Set.mem_univ w)
    have hη_ball : (eta k : ℂ) ∈ Metric.ball (0 : ℂ) (radR k) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eta_pos hk)]
      exact (eta_mem_Ioo hk).2
    have hdvd2 : (Polynomial.X - Polynomial.C (eta k : ℂ)) ^ 2 ∣ deltaPoly k := by
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hη : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (eta_pos hk))
      refine ⟨-Polynomial.C ((eta k : ℂ)⁻¹) * q, ?_⟩
      rw [deltaPoly_eq_one_sub_mul_psi hk, hq]
      have h1 : 1 - Polynomial.C ((eta k : ℂ)⁻¹) * Polynomial.X =
          -Polynomial.C ((eta k : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (eta k : ℂ)) := by
        rw [mul_sub, neg_mul, neg_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hη, map_one]
        ring
      rw [h1]; ring
    obtain ⟨q, hq⟩ := hdvd2
    have hord_ge : (2 : ENat) ≤ analyticOrderAt (fun w ↦ (deltaPoly k).eval w) (eta k : ℂ) := by
      have hfun : (fun w ↦ (deltaPoly k).eval w) =
          (fun w : ℂ ↦ (w - (eta k : ℂ)) ^ 2) * (fun w ↦ q.eval w) := by
        ext w; rw [hq]; simp
      have hana1 : AnalyticAt ℂ (fun w : ℂ ↦ (w - (eta k : ℂ)) ^ 2) (eta k : ℂ) :=
        (analyticAt_id.sub analyticAt_const).pow 2
      rw [hfun, analyticOrderAt_mul hana1 (AnalyticOnNhd.eval_polynomial q _ (Set.mem_univ _))]
      have hpow : analyticOrderAt (fun w : ℂ ↦ (w - (eta k : ℂ)) ^ 2) (eta k : ℂ) = 2 := by
        have hana_lin : AnalyticAt ℂ (fun w : ℂ ↦ w - (eta k : ℂ)) (eta k : ℂ) :=
          analyticAt_id.sub analyticAt_const
        change analyticOrderAt ((fun w : ℂ ↦ w - (eta k : ℂ)) ^ 2) (eta k : ℂ) = 2
        rw [analyticOrderAt_pow hana_lin]
        have h1 : analyticOrderAt (fun w : ℂ ↦ w - (eta k : ℂ)) (eta k : ℂ) = 1 :=
          hana_lin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) (by simp)
        rw [h1]; norm_num
      rw [hpow]
      exact le_self_add
    have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) (radR k), (deltaPoly k).eval ζ ≠ 0 := by
      intro ζ hζ h0'
      have hlt := norm_delta_sub_p_lt hk hζ
      rw [h0', zero_sub, norm_neg] at hlt
      exact lt_irrefl _ hlt
    have hcount := AnalyticOnNhd.analyticOrderAt_eq_count_zeroMultiset hd_ana hsphere
      (ball_subset_closedBall hη_ball)
    have hle_card :
        (AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
          (Metric.ball 0 (radR k))).count (eta k : ℂ) ≤
        Multiset.card (AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
          (Metric.ball 0 (radR k))) :=
      Multiset.count_le_card _ _
    rw [AnalyticOnNhd.card_zeroMultiset hd_ana, deltaPoly_zero_count hk] at hle_card
    rw [hcount] at hord_ge
    have hord_nat : 2 ≤
        (AnalyticOnNhd.zeroMultiset (fun w ↦ (deltaPoly k).eval w)
          (Metric.ball 0 (radR k))).count (eta k : ℂ) := by
      exact_mod_cast hord_ge
    omega
  · intro h0
    have h1 := deltaPoly_eval_eq_one_sub_mul_psi hk z
    rw [h0, mul_zero] at h1
    exact deltaPoly_ne_zero_of_ne_eta hk hz hze h1

/-- `psiPoly k` evaluated at a real number is real: `(psiPoly k).eval x = (psiReal k x : ℂ)`. -/
public lemma psiPoly_eval_ofReal {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (psiPoly k).eval (x : ℂ) = (psiReal k x : ℂ) := by
  have hreal_away : ∀ y : ℝ, y ≠ eta k → ((psiPoly k).eval (y : ℂ)).im = 0 := by
    intro y hy
    have h1 := deltaPoly_eval_eq_one_sub_mul_psi hk (y : ℂ)
    rw [deltaPoly_eval_ofReal] at h1
    have hfac : (1 - (y : ℂ) / (eta k : ℂ)) = ((1 - y / eta k : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac] at h1
    have him := congr_arg Complex.im h1
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at him
    have hne : 1 - y / eta k ≠ 0 := by
      intro h0
      have hη := ne_of_gt (eta_pos hk)
      apply hy
      have : y / eta k = 1 := by linarith
      exact (div_eq_one_iff_eq hη).mp this
    exact (mul_eq_zero.mp him.symm).resolve_left hne
  have him0 : ((psiPoly k).eval (x : ℂ)).im = 0 := by
    by_cases hx : x = eta k
    · subst hx
      have hcont : Continuous (fun y : ℝ ↦ ((psiPoly k).eval (y : ℂ)).im) :=
        Complex.continuous_im.comp ((psiPoly k).continuous.comp Complex.continuous_ofReal)
      have hlim : Tendsto (fun y : ℝ ↦ ((psiPoly k).eval (y : ℂ)).im) (𝓝[≠] (eta k))
          (𝓝 ((psiPoly k).eval (eta k : ℂ)).im) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto (fun y : ℝ ↦ ((psiPoly k).eval (y : ℂ)).im) (𝓝[≠] (eta k)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hreal_away y hy).symm)
      exact tendsto_nhds_unique hlim hlim0
    · exact hreal_away x hx
  apply Complex.ext
  · simp [psiReal]
  · simp [him0]

/-- `ψ_k(x) > 0` for all `x ∈ [0, η_k]` (in particular `ψ_k(η_k) > 0`). -/
public theorem psiReal_pos_on_Icc {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (eta k)) : 0 < psiReal k x := by
  have hη_lt := (eta_mem_Ioo hk).2
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) (eta k), psiReal k y ≠ 0 := by
    intro y hy h0
    have hmem : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) (radR k) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact le_trans hy.2 (le_of_lt hη_lt)
    have h1 := psiPoly_eval_ofReal hk y
    rw [h0, Complex.ofReal_zero] at h1
    exact psiPoly_ne_zero_on_closedBall hk hmem h1
  have h0_val : psiReal k 0 = 1 := by
    have h := psiPoly_eval_zero hk
    rw [← Complex.ofReal_zero, psiPoly_eval_ofReal hk 0] at h
    exact Complex.ofReal_injective h
  by_contra hle
  push Not at hle
  have hlt : psiReal k x < 0 := lt_of_le_of_ne hle (hne x hx)
  have hcont : ContinuousOn (psiReal k) (Set.Icc 0 x) := by
    have hc : Continuous (psiReal k) :=
      Complex.continuous_re.comp ((psiPoly k).continuous.comp Complex.continuous_ofReal)
    exact hc.continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (psiReal k x) (psiReal k 0) :=
    ⟨le_of_lt hlt, by linarith⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1 hcont hmem0
  exact hne y ⟨hy.1, le_trans hy.2 hx.2⟩ hy0

end Papers.arxiv_2103_13175
