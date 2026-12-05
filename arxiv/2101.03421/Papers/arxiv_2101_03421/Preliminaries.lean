module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.Duality
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Preliminaries for Integral Representations of $\zeta(n)$ and Partition Problems

This module formalizes the analytic, combinatorial, and integral-representation preliminaries
from Section 2 of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`).

## Main declarations

- `Papers.«arxiv-2101.03421».summable_zeta_taylor_term`,
  `Papers.«arxiv-2101.03421».gammaLogExponent`,
  `Papers.«arxiv-2101.03421».hasFPowerSeriesOnBall_gammaLogExponent`,
  `Papers.«arxiv-2101.03421».gamma_one_add_eq_exp_zeta_tsum`: the logarithmic Taylor series of
  $\Gamma(1 + z)$ on $\{|z| < 1\}$ involving $\gamma$ and $\zeta(k)$ ($k \ge 2$).
- `Papers.«arxiv-2101.03421».partMult`, `Papers.«arxiv-2101.03421».partNorm`,
  `Papers.«arxiv-2101.03421».partSupp`,
  `Papers.«arxiv-2101.03421».partitionEquivMultiplicity`, `Papers.«arxiv-2101.03421».partGe`,
  `Papers.«arxiv-2101.03421».partGeCard`,
  `Papers.«arxiv-2101.03421».partOddGe`, `Papers.«arxiv-2101.03421».partEvenGe`,
  `Papers.«arxiv-2101.03421».partOddGeCard`,
  `Papers.«arxiv-2101.03421».partEvenGeCard`: partition multiplicity coordinates, support, norm,
  restricted sets
  $\mathcal{P}_s(N)$, $\mathcal{P}_s^t(N)$, $\mathcal{P}\mathcal{O}_s^t(N)$,
  $\mathcal{P}\mathcal{E}_s^t(N)$, and parity vanishing lemmas on `Nat.Partition N`.
- `Papers.«arxiv-2101.03421».lzIntegral`, `Papers.«arxiv-2101.03421».nielsenLz`,
  `Papers.«arxiv-2101.03421».integrableOn_lzIntegral`,
  `Papers.«arxiv-2101.03421».lzIntegral_symm`, `Papers.«arxiv-2101.03421».nielsenLz_symm`,
  `Papers.«arxiv-2101.03421».lzIntegral_nat_zero`,
  `Papers.«arxiv-2101.03421».nielsenLz_zero_right_sum`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_integral_left`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_integral_right`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_multipleZeta`,
  `Papers.«arxiv-2101.03421».ofReal_nielsenLz_eq_nielsenPolylog`: logarithmic integrals $lz(a, b)$
  and
  $Lz(a, b)$, symmetries, integration-by-parts identities, and `MultipleZeta` bridges.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`) of `Integral_Representation_zeta.tex`
(`arXiv:2101.03421`, lines 92--209):
- Theorem 1: `Papers.«arxiv-2101.03421».summable_zeta_taylor_term`,
  `Papers.«arxiv-2101.03421».gammaLogExponent`,
  `Papers.«arxiv-2101.03421».hasFPowerSeriesOnBall_gammaLogExponent`,
  `Papers.«arxiv-2101.03421».gamma_one_add_eq_exp_zeta_tsum`
- Definitions 2--5 & parity remarks: `Papers.«arxiv-2101.03421».partMult`,
  `Papers.«arxiv-2101.03421».partNorm`,
  `Papers.«arxiv-2101.03421».partSupp`, `Papers.«arxiv-2101.03421».partitionEquivMultiplicity`,
  `Papers.«arxiv-2101.03421».partGe`,
  `Papers.«arxiv-2101.03421».partGeCard`, `Papers.«arxiv-2101.03421».partOddGe`,
  `Papers.«arxiv-2101.03421».partEvenGe`,
  `Papers.«arxiv-2101.03421».partOddGeCard`, `Papers.«arxiv-2101.03421».partEvenGeCard`,
  `Papers.«arxiv-2101.03421».partEvenGeCard_eq_empty_of_odd`,
  `Papers.«arxiv-2101.03421».partOddGeCard_eq_empty_of_odd_even`,
  `Papers.«arxiv-2101.03421».partOddGeCard_eq_empty_of_even_odd`
- Definition 6 & Proposition 1: `Papers.«arxiv-2101.03421».lzIntegral`,
  `Papers.«arxiv-2101.03421».nielsenLz`,
  `Papers.«arxiv-2101.03421».integrableOn_lzIntegral`, `Papers.«arxiv-2101.03421».lzIntegral_symm`,
  `Papers.«arxiv-2101.03421».nielsenLz_symm`, `Papers.«arxiv-2101.03421».lzIntegral_zero_zero`,
  `Papers.«arxiv-2101.03421».lzIntegral_nat_zero`,
  `Papers.«arxiv-2101.03421».nielsenLz_zero_right_sum`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_integral_left`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_integral_right`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_multipleZeta`,
  `Papers.«arxiv-2101.03421».ofReal_nielsenLz_eq_nielsenPolylog`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_03421

open Filter MeasureTheory Set
open scoped Topology

section GammaExpansion

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2)) :=
  ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    (add_left_injective 1)).congr fun _ ↦ by simp

private lemma norm_riemannZeta_nat_add_two_le (k : ℕ) :
    ‖riemannZeta ((k + 2 : ℕ) : ℂ)‖ ≤ ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) := by
  have hre : 1 < (((k + 2 : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k + 2)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ (((k + 2 : ℕ) : ℂ))‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.natCast_re, Real.rpow_natCast]
    exact one_div_pow_le_one_div_pow_of_le (by linarith) (by omega)
  have hs_k : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ (((k + 2 : ℕ) : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm summable_one_div_nat_add_one_sq
  exact (norm_tsum_le_tsum_norm hs_k).trans
    (Summable.tsum_le_tsum hterm hs_k summable_one_div_nat_add_one_sq)

private lemma summable_norm_zeta_taylor_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦
      ‖(-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
        ((k + 2 : ℕ) : ℂ) * z ^ (k + 2)‖) := by
  let C : ℝ := ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2)
  have hgeom : Summable (fun k : ℕ ↦ C * ‖z‖ ^ (k + 2)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
      (add_left_injective 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_pow]
  have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (norm_nonneg _) hk2).trans (norm_riemannZeta_nat_add_two_le k))
    (pow_nonneg (norm_nonneg z) _)

/-- Termwise summability of the logarithmic Taylor series of $\Gamma(1 + z)$ for $\|z\| < 1$. -/
theorem summable_zeta_taylor_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ) * z ^ (k + 2)) :=
  (summable_norm_zeta_taylor_term hz).of_norm

/-- The logarithmic exponent $-\gamma z + \sum_{k=2}^\infty (-1)^k \frac{\zeta(k)}{k} z^k$ of
$\Gamma(1 + z)$ on the open unit disc. -/
noncomputable def gammaLogExponent (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) * z +
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
      ((k + 2 : ℕ) : ℂ) * z ^ (k + 2)

/-- Explicit series definition of `gammaLogExponent`. -/
theorem gammaLogExponent_def (z : ℂ) :
    gammaLogExponent z = -(Real.eulerMascheroniConstant : ℂ) * z +
      ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
        ((k + 2 : ℕ) : ℂ) * z ^ (k + 2) := rfl

@[simp, grind =]
theorem gammaLogExponent_zero : gammaLogExponent 0 = 0 := by simp [gammaLogExponent_def]

/-- Power-series expansion of `Papers.«arxiv-2101.03421».gammaLogExponent` on the open unit disc
$\{\|z\| < 1\}$. -/
theorem hasFPowerSeriesOnBall_gammaLogExponent :
    HasFPowerSeriesOnBall gammaLogExponent
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        match n with
        | 0 => 0
        | 1 => -(Real.eulerMascheroniConstant : ℂ)
        | k + 2 => (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ))
      0 1 := by
  let c : ℕ → ℂ := fun n ↦
    match n with
    | 0 => 0
    | 1 => -(Real.eulerMascheroniConstant : ℂ)
    | k + 2 => (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hterm : ∀ r : NNReal, (r : ENNReal) < 1 →
      Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) := by
    intro r hr
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.mp hr
    rw [← summable_nat_add_iff 2]
    refine (summable_norm_zeta_taylor_term (z := ((r : ℝ) : ℂ)) (by
      simpa [Real.norm_of_nonneg r.2] using hr1)).congr fun k ↦ ?_
    simp [p, c]
  have hrad : (1 : ENNReal) ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦
    FormalMultilinearSeries.le_radius_of_summable_norm p (hterm r hr)
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    simpa only [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one] using hy
  have hsum_norm : Summable (fun n : ℕ ↦ ‖p n fun _ ↦ y‖) := by
    rw [← summable_nat_add_iff 2]
    exact (summable_norm_zeta_taylor_term hy1).congr fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq]; rfl
  have hsum : Summable (fun n : ℕ ↦ p n fun _ ↦ y) := hsum_norm.of_norm
  rw [zero_add, hsum.hasSum_iff, hsum.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, c, pow_zero, smul_eq_mul, mul_one,
    zero_add, pow_one, gammaLogExponent_def, add_assoc]

private lemma one_add_ne_neg_nat {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) : 1 + z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
  have hzr : -1 < z.re := by linarith [abs_le.mp (Complex.abs_re_le_norm z)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Analyticity of `gammaLogExponent` on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_gammaLogExponent : AnalyticOnNhd ℂ gammaLogExponent (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  exact hasFPowerSeriesOnBall_gammaLogExponent.analyticAt_of_mem
    (by simpa only [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one] using hz')

private lemma hasDerivAt_gammaLogExponent_tail {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
        ((k + 2 : ℕ) : ℂ) * w ^ (k + 2))
      (∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) * z ^ (k + 1)) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  let C : ℝ := ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2)
  have hu : Summable (fun k : ℕ ↦ C * R ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hR0.le hR1).comp_injective (add_left_injective 1)).mul_left C
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R)
    (g := fun k w ↦ (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
      ((k + 2 : ℕ) : ℂ) * w ^ (k + 2))
    (g' := fun k w ↦ (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) * w ^ (k + 1))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun k w _ ↦ ?_) (fun k w hw ↦ ?_) (Metric.mem_ball_self hR0) ?_
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith)
  · have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    refine ((hasDerivAt_pow (k + 2) w).const_mul _).congr_deriv ?_
    rw [show k + 2 - 1 = k + 1 by omega]; field_simp [hk2]
  · have hwR : ‖w‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact mul_le_mul (norm_riemannZeta_nat_add_two_le k)
      (pow_le_pow_left₀ (norm_nonneg w) hwR.le (k + 1))
      (pow_nonneg (norm_nonneg w) (k + 1)) (tsum_nonneg fun _ ↦ by positivity)
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero

private lemma summable_gaussSeries_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (Function.uncurry fun n k : ℕ ↦
      (-1 : ℂ) ^ (k + 2) * z ^ (k + 1) / (((n : ℂ) + 1) ^ (k + 2))) := by
  have hbound : Summable (fun p : ℕ × ℕ ↦ (1 / ((p.1 + 1 : ℝ) ^ 2)) * ‖z‖ ^ (p.2 + 1)) :=
    summable_one_div_nat_add_one_sq.mul_of_nonneg
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective (add_left_injective 1))
      (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg (norm_nonneg z) _)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbound).of_norm
  dsimp only [Function.uncurry]
  have hnorm1 : ‖(p.1 : ℂ) + 1‖ = (p.1 : ℝ) + 1 := by
    rw [show (p.1 : ℂ) + 1 = ((p.1 + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_pow, hnorm1]
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
  have hpow : ((p.1 : ℝ) + 1) ^ 2 ≤ ((p.1 : ℝ) + 1) ^ (p.2 + 2) :=
    pow_le_pow_right₀ hp1 (by omega)
  rw [one_div, div_eq_mul_inv, mul_comm (((p.1 : ℝ) + 1) ^ 2)⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow)
    (pow_nonneg (norm_nonneg z) (p.2 + 1))

private lemma gaussSeries_one_add_eq_zeta_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 + z + n))) =
      ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) * z ^ (k + 1) := by
  let G : ℕ → ℕ → ℂ := fun n k ↦
    (-1 : ℂ) ^ (k + 2) * z ^ (k + 1) / (((n : ℂ) + 1) ^ (k + 2))
  have hG_summable : Summable (Function.uncurry G) := summable_gaussSeries_term hz
  have hterm_n : ∀ n : ℕ, 1 / ((n : ℂ) + 1) - 1 / (1 + z + n) = ∑' k : ℕ, G n k := by
    intro n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h1zn : 1 + z + n ≠ 0 := fun h ↦ one_add_ne_neg_nat hz n (by linear_combination h)
    have hwn : ‖-z / ((n : ℂ) + 1)‖ < 1 := by
      rw [norm_div, norm_neg, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (norm_nonneg z) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hz
    have h1w : 1 - (-z / ((n : ℂ) + 1)) = (1 + z + n) / ((n : ℂ) + 1) := by
      field_simp [hn1]; ring
    have hsplit : 1 / ((n : ℂ) + 1) - 1 / (1 + z + n) =
        (z / ((n : ℂ) + 1) ^ 2) * (1 - (-z / ((n : ℂ) + 1)))⁻¹ := by
      rw [h1w, inv_div]; field_simp [hn1, h1zn]; ring
    rw [hsplit, ← (hasSum_geometric_of_norm_lt_one hwn).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [G]
    rw [div_pow, neg_eq_neg_one_mul, mul_pow]
    have hpow1 : (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k := by
      rw [pow_add]; norm_num
    rw [hpow1]
    field_simp [hn1]
    ring
  have hsum_left : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 + z + n))) =
      ∑' n : ℕ, ∑' k : ℕ, G n k :=
    tsum_congr hterm_n
  rw [hsum_left, hG_summable.tsum_comm.symm]
  refine tsum_congr fun k ↦ ?_
  have hre : 1 < (((k + 2 : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k + 2)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hinner : (∑' n : ℕ, G n k) = ((-1 : ℂ) ^ (k + 2) * z ^ (k + 1)) *
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ ((k + 2 : ℕ) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [G]
    rw [Complex.cpow_natCast, div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
  rw [hinner]
  ring

/-- The derivative of `Papers.«arxiv-2101.03421».gammaLogExponent` on the open unit disc equals
$\psi(1 + z) = \Gamma'(1 + z) / \Gamma(1 + z)$. -/
theorem hasDerivAt_gammaLogExponent {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt gammaLogExponent (Complex.digamma (1 + z)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -(Real.eulerMascheroniConstant : ℂ) * w)
      (-(Real.eulerMascheroniConstant : ℂ)) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (-(Real.eulerMascheroniConstant : ℂ))
  have hsum := hlin.fun_add (hasDerivAt_gammaLogExponent_tail hz)
  rw [← gaussSeries_one_add_eq_zeta_tsum hz,
    ← Complex.digamma_eq_gaussSeries (one_add_ne_neg_nat hz)] at hsum
  exact hsum

/-- Logarithmic Taylor expansion of $\Gamma(1 + z)$ on the open unit disc: for $z \in \mathbb{C}$
with $\|z\| < 1$,
$\Gamma(1 + z) = \exp\!\left(-\gamma z + \sum_{k=2}^{\infty} (-1)^k \frac{\zeta(k)}{k} z^k\right)$.
-/
theorem gamma_one_add_eq_exp_zeta_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.Gamma (1 + z) = Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z +
      ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * riemannZeta ((k + 2 : ℕ) : ℂ) /
        ((k + 2 : ℕ) : ℂ) * z ^ (k + 2)) := by
  let H : ℂ → ℂ := fun w ↦ Complex.exp (gammaLogExponent w) / Complex.Gamma (1 + w)
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H 0 w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hne : Complex.Gamma (1 + w) ≠ 0 := Complex.Gamma_ne_zero (one_add_ne_neg_nat hw1)
    have hG : HasDerivAt (fun u : ℂ ↦ Complex.Gamma (1 + u))
        (Complex.digamma (1 + w) * Complex.Gamma (1 + w)) w := by
      have hd := (Complex.differentiableAt_Gamma (1 + w) (one_add_ne_neg_nat hw1)).hasDerivAt.comp
        w ((hasDerivAt_id w).const_add 1)
      have hdg : deriv Complex.Gamma (1 + w) = Complex.digamma (1 + w) * Complex.Gamma (1 + w) := by
        rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hne]
      simpa only [Function.comp_def, hdg, mul_one] using hd
    refine (((hasDerivAt_gammaLogExponent hw1).cexp).div hG hne).congr_deriv (by ring)
  have hconst : H z = H 0 :=
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        rw [(hderiv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
        ext; simp)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz) (Metric.mem_ball_self zero_lt_one)
  have hH0 : H 0 = 1 := by simp [H, gammaLogExponent_zero, Complex.Gamma_one]
  exact ((div_eq_one_iff_eq (Complex.Gamma_ne_zero (one_add_ne_neg_nat hz))).mp
    (hconst.trans hH0)).symm

/-- `gamma_one_add_eq_exp_zeta_tsum` written in terms of `gammaLogExponent`. -/
theorem gamma_one_add_eq_exp_gammaLogExponent {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.Gamma (1 + z) = Complex.exp (gammaLogExponent z) :=
  gamma_one_add_eq_exp_zeta_tsum hz

end GammaExpansion

section PartitionDefinitions

/-- Multiplicity $x_n = \mu_M(n)$ of part `n` in a partition `X` of `N`. -/
def partMult {N : ℕ} (X : Nat.Partition N) (n : ℕ) : ℕ := X.parts.count n

/-- Explicit definition of `partMult`. -/
theorem partMult_def {N : ℕ} (X : Nat.Partition N) (n : ℕ) :
    partMult X n = X.parts.count n := rfl

@[simp, grind =]
theorem partMult_zero {N : ℕ} (X : Nat.Partition N) : partMult X 0 = 0 := by
  rw [partMult_def, Multiset.count_eq_zero]; exact fun h ↦ (X.parts_pos h).ne' rfl

theorem partMult_eq_zero_of_lt {N : ℕ} {X : Nat.Partition N} {n : ℕ} (hn : N < n) :
    partMult X n = 0 := by
  rw [partMult_def, Multiset.count_eq_zero]
  exact fun h ↦ absurd (Nat.Partition.le_of_mem_parts h) (not_le_of_gt hn)

theorem partMult_pos_iff {N : ℕ} {X : Nat.Partition N} {n : ℕ} :
    0 < partMult X n ↔ n ∈ X.parts := by rw [partMult_def, Multiset.count_pos]

/-- The norm $\|X\| = \sum_{n=1}^N x_n$ of a partition `X` of `N`, equal to `X.parts.card`. -/
def partNorm {N : ℕ} (X : Nat.Partition N) : ℕ := X.parts.card

/-- Explicit definition of `partNorm`. -/
theorem partNorm_def {N : ℕ} (X : Nat.Partition N) : partNorm X = X.parts.card := rfl

/-- The support $\mathrm{Supp}(X) = \{(n, x_n) : x_n > 0\}$ of a partition `X` of `N`. -/
def partSupp {N : ℕ} (X : Nat.Partition N) : Finset (ℕ × ℕ) :=
  X.parts.toFinset.map ⟨fun n ↦ (n, partMult X n), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- Explicit definition of `partSupp`. -/
theorem partSupp_def {N : ℕ} (X : Nat.Partition N) :
    partSupp X =
      X.parts.toFinset.map ⟨fun n ↦ (n, partMult X n), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

@[simp, grind =]
theorem mem_partSupp_iff {N : ℕ} {X : Nat.Partition N} {ab : ℕ × ℕ} :
    ab ∈ partSupp X ↔ 0 < partMult X ab.1 ∧ ab.2 = partMult X ab.1 := by
  rw [partSupp_def, Finset.mem_map]
  exact ⟨fun ⟨_, hn, h⟩ ↦ h ▸ ⟨partMult_pos_iff.mpr (Multiset.mem_toFinset.mp hn), rfl⟩,
    fun ⟨hpos, heq⟩ ↦ ⟨ab.1, Multiset.mem_toFinset.mpr (partMult_pos_iff.mp hpos),
      Prod.ext rfl heq.symm⟩⟩

theorem pos_of_mem_partSupp {N : ℕ} {X : Nat.Partition N} {ab : ℕ × ℕ} (hab : ab ∈ partSupp X) :
    0 < ab.1 ∧ 0 < ab.2 := by
  rw [mem_partSupp_iff] at hab; exact ⟨X.parts_pos (partMult_pos_iff.mp hab.1), hab.2 ▸ hab.1⟩

theorem fst_le_of_mem_partSupp {N : ℕ} {X : Nat.Partition N} {ab : ℕ × ℕ} (hab : ab ∈ partSupp X) :
    ab.1 ≤ N :=
  Nat.Partition.le_of_mem_parts (partMult_pos_iff.mp (mem_partSupp_iff.mp hab).1)

/-- Weight identity $\sum_{(\alpha, \beta) \in \mathrm{Supp}(X)} \alpha \beta = N$. -/
theorem sum_partSupp_mul_eq {N : ℕ} (X : Nat.Partition N) :
    ∑ ab ∈ partSupp X, ab.1 * ab.2 = N := by
  rw [partSupp_def, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, partMult_def]
  calc ∑ n ∈ X.parts.toFinset, n * X.parts.count n
      = ∑ n ∈ X.parts.toFinset, X.parts.count n • n :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
    _ = X.parts.sum := (Finset.sum_multiset_count X.parts).symm
    _ = N := X.parts_sum

theorem partMult_le {N : ℕ} (X : Nat.Partition N) (n : ℕ) : partMult X n ≤ N := by
  by_cases hmem : n ∈ X.parts
  · have hmem_supp : (n, partMult X n) ∈ partSupp X :=
      mem_partSupp_iff.mpr ⟨partMult_pos_iff.mpr hmem, rfl⟩
    have hle := Finset.single_le_sum (f := fun ab : ℕ × ℕ ↦ ab.1 * ab.2)
      (fun _ _ ↦ Nat.zero_le _) hmem_supp
    exact (Nat.le_mul_of_pos_left _ (X.parts_pos hmem)).trans (hle.trans_eq (sum_partSupp_mul_eq X))
  · rw [partMult_def, Multiset.count_eq_zero_of_notMem hmem]; exact Nat.zero_le N

/-- Norm identity $\sum_{(\alpha, \beta) \in \mathrm{Supp}(X)} \beta = \|X\|$. -/
theorem sum_partSupp_snd_eq {N : ℕ} (X : Nat.Partition N) :
    ∑ ab ∈ partSupp X, ab.2 = partNorm X := by
  rw [partSupp_def, Finset.sum_map, partNorm_def]
  simp only [Function.Embedding.coeFn_mk, partMult_def]
  exact Multiset.toFinset_sum_count_eq X.parts

/-- Rewriting a product over `partSupp X` as a product over distinct parts `X.parts.toFinset`. -/
theorem prod_partSupp_eq {N : ℕ} {M : Type*} [CommMonoid M] (X : Nat.Partition N)
    (f : ℕ → ℕ → M) :
    ∏ ab ∈ partSupp X, f ab.1 ab.2 = ∏ n ∈ X.parts.toFinset, f n (partMult X n) := by
  rw [partSupp_def, Finset.prod_map]; rfl

/-- Rewriting a sum over `partSupp X` as a sum over distinct parts `X.parts.toFinset`. -/
theorem sum_partSupp_eq {N : ℕ} {M : Type*} [AddCommMonoid M] (X : Nat.Partition N)
    (f : ℕ → ℕ → M) :
    ∑ ab ∈ partSupp X, f ab.1 ab.2 = ∑ n ∈ X.parts.toFinset, f n (partMult X n) := by
  rw [partSupp_def, Finset.sum_map]; rfl

private def iccOneEquivFin (N : ℕ) : {n : ℕ // n ∈ Finset.Icc 1 N} ≃ Fin N where
  toFun n := ⟨n.1 - 1, by have h := Finset.mem_Icc.mp n.2; omega⟩
  invFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv n := by ext; have h := Finset.mem_Icc.mp n.2; dsimp; omega
  right_inv i := by ext; simp

private lemma parts_toFinset_subset_Icc {N : ℕ} (X : Nat.Partition N) :
    X.parts.toFinset ⊆ Finset.Icc 1 N := fun _ hn ↦
  let hm := Multiset.mem_toFinset.mp hn
  Finset.mem_Icc.mpr ⟨X.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩

/-- Rewriting a product over `partSupp X` as a product over `Fin N` when `f n 0 = 1`. -/
theorem prod_partSupp_eq_prod_fin {N : ℕ} {M : Type*} [CommMonoid M] (X : Nat.Partition N)
    (f : ℕ → ℕ → M) (hf : ∀ n, f n 0 = 1) :
    ∏ ab ∈ partSupp X, f ab.1 ab.2 = ∏ i : Fin N, f (i.val + 1) (partMult X (i.val + 1)) := by
  rw [prod_partSupp_eq, Finset.prod_subset (parts_toFinset_subset_Icc X) (fun n _ hn' ↦ by
    rw [Multiset.mem_toFinset] at hn'
    rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', hf]),
    ← Finset.prod_attach (Finset.Icc 1 N) (fun n ↦ f n (partMult X n))]
  refine Fintype.prod_equiv (iccOneEquivFin N) _ _ fun n ↦ ?_
  simp [iccOneEquivFin, Nat.sub_add_cancel (Finset.mem_Icc.mp n.2).1]

private lemma sum_Icc_one_eq_sum_fin (N : ℕ) (g : ℕ → ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ i : Fin N, g (i.val + 1) := by
  rw [← Finset.sum_attach (Finset.Icc 1 N) g]
  refine Fintype.sum_equiv (iccOneEquivFin N) _ _ fun n ↦ ?_
  simp [iccOneEquivFin, Nat.sub_add_cancel (Finset.mem_Icc.mp n.2).1]

/-- Equivalence between `Nat.Partition N` and multiplicity tuples
$(x_1, \dots, x_N) \in \mathbb{N}^N$ satisfying $\sum_{n=1}^N n x_n = N$. -/
def partitionEquivMultiplicity (N : ℕ) :
    Nat.Partition N ≃ {x : Fin N → ℕ // ∑ i : Fin N, (i.val + 1) * x i = N} where
  toFun X := ⟨fun i ↦ partMult X (i.val + 1), by
    calc ∑ i : Fin N, (i.val + 1) * partMult X (i.val + 1)
        = ∑ n ∈ Finset.Icc 1 N, n * partMult X n :=
          (sum_Icc_one_eq_sum_fin N fun n ↦ n * partMult X n).symm
      _ = ∑ n ∈ X.parts.toFinset, n * partMult X n :=
          (Finset.sum_subset (parts_toFinset_subset_Icc X) fun n _ hn' ↦ by
            rw [Multiset.mem_toFinset] at hn'
            rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', mul_zero]).symm
      _ = ∑ ab ∈ partSupp X, ab.1 * ab.2 := (sum_partSupp_eq X (· * ·)).symm
      _ = N := sum_partSupp_mul_eq X⟩
  invFun x :=
    { parts := ∑ i : Fin N, Multiset.replicate (x.1 i) (i.val + 1)
      parts_pos := by
        intro m hm
        obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hm
        rw [(Multiset.mem_replicate.mp hi).2]; exact Nat.succ_pos i.val
      parts_sum := by
        rw [Multiset.sum_sum]
        simp_rw [Multiset.sum_replicate, smul_eq_mul, mul_comm (x.1 _)]
        exact x.2 }
  left_inv X := by
    ext m; dsimp only; rw [Multiset.count_sum']
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · symm; rw [Finset.sum_eq_zero]
      · exact Multiset.count_eq_zero_of_notMem fun h ↦ (X.parts_pos h).ne' rfl
      · intro i _; rw [Multiset.count_eq_zero]
        intro hm; have hmem := (Multiset.mem_replicate.mp hm).2; omega
    · by_cases hmN : m ≤ N
      · let j : Fin N := ⟨m - 1, by omega⟩
        have hj : j.val + 1 = m := Nat.sub_add_cancel hm0
        rw [Finset.sum_eq_single j]
        · rw [hj, Multiset.count_replicate]; split_ifs with h
          · rfl
          · exact absurd rfl h
        · intro i _ hij; rw [Multiset.count_replicate]; split_ifs with h
          · exact absurd (Fin.ext (by omega)) hij
          · rfl
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      · symm; rw [Finset.sum_eq_zero]
        · exact Multiset.count_eq_zero_of_notMem fun h ↦
            absurd (Nat.Partition.le_of_mem_parts h) (not_le_of_gt (lt_of_not_ge hmN))
        · intro i _; rw [Multiset.count_replicate]; split_ifs with h
          · omega
          · rfl
  right_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only; rw [partMult_def, Multiset.count_sum']
    rw [Finset.sum_eq_single i]
    · rw [Multiset.count_replicate]; split_ifs with h
      · rfl
      · exact absurd rfl h
    · intro j _ hji; rw [Multiset.count_replicate]; split_ifs with h
      · exact absurd (Fin.ext (by omega)) hji
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ i) h

@[simp, grind =]
theorem partitionEquivMultiplicity_apply_coe (N : ℕ) (X : Nat.Partition N) (i : Fin N) :
    (partitionEquivMultiplicity N X).1 i = partMult X (i.val + 1) := rfl

@[simp, grind =]
theorem partMult_partitionEquivMultiplicity_symm (N : ℕ)
    (x : {x : Fin N → ℕ // ∑ i : Fin N, (i.val + 1) * x i = N}) (i : Fin N) :
    partMult ((partitionEquivMultiplicity N).symm x) (i.val + 1) = x.1 i :=
  congrArg (fun y ↦ y.1 i) ((partitionEquivMultiplicity N).right_inv x)

theorem partNorm_eq_sum_partMult {N : ℕ} (X : Nat.Partition N) :
    partNorm X = ∑ i : Fin N, partMult X (i.val + 1) := by
  rw [← sum_partSupp_snd_eq X, sum_partSupp_eq X (fun _ b ↦ b),
    Finset.sum_subset (parts_toFinset_subset_Icc X) (fun n _ hn' ↦ by
      rw [Multiset.mem_toFinset] at hn'
      rw [partMult_def, Multiset.count_eq_zero_of_notMem hn'])]
  exact sum_Icc_one_eq_sum_fin N (partMult X)

/-- The set $\mathcal{P}_s(N)$ of partitions of `N` whose parts are all at least `s`. -/
def partGe (s N : ℕ) : Finset (Nat.Partition N) := Nat.Partition.restricted N (s ≤ ·)

/-- Explicit definition of `partGe`. -/
theorem partGe_def (s N : ℕ) : partGe s N = Nat.Partition.restricted N (s ≤ ·) := rfl

@[simp, grind =]
theorem mem_partGe_iff {s N : ℕ} {X : Nat.Partition N} :
    X ∈ partGe s N ↔ ∀ n ∈ X.parts, s ≤ n := by simp [partGe_def, Nat.Partition.restricted]

theorem mem_partGe_iff_partMult {s N : ℕ} {X : Nat.Partition N} :
    X ∈ partGe s N ↔ ∀ n < s, partMult X n = 0 := by
  rw [mem_partGe_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [partMult_def, Multiset.count_eq_zero]; exact fun hm ↦ absurd (h n hm) (not_le_of_gt hn)
  · by_contra hlt; have h0 := h n (lt_of_not_ge hlt)
    rw [partMult_def, Multiset.count_eq_zero] at h0; exact h0 hn

theorem partGe_anti {s₁ s₂ N : ℕ} (hs : s₁ ≤ s₂) : partGe s₂ N ⊆ partGe s₁ N := fun _ hX ↦
  mem_partGe_iff.mpr fun n hn ↦ hs.trans (mem_partGe_iff.mp hX n hn)

@[simp] theorem partGe_zero (N : ℕ) : partGe 0 N = Finset.univ := by ext; simp

@[simp] theorem partGe_one (N : ℕ) : partGe 1 N = Finset.univ := by
  ext X; simp only [mem_partGe_iff, Finset.mem_univ, iff_true]; exact fun n hn ↦ X.parts_pos hn

/-- The set $\mathcal{P}_s^t(N)$ of partitions of `N` with `t` parts, each at least `s`. -/
def partGeCard (s t N : ℕ) : Finset (Nat.Partition N) :=
  (partGe s N).filter fun X ↦ partNorm X = t

/-- Explicit definition of `partGeCard`. -/
theorem partGeCard_def (s t N : ℕ) :
    partGeCard s t N = (partGe s N).filter fun X ↦ partNorm X = t := rfl

@[simp, grind =]
theorem mem_partGeCard_iff {s t N : ℕ} {X : Nat.Partition N} :
    X ∈ partGeCard s t N ↔ (∀ n ∈ X.parts, s ≤ n) ∧ partNorm X = t := by simp [partGeCard_def]

/-- The set $\mathcal{P}\mathcal{O}_s(N)$ of odd partitions of `N` with all parts at least `s`. -/
def partOddGe (s N : ℕ) : Finset (Nat.Partition N) :=
  (partGe s N).filter fun X ↦ ∀ n ∈ X.parts, Odd n

/-- Explicit definition of `partOddGe`. -/
theorem partOddGe_def (s N : ℕ) :
    partOddGe s N = (partGe s N).filter fun X ↦ ∀ n ∈ X.parts, Odd n := rfl

@[simp, grind =]
theorem mem_partOddGe_iff {s N : ℕ} {X : Nat.Partition N} :
    X ∈ partOddGe s N ↔ (∀ n ∈ X.parts, s ≤ n) ∧ ∀ n ∈ X.parts, Odd n := by simp [partOddGe_def]

/-- The set $\mathcal{P}\mathcal{E}_s(N)$ of even partitions of `N` with all parts at least `s`. -/
def partEvenGe (s N : ℕ) : Finset (Nat.Partition N) :=
  (partGe s N).filter fun X ↦ ∀ n ∈ X.parts, Even n

/-- Explicit definition of `partEvenGe`. -/
theorem partEvenGe_def (s N : ℕ) :
    partEvenGe s N = (partGe s N).filter fun X ↦ ∀ n ∈ X.parts, Even n := rfl

@[simp, grind =]
theorem mem_partEvenGe_iff {s N : ℕ} {X : Nat.Partition N} :
    X ∈ partEvenGe s N ↔ (∀ n ∈ X.parts, s ≤ n) ∧ ∀ n ∈ X.parts, Even n := by simp [partEvenGe_def]

/-- The set $\mathcal{P}\mathcal{O}_s^t(N)$ of partitions of `N` into `t` odd parts $\ge s$. -/
def partOddGeCard (s t N : ℕ) : Finset (Nat.Partition N) :=
  (partGeCard s t N).filter fun X ↦ ∀ n ∈ X.parts, Odd n

/-- Explicit definition of `partOddGeCard`. -/
theorem partOddGeCard_def (s t N : ℕ) :
    partOddGeCard s t N = (partGeCard s t N).filter fun X ↦ ∀ n ∈ X.parts, Odd n := rfl

@[simp, grind =]
theorem mem_partOddGeCard_iff {s t N : ℕ} {X : Nat.Partition N} :
    X ∈ partOddGeCard s t N ↔
      (∀ n ∈ X.parts, s ≤ n) ∧ partNorm X = t ∧ ∀ n ∈ X.parts, Odd n := by
  simp [partOddGeCard_def, and_assoc]

theorem mem_partOddGeCard_iff_partMult {s t N : ℕ} {X : Nat.Partition N} :
    X ∈ partOddGeCard s t N ↔ X ∈ partGeCard s t N ∧ ∀ m : ℕ, partMult X (2 * m) = 0 := by
  rw [partOddGeCard_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [partMult_def, Multiset.count_eq_zero]
    exact fun hm ↦ (Nat.not_even_iff_odd.mpr (h (2 * m) hm)) (even_two_mul m)
  · by_contra hnot; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot; have h0 := h m
    rw [show 2 * m = n by omega, partMult_def, Multiset.count_eq_zero] at h0; exact h0 hn

/-- The set $\mathcal{P}\mathcal{E}_s^t(N)$ of partitions of `N` into `t` even parts $\ge s$. -/
def partEvenGeCard (s t N : ℕ) : Finset (Nat.Partition N) :=
  (partGeCard s t N).filter fun X ↦ ∀ n ∈ X.parts, Even n

/-- Explicit definition of `partEvenGeCard`. -/
theorem partEvenGeCard_def (s t N : ℕ) :
    partEvenGeCard s t N = (partGeCard s t N).filter fun X ↦ ∀ n ∈ X.parts, Even n := rfl

@[simp, grind =]
theorem mem_partEvenGeCard_iff {s t N : ℕ} {X : Nat.Partition N} :
    X ∈ partEvenGeCard s t N ↔
      (∀ n ∈ X.parts, s ≤ n) ∧ partNorm X = t ∧ ∀ n ∈ X.parts, Even n := by
  simp [partEvenGeCard_def, and_assoc]

theorem mem_partEvenGeCard_iff_partMult {s t N : ℕ} {X : Nat.Partition N} :
    X ∈ partEvenGeCard s t N ↔ X ∈ partGeCard s t N ∧ ∀ m : ℕ, partMult X (2 * m + 1) = 0 := by
  rw [partEvenGeCard_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [partMult_def, Multiset.count_eq_zero]
    exact fun hm ↦ (Nat.not_odd_iff_even.mpr (h (2 * m + 1) hm)) ⟨m, rfl⟩
  · by_contra hnot; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot; have h0 := h m
    rw [partMult_def, Multiset.count_eq_zero] at h0; exact h0 hn

private lemma multiset_even_sum_of_forall_even (m : Multiset ℕ) (hm : ∀ n ∈ m, Even n) :
    Even m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hm a (Multiset.mem_cons_self a s)).add (ih fun n hn ↦ hm n (Multiset.mem_cons_of_mem hn))

private lemma multiset_even_sum_iff_even_card_of_forall_odd (m : Multiset ℕ)
    (hm : ∀ n ∈ m, Odd n) : Even m.sum ↔ Even m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.even_add_one, Nat.even_add]
    have ha : ¬ Even a := Nat.not_even_iff_odd.mpr (hm a (Multiset.mem_cons_self a s))
    have ih' := ih fun n hn ↦ hm n (Multiset.mem_cons_of_mem hn)
    tauto

/-- For odd `N`, the even partition set $\mathcal{P}\mathcal{E}_s^t(N)$ is empty for all `s, t`. -/
theorem partEvenGeCard_eq_empty_of_odd {s t N : ℕ} (hN : Odd N) :
    partEvenGeCard s t N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX; rw [mem_partEvenGeCard_iff] at hX
  exact Nat.not_even_iff_odd.mpr hN
    (X.parts_sum ▸ multiset_even_sum_of_forall_even X.parts hX.2.2)

/-- For odd `N` and even `t`, the odd partition set $\mathcal{P}\mathcal{O}_s^t(N)$ is empty. -/
theorem partOddGeCard_eq_empty_of_odd_even {s t N : ℕ} (hN : Odd N) (ht : Even t) :
    partOddGeCard s t N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX; rw [mem_partOddGeCard_iff, partNorm_def] at hX
  have hev : Even N := by
    rw [← X.parts_sum, multiset_even_sum_iff_even_card_of_forall_odd X.parts hX.2.2, hX.2.1]
    exact ht
  exact Nat.not_even_iff_odd.mpr hN hev

/-- For even `N` and odd `t`, the odd partition set $\mathcal{P}\mathcal{O}_s^t(N)$ is empty. -/
theorem partOddGeCard_eq_empty_of_even_odd {s t N : ℕ} (hN : Even N) (ht : Odd t) :
    partOddGeCard s t N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX; rw [mem_partOddGeCard_iff, partNorm_def] at hX
  have hev : Even t := by
    rw [← hX.2.1, ← multiset_even_sum_iff_even_card_of_forall_odd X.parts hX.2.2, X.parts_sum]
    exact hN
  exact Nat.not_even_iff_odd.mpr ht hev

end PartitionDefinitions

section LogarithmicIntegrals

/-- The logarithmic Beta-derivative integral
$lz(a, b) := \int_0^1 \log^a(t) \log^b(1 - t)\,dt$. -/
noncomputable def lzIntegral (a b : ℕ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ a * Real.log (1 - t) ^ b

/-- Explicit integral definition of `lzIntegral`. -/
theorem lzIntegral_def (a b : ℕ) :
    lzIntegral a b = ∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ a * Real.log (1 - t) ^ b := rfl

/-- The Nielsen logarithmic integral
$Lz(a, b) := \frac{1}{a!\,b!} (lz(a, b) + a\,lz(a - 1, b) + b\,lz(a, b - 1))$. -/
noncomputable def nielsenLz (a b : ℕ) : ℝ :=
  (lzIntegral a b + (a : ℝ) * lzIntegral (a - 1) b + (b : ℝ) * lzIntegral a (b - 1)) /
    ((a.factorial : ℝ) * (b.factorial : ℝ))

/-- Explicit definition of `nielsenLz`. -/
theorem nielsenLz_def (a b : ℕ) :
    nielsenLz a b =
      (lzIntegral a b + (a : ℝ) * lzIntegral (a - 1) b + (b : ℝ) * lzIntegral a (b - 1)) /
        ((a.factorial : ℝ) * (b.factorial : ℝ)) := rfl

private lemma image_exp_neg_Ioi_prelim : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi_prelim : ∀ u ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma image_one_sub_Ioo : (fun t : ℝ ↦ 1 - t) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext y; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨x, ⟨h0, h1⟩, hy⟩ ↦ hy ▸ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma hasDerivWithinAt_one_sub_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Ioo 0 1) x :=
  fun x _ ↦ (((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt

private lemma integrableOn_neg_log_pow (a : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ a) (Ioo 0 1) := by
  rw [← image_exp_neg_Ioi_prelim,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi_prelim (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  have hGamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ a) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (a : ℝ) + 1) (by positivity)
  refine hGamma.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [abs_of_pos (Real.exp_pos (-u)), mul_comm]

private lemma integrableOn_neg_log_one_sub_pow (b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log (1 - t)) ^ b) (Ioo 0 1) := by
  have h := integrableOn_neg_log_pow b
  rw [← image_one_sub_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_one_sub_Ioo (fun _ _ _ _ h ↦ by linarith)] at h
  exact h.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo

private lemma integral_Ioo_neg_log_pow (a : ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, (-Real.log t) ^ a) = (a.factorial : ℝ) := by
  rw [← image_exp_neg_Ioi_prelim,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi_prelim (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)),
    setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg,
        mul_comm (Real.exp (-u))] : EqOn _ (fun u : ℝ ↦ Real.exp (-u) * u ^ a) (Ioi 0))]
  simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
    (Real.Gamma_eq_integral (s := (a : ℝ) + 1) (by positivity)).symm

private lemma continuousOn_log_mul_log_one_sub (a b : ℕ) :
    ContinuousOn (fun t : ℝ ↦ Real.log t ^ a * Real.log (1 - t) ^ b) (Ioo 0 1) := by
  have hlog_t : ContinuousOn Real.log (Ioo 0 1) :=
    Real.continuousOn_log.mono fun t ht ↦ ht.1.ne'
  have hlog_1t : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Ioo 0 1) :=
    Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.2]
  exact (hlog_t.pow a).mul (hlog_1t.pow b)

private lemma neg_log_le_log_two {x : ℝ} (hx : 1 / 2 ≤ x) : -Real.log x ≤ Real.log 2 := by
  have h := Real.log_le_log (by norm_num) hx
  rw [one_div, Real.log_inv] at h; linarith

/-- Integrability of `t ↦ Real.log t ^ a * Real.log (1 - t) ^ b` on `(0, 1)`. -/
theorem integrableOn_lzIntegral (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.log t ^ a * Real.log (1 - t) ^ b) (Ioo 0 1) := by
  have hg : IntegrableOn (fun t ↦
      (Real.log 2) ^ b * (-Real.log t) ^ a + (Real.log 2) ^ a * (-Real.log (1 - t)) ^ b)
      (Ioo 0 1) :=
    ((integrableOn_neg_log_pow a).const_mul _).fun_add
      ((integrableOn_neg_log_one_sub_pow b).const_mul _)
  refine hg.mono' ((continuousOn_log_mul_log_one_sub a b).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have ht_pos : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  have h1t_pos : 0 ≤ -Real.log (1 - t) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le),
    abs_of_nonpos (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))]
  rcases le_total t (1 / 2) with ht12 | ht12
  · have hle : (-Real.log t) ^ a * (-Real.log (1 - t)) ^ b ≤
        (Real.log 2) ^ b * (-Real.log t) ^ a := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h1t_pos (neg_log_le_log_two (by linarith)) b) (pow_nonneg ht_pos a)
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_pos (neg_log_le_log_two ht12) a)
      (pow_nonneg h1t_pos b)).trans (le_add_of_nonneg_left (by positivity))

/-- Symmetry $lz(a, b) = lz(b, a)$. -/
theorem lzIntegral_symm (a b : ℕ) : lzIntegral a b = lzIntegral b a := by
  rw [lzIntegral_def, lzIntegral_def]
  nth_rw 2 [← image_one_sub_Ioo]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hasDerivWithinAt_one_sub_Ioo
    (fun _ _ _ _ h ↦ by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]; ring

/-- Symmetry $Lz(a, b) = Lz(b, a)$. -/
theorem nielsenLz_symm (a b : ℕ) : nielsenLz a b = nielsenLz b a := by
  simp only [nielsenLz_def, lzIntegral_symm a b, lzIntegral_symm (a - 1) b,
    lzIntegral_symm a (b - 1)]; ring

@[simp, grind =]
theorem lzIntegral_zero_zero : lzIntegral 0 0 = 1 := by simp [lzIntegral_def]

/-- Exact evaluation $lz(a, 0) = (-1)^a a!$. -/
theorem lzIntegral_nat_zero (a : ℕ) : lzIntegral a 0 = (-1 : ℝ) ^ a * (a.factorial : ℝ) := by
  rw [lzIntegral_def, ← integral_Ioo_neg_log_pow a, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [pow_zero, mul_one, ← mul_pow]; congr 1; ring

/-- Exact evaluation $lz(0, b) = (-1)^b b!$. -/
theorem lzIntegral_zero_nat (b : ℕ) : lzIntegral 0 b = (-1 : ℝ) ^ b * (b.factorial : ℝ) := by
  rw [lzIntegral_symm, lzIntegral_nat_zero]

/-- Vanishing identity $lz(a, 0) + a\,lz(a - 1, 0) = 0$ for $a \ge 1$. -/
theorem nielsenLz_zero_right_sum {a : ℕ} (ha : 1 ≤ a) :
    lzIntegral a 0 + (a : ℝ) * lzIntegral (a - 1) 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [lzIntegral_nat_zero, lzIntegral_nat_zero, Nat.add_sub_cancel, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]; ring

/-- Integrability of `t ↦ Real.log t ^ a * Real.log (1 - t) ^ b / t` on `(0, 1)` for `b ≥ 1`. -/
theorem integrableOn_log_pow_mul_log_one_sub_pow_div {a b : ℕ} (hb : 1 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ Real.log t ^ a * Real.log (1 - t) ^ b / t) (Ioo 0 1) := by
  have hg : IntegrableOn (fun t ↦ 2 * (Real.log 2) ^ (b - 1) * (-Real.log t) ^ a +
      2 * (Real.log 2) ^ a * (-Real.log (1 - t)) ^ b) (Ioo 0 1) :=
    ((integrableOn_neg_log_pow a).const_mul _).fun_add
      ((integrableOn_neg_log_one_sub_pow b).const_mul _)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t ^ a * Real.log (1 - t) ^ b / t) (Ioo 0 1) :=
    (continuousOn_log_mul_log_one_sub a b).div continuousOn_id fun _ ht ↦ ht.1.ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have ht_pos : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  have h1t_pos : 0 ≤ -Real.log (1 - t) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos ht.1,
    abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le),
    abs_of_nonpos (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))]
  rcases le_total t (1 / 2) with ht12 | ht12
  · have h1t_sub : 0 < 1 - t := by linarith [ht.2]
    have hlog_div : -Real.log (1 - t) / t ≤ 2 := by
      have hle1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_sub)
      rw [Real.log_inv, show (1 - t)⁻¹ - 1 = t / (1 - t) by field_simp [h1t_sub.ne']; ring] at hle1
      exact (div_le_iff₀ ht.1).mpr (hle1.trans (by rw [div_le_iff₀ h1t_sub]; nlinarith [ht.1]))
    have hpow_b : (-Real.log (1 - t)) ^ b / t =
        ((-Real.log (1 - t)) / t) * (-Real.log (1 - t)) ^ (b - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ← pow_succ', Nat.sub_add_cancel hb]
    have hle : (-Real.log t) ^ a * (-Real.log (1 - t)) ^ b / t ≤
        2 * (Real.log 2) ^ (b - 1) * (-Real.log t) ^ a := by
      rw [mul_div_assoc, hpow_b]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hlog_div
        (pow_le_pow_left₀ h1t_pos (neg_log_le_log_two (by linarith)) (b - 1))
        (pow_nonneg h1t_pos (b - 1)) (by norm_num)) (pow_nonneg ht_pos a)
      linarith
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  · have hinv_le : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht.1 (by norm_num)]; linarith
    have hle : (-Real.log t) ^ a * (-Real.log (1 - t)) ^ b / t ≤
        2 * (Real.log 2) ^ a * (-Real.log (1 - t)) ^ b := by
      rw [div_eq_mul_inv, mul_comm _ t⁻¹, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hinv_le
        (pow_le_pow_left₀ ht_pos (neg_log_le_log_two ht12) a) (pow_nonneg ht_pos a) (by norm_num))
        (pow_nonneg h1t_pos b)
    exact hle.trans (le_add_of_nonneg_left (by positivity))

private lemma tendsto_self_mul_log_pow_nhdsGT_zero (a : ℕ) :
    Tendsto (fun t : ℝ ↦ t * Real.log t ^ a) (𝓝[>] 0) (𝓝 0) := by
  cases a with
  | zero =>
    exact ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).congr fun _ ↦ by simp
  | succ a =>
    have hp := (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 1 / (a + 1 : ℝ))).pow
      (a + 1)
    rw [zero_pow (Nat.succ_ne_zero a)] at hp
    refine hp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / (a + 1 : ℝ))) (a + 1), ← Real.rpow_mul ht0.le,
      Nat.cast_add, Nat.cast_one, one_div_mul_cancel (by positivity : (a + 1 : ℝ) ≠ 0),
      Real.rpow_one, mul_comm]

private lemma tendsto_boundary_term_nhdsGT_zero (a b : ℕ) :
    Tendsto (fun t : ℝ ↦ t * (Real.log t ^ a * Real.log (1 - t) ^ b)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) ^ b) 0 :=
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t) 0)).pow b
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ b) (𝓝[>] 0) (𝓝 (0 ^ b)) := by
    simpa only [Function.comp_def, sub_zero, Real.log_one] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [mul_assoc, zero_mul] using (tendsto_self_mul_log_pow_nhdsGT_zero a).mul h2

private lemma tendsto_boundary_term_one_sub_nhdsGT_zero {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Tendsto (fun x : ℝ ↦ (1 - x) * (Real.log (1 - x) ^ a * Real.log x ^ b))
      (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x) 0).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 - x) / x) (𝓝[>] 0) (𝓝 (-1)) := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 :=
      ((Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 hsub).congr_deriv (by ring)
    refine hlog.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have h3 : Tendsto (fun x : ℝ ↦ Real.log (1 - x) ^ (a - 1)) (𝓝[>] 0) (𝓝 (0 ^ (a - 1))) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 - x) ^ (a - 1)) 0 :=
      ((Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t) 0)).pow (a - 1)
    simpa only [Function.comp_def, sub_zero, Real.log_one] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hprod := ((h0.mul h1).mul (tendsto_self_mul_log_pow_nhdsGT_zero b)).mul h3
  rw [mul_zero, zero_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  dsimp only
  conv_rhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  field_simp [hx0]

private lemma tendsto_setIntegral_cutoff {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun m : ℕ ↦ ∫ t in (1 / ((m : ℝ) + 3))..(1 - 1 / ((m : ℝ) + 3)), f t)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
  let c : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have hc : ∀ m : ℕ, 0 < c m ∧ c m < 1 - c m ∧ 1 - c m < 1 := fun m ↦ by
    dsimp only [c]; have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlt : 1 / ((m : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    exact ⟨by positivity, by linarith, by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]⟩
  have hrew : (fun m : ℕ ↦ ∫ t in c m..(1 - c m), f t) =
      fun m : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, (Ioo (c m) (1 - c m)).indicator f t := funext fun m ↦ by
    rw [intervalIntegral.integral_of_le (hc m).2.1.le, integral_Ioc_eq_integral_Ioo]
    have h1 := setIntegral_indicator (μ := volume) (s := Ioo (0 : ℝ) 1)
      (t := Ioo (c m) (1 - c m)) (f := f) measurableSet_Ioo
    rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (hc m).1.le (hc m).2.2.le)] at h1
    exact h1.symm
  change Tendsto (fun m : ℕ ↦ ∫ t in c m..(1 - c m), f t) atTop _
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
    (fun m ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo) hf.norm
    (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ by
      by_cases h : t ∈ Ioo (c m) (1 - c m) <;> simp [h])
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have hc_lim : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)
  have h1c_lim : Tendsto (fun m ↦ 1 - c m) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc_lim.eventually (gt_mem_nhds ht.1), h1c_lim.eventually (lt_mem_nhds ht.2)]
    with m h1 h2
  exact (Set.indicator_of_mem (s := Ioo (c m) (1 - c m)) ⟨h1, h2⟩ f).symm

/-- Single-integral representation of `nielsenLz` (swapped form): for positive integers
$a, b \ge 1$,
$$Lz(a, b) = \frac{1}{a!\,(b - 1)!} \int_0^1 \frac{\log^{b-1}(t)\,\log^a(1 - t)}{t}\,dt.$$ -/
theorem nielsenLz_eq_integral_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ (b - 1) * Real.log (1 - t) ^ a / t) /
        ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) := by
  let h₁ : ℝ → ℝ := fun t ↦ Real.log t ^ a * Real.log (1 - t) ^ b
  let h₂ : ℝ → ℝ := fun t ↦ (a : ℝ) * (Real.log t ^ (a - 1) * Real.log (1 - t) ^ b)
  let h₃ : ℝ → ℝ := fun t ↦ (b : ℝ) * (Real.log t ^ a * Real.log (1 - t) ^ (b - 1))
  let g : ℝ → ℝ := fun t ↦ (b : ℝ) * (Real.log t ^ a * Real.log (1 - t) ^ (b - 1) / (1 - t))
  let F : ℝ → ℝ := fun t ↦ t * (Real.log t ^ a * Real.log (1 - t) ^ b)
  have h₁_int : IntegrableOn h₁ (Ioo 0 1) := integrableOn_lzIntegral a b
  have h₂_int : IntegrableOn h₂ (Ioo 0 1) := (integrableOn_lzIntegral (a - 1) b).const_mul _
  have h₃_int : IntegrableOn h₃ (Ioo 0 1) := (integrableOn_lzIntegral a (b - 1)).const_mul _
  have hg_base_int := integrableOn_log_pow_mul_log_one_sub_pow_div (a := b - 1) ha
  have hg_swap : (∫ t in Ioo (0 : ℝ) 1, g t) =
      (b : ℝ) * ∫ t in Ioo (0 : ℝ) 1, Real.log t ^ (b - 1) * Real.log (1 - t) ^ a / t := by
    rw [integral_const_mul]; congr 1; nth_rw 2 [← image_one_sub_Ioo]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hasDerivWithinAt_one_sub_Ioo
      (fun _ _ _ _ h ↦ by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]; ring
  have hg_int : IntegrableOn g (Ioo 0 1) := by
    have hbase := hg_base_int
    rw [← image_one_sub_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_one_sub_Ioo (fun _ _ _ _ h ↦ by linarith)] at hbase
    exact (hbase.congr_fun (fun t _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]; ring)
      measurableSet_Ioo).const_mul (b : ℝ)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (h₁ t + h₂ t + h₃ t - g t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd_log_t : HasDerivAt (fun x : ℝ ↦ Real.log x ^ a)
        ((a : ℝ) * Real.log t ^ (a - 1) * t⁻¹) t := by
      simpa only [mul_assoc] using (Real.hasDerivAt_log ht0).fun_pow a
    have hd_log_1t : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) ^ b)
        ((b : ℝ) * Real.log (1 - t) ^ (b - 1) * (-((1 - t)⁻¹))) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-((1 - t)⁻¹)) t :=
        ((Real.hasDerivAt_log h1t).comp t hsub).congr_deriv (by ring)
      simpa only [mul_assoc] using hlog.fun_pow b
    refine ((hasDerivAt_id' t).fun_mul (hd_log_t.fun_mul hd_log_1t)).congr_deriv ?_
    dsimp only [h₁, h₂, h₃, g]; field_simp [ht0, h1t]; ring
  let k : ℝ → ℝ := fun t ↦ h₁ t + h₂ t + h₃ t - g t
  have hk_int : IntegrableOn k (Ioo 0 1) :=
    ((h₁_int.fun_add h₂_int).fun_add h₃_int).fun_sub hg_int
  let c : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have hc_lim : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (by dsimp only [c]; positivity))
  have hlim_F : Tendsto (fun m : ℕ ↦ F (1 - c m) - F (c m)) atTop (𝓝 0) := by
    have hF1 : Tendsto (fun x : ℝ ↦ F (1 - x)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_boundary_term_one_sub_nhdsGT_zero ha b).congr fun x ↦ by
        dsimp only [F]; rw [sub_sub_cancel]
    simpa only [Function.comp_def, sub_zero] using
      (hF1.comp hc_lim).sub ((tendsto_boundary_term_nhdsGT_zero a b).comp hc_lim)
  have heq_m : ∀ m : ℕ, (∫ t in c m..(1 - c m), k t) = F (1 - c m) - F (c m) := fun m ↦ by
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc0 : 0 < c m := by dsimp only [c]; positivity
    have hlt : c m < 1 - c m := by
      dsimp only [c]; have h : 1 / ((m : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      linarith
    have hsub : Set.uIcc (c m) (1 - c m) ⊆ Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hlt.le]; exact fun t ht ↦ ⟨hc0.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
    have hk_m : IntervalIntegrable k volume (c m) (1 - c m) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
        (hk_int.mono_set (Set.Ioo_subset_Ioo hc0.le (by linarith)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hF_deriv t (hsub ht)) hk_m
  have hlim_k : Tendsto (fun m : ℕ ↦ F (1 - c m) - F (c m)) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, k t)) :=
    (tendsto_setIntegral_cutoff hk_int).congr fun m ↦ heq_m m
  have hk_zero : (∫ t in Ioo (0 : ℝ) 1, k t) = 0 := tendsto_nhds_unique hlim_k hlim_F
  have hk_eval : (∫ t in Ioo (0 : ℝ) 1, k t) =
      lzIntegral a b + (a : ℝ) * lzIntegral (a - 1) b + (b : ℝ) * lzIntegral a (b - 1) -
        ∫ t in Ioo (0 : ℝ) 1, g t := by
    dsimp only [k]
    rw [integral_sub (h₁_int.fun_add h₂_int |>.fun_add h₃_int) hg_int,
      integral_add (h₁_int.fun_add h₂_int) h₃_int, integral_add h₁_int h₂_int]
    simp only [h₁, h₂, h₃, integral_const_mul, lzIntegral_def]
  have hsum_eq : lzIntegral a b + (a : ℝ) * lzIntegral (a - 1) b +
      (b : ℝ) * lzIntegral a (b - 1) =
      (b : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ (b - 1) * Real.log (1 - t) ^ a / t := by
    linarith [hk_zero, hk_eval, hg_swap]
  rw [nielsenLz_def, hsum_eq]
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm1]

/-- Single-integral representation of `nielsenLz`: for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{1}{(a - 1)!\,b!} \int_0^1 \frac{\log^{a-1}(t)\,\log^b(1 - t)}{t}\,dt.$$ -/
theorem nielsenLz_eq_integral_left {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ (a - 1) * Real.log (1 - t) ^ b / t) /
        (((a - 1).factorial : ℝ) * (b.factorial : ℝ)) := by
  rw [nielsenLz_symm, nielsenLz_eq_integral_right hb ha, mul_comm ((b.factorial : ℝ))]

/-- Bridge between `Papers.«arxiv-2101.03421».nielsenLz` and `MultipleZeta.multipleZeta`:
for positive integers $a, b \ge 1$,
$Lz(a, b) = (-1)^{a + b - 1} \zeta(a + 1, \{1\}^{b - 1})$. -/
theorem nielsenLz_eq_multipleZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (-1 : ℝ) ^ (a + b - 1) * MultipleZeta.multipleZeta ((a + 1) :: List.replicate (b - 1) 1) := by
  rw [nielsenLz_eq_integral_left ha hb]
  have hmz := MultipleZeta.multipleZeta_cons_replicate_one_eq_integral (a - 1) (b - 1)
  rw [show (a - 1) + 2 = a + 1 by omega, show (b - 1) + 1 = b by omega] at hmz
  rw [hmz, ← integral_const_mul, ← integral_div]
  have hfac_a : (((a - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_b : ((b.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hlogt : Real.log t ^ (a - 1) = (-1 : ℝ) ^ (a - 1) * (-Real.log t) ^ (a - 1) := by
    rw [← mul_pow]; congr 1; ring
  have hlog1t : Real.log (1 - t) ^ b = (-1 : ℝ) ^ b * (-Real.log (1 - t)) ^ b := by
    rw [← mul_pow]; congr 1; ring
  rw [hlogt, hlog1t]
  have hpow_sum : (a - 1) + b = a + b - 1 := by omega
  calc (((-1 : ℝ) ^ (a - 1) * (-Real.log t) ^ (a - 1)) *
        ((-1 : ℝ) ^ b * (-Real.log (1 - t)) ^ b) / t) /
        (((a - 1).factorial : ℝ) * (b.factorial : ℝ))
      = ((-1 : ℝ) ^ (a - 1) * (-1 : ℝ) ^ b) *
          (((-Real.log t) ^ (a - 1) / ((a - 1).factorial : ℝ) *
            ((-Real.log (1 - t)) ^ b / (b.factorial : ℝ)) / t)) := by
          field_simp [hfac_a, hfac_b]
    _ = (-1 : ℝ) ^ (a + b - 1) *
          ((-Real.log t) ^ (a - 1) / ((a - 1).factorial : ℝ) *
            ((-Real.log (1 - t)) ^ b / (b.factorial : ℝ)) / t) := by
          rw [← pow_add, hpow_sum]

/-- Bridge between `Papers.«arxiv-2101.03421».nielsenLz` and `MultipleZeta.nielsenPolylog`:
for positive integers $a, b \ge 1$,
$(Lz(a, b) : \mathbb{C}) = (-1)^{a + b - 1} S_{a, b}(1)$. -/
theorem ofReal_nielsenLz_eq_nielsenPolylog {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (nielsenLz a b : ℂ) = (-1 : ℂ) ^ (a + b - 1) * MultipleZeta.nielsenPolylog a b 1 := by
  rw [nielsenLz_eq_multipleZeta ha hb]
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, MultipleZeta.nielsenPolylog_succ_right, MultipleZeta.multiplePolylog_one]
  push_cast; rfl

end LogarithmicIntegrals

end Papers.arxiv_2101_03421
