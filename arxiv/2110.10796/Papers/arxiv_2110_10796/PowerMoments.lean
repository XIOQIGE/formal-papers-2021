module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_10796.Counting
public import Papers.arxiv_2110_10796.MomentSeries

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_10796.AlmostPeriodicity
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.CircleArithmeticTails
import Papers.arxiv_2110_10796.CircleDefs
import Papers.arxiv_2110_10796.DiophantineEquidist
import Papers.arxiv_2110_10796.HilbertVaaler
import Papers.arxiv_2110_10796.SawtoothMeanSquare
import Papers.arxiv_2110_10796.VoronoiExpansion

/-!
# Power Moment Estimates for the Normalized Cygan–Korányi Error Term (Proposition 4)

Formalizes Section 5 (`Proposition 4`, ``–``, lines 1484–1768) of
`arXiv:2110.10796v1`: for every integer $j \ge 1$, the dyadic $j$-th power moment
$\frac{1}{X} \int_X^{2X} \widehat{\mathcal{E}}_1(x)^j\,dx$ converges as $X \to \infty$ to the
absolutely convergent moment series `momentSeriesValue j` (``), with quantitative
remainder $O_{j,\varepsilon}(X^{-2^{1-j}+\varepsilon})$ (``, ``).

## Main declarations

* `Papers.arxiv_2110_10796.powerMomentExponent`,
  `Papers.arxiv_2110_10796.powerMomentExponent_def`,
  `Papers.arxiv_2110_10796.powerMomentExponent_pos`,
  `Papers.arxiv_2110_10796.powerMomentExponent_one`:
  the quantitative decay exponent $\eta_j = 2^{1-j} > 0$.
* `Papers.arxiv_2110_10796.exists_dyadicAvg_pow_normalizedCyganError_approx`:
  quantitative dyadic $j$-th moment estimate with error $O_{j,\varepsilon}(X^{-\eta_j+\varepsilon})$
  (``, ``).
* `Papers.arxiv_2110_10796.tendsto_dyadicAvg_pow_normalizedCyganError`:
  **Proposition 4** (``), convergence of the dyadic $j$-th power moment to
  `momentSeriesValue j`.
* `Papers.arxiv_2110_10796.exists_dyadicAvg_abs_pow_normalizedCyganError_le`:
  uniform dyadic $L^j$ bound on $|\widehat{\mathcal{E}}_1(x)|^j$ for $X \ge 2$.

## Source correspondence

Formalizes Section 5 (`Proposition 4`, ``–``, lines 1484–1768) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Quantitative Moment Exponent and Elementary Helpers -/

/-- The quantitative remainder exponent $\eta_j = 2^{1-j}$ in the dyadic $j$-th moment asymptotic.
-/
noncomputable def powerMomentExponent (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (j : ℝ))

/-- Definitional unfolding of `powerMomentExponent`. -/
theorem powerMomentExponent_def (j : ℕ) :
    powerMomentExponent j = (2 : ℝ) ^ (1 - (j : ℝ)) := by rfl

/-- Positivity of `powerMomentExponent j` for every $j \in \mathbb{N}$. -/
theorem powerMomentExponent_pos (j : ℕ) : 0 < powerMomentExponent j := by
  rw [powerMomentExponent_def]
  positivity

/-- At $j = 1$, `powerMomentExponent 1 = 1`. -/
@[simp]
theorem powerMomentExponent_one : powerMomentExponent 1 = 1 := by
  rw [powerMomentExponent_def]
  norm_num

private lemma log_le_inv_mul_rpow_pm {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have h1 : δ * Real.log x ≤ x ^ δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
    rw [Real.log_rpow hx] at h
    linarith
  calc Real.log x = δ⁻¹ * (δ * Real.log x) := by rw [inv_mul_cancel_left₀ hδ.ne']
    _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private lemma log_pow_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (k : ℕ) :
    (Real.log x) ^ k ≤ (((k : ℝ) + 1) / ε) ^ k * x ^ ε := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Real.one_le_rpow hx hε.le]
  · have hx_pos : 0 < x := zero_lt_one.trans_le hx
    let δ : ℝ := ε / ((k : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hlog1 : Real.log x ≤ δ⁻¹ * x ^ δ := log_le_inv_mul_rpow_pm hx_pos hδ
    have hinv : δ⁻¹ = ((k : ℝ) + 1) / ε := by dsimp [δ]; field_simp [hε.ne']
    have hk_le : (k : ℝ) * δ ≤ ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc (Real.log x) ^ k
        ≤ (δ⁻¹ * x ^ δ) ^ k := pow_le_pow_left₀ (Real.log_nonneg hx) hlog1 k
      _ = (((k : ℝ) + 1) / ε) ^ k * (x ^ δ) ^ (k : ℝ) := by
          rw [mul_pow, hinv, Real.rpow_natCast]
      _ = (((k : ℝ) + 1) / ε) ^ k * x ^ ((k : ℝ) * δ) := by
          rw [← Real.rpow_mul hx_pos.le, mul_comm δ (k : ℝ)]
      _ ≤ (((k : ℝ) + 1) / ε) ^ k * x ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hk_le) (by positivity)

private lemma abs_pow_sub_pow_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∀ j : ℕ, |a ^ j - b ^ j| ≤ (j : ℝ) * M ^ (j - 1) * |a - b|
  | 0 => by simp
  | j + 1 => by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hsplit : a ^ (j + 1) - b ^ (j + 1) = (a - b) * a ^ j + b * (a ^ j - b ^ j) := by
        simp only [pow_succ]; ring
      have haj : |a ^ j| ≤ M ^ j := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha j
      have ih := abs_pow_sub_pow_le hM ha hb j
      have hMj : M * ((j : ℝ) * M ^ (j - 1) * |a - b|) = (j : ℝ) * M ^ j * |a - b| := by
        have hp : M * M ^ (j - 1) = M ^ j := by
          conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
        calc M * ((j : ℝ) * M ^ (j - 1) * |a - b|)
            = (j : ℝ) * (M * M ^ (j - 1)) * |a - b| := by ring
          _ = (j : ℝ) * M ^ j * |a - b| := by rw [hp]
      rw [hsplit]
      calc |(a - b) * a ^ j + b * (a ^ j - b ^ j)|
          ≤ |(a - b) * a ^ j| + |b * (a ^ j - b ^ j)| := abs_add_le _ _
        _ = |a - b| * |a ^ j| + |b| * |a ^ j - b ^ j| := by rw [abs_mul, abs_mul]
        _ ≤ |a - b| * M ^ j + M * ((j : ℝ) * M ^ (j - 1) * |a - b|) :=
            add_le_add (mul_le_mul_of_nonneg_left haj (abs_nonneg _))
              (mul_le_mul hb ih (abs_nonneg _) hM)
        _ = |a - b| * M ^ j + (j : ℝ) * M ^ j * |a - b| := by rw [hMj]
        _ = ((j + 1 : ℕ) : ℝ) * M ^ j * |a - b| := by push_cast; ring

private lemma abs_integral_cos_le {ω : ℝ} (hω : ω ≠ 0) (X : ℝ) :
    |∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω * x)| ≤ (Real.pi * |ω|)⁻¹ := by
  let c : ℝ := 2 * Real.pi * ω
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  have hderiv : ∀ x ∈ Set.uIcc X (2 * X),
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 := ((Real.hasDerivAt_sin (c * x)).comp x h1).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h2
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (c * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [show (fun x : ℝ ↦ Real.cos (2 * Real.pi * ω * x)) = fun x : ℝ ↦ Real.cos (c * x) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable X (2 * X)),
    ← sub_div, abs_div]
  have hs1 := Real.abs_sin_le_one (c * (2 * X))
  have hs2 := Real.abs_sin_le_one (c * X)
  have hnum : |Real.sin (c * (2 * X)) - Real.sin (c * X)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  have hden : |c| = 2 * Real.pi * |ω| := by
    dsimp [c]; rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rw [hden]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hω])

/-! ### 2. Case $j = 1$ (``–``) -/

private lemma exists_dyadicAvg_normalizedCyganError_one_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x) - momentSeriesValue 1| ≤
        C * X ^ (-1 + ε) := by
  obtain ⟨C_v, hC_v, hvor⟩ := exists_normalizedCyganError_voronoi_expansion hε
  obtain ⟨C_T, hC_T, hT⟩ := exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le
  obtain ⟨_, _, hsum_32, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_three_halves
  let S_32 : ℝ := ∑' k : ℕ,
    (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hS32_nn : 0 ≤ S_32 := tsum_nonneg fun _ ↦ by positivity
  let C : ℝ := C_v + 2 * C_T * (3 / ε) ^ 2 + (Real.sqrt 2 / Real.pi ^ 2) * S_32
  refine ⟨C + 1, by positivity, fun X hX2 ↦ ?_⟩
  rw [momentSeriesValue_one, sub_zero]
  have hX_pos : 0 < X := by linarith
  let B : ℝ → ℝ := fun x ↦ -(Real.sqrt 2 / Real.pi) *
    ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)
  have hB_cont : Continuous B :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hint_E : IntervalIntegrable normalizedCyganError volume X (2 * X) := by
    simpa using intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) 1
  have hint_B : IntervalIntegrable B volume X (2 * X) := hB_cont.intervalIntegrable X (2 * X)
  have hint_S : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)
      volume X (2 * X) := intervalIntegrable_inv_sq_mul_abs_sawtoothCircleSum hX2
  have hdiff_bd : |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x) -
      ((1 / X) * ∫ x in X..(2 * X), B x)| ≤
      (C_v + 2 * C_T * (3 / ε) ^ 2) * X ^ (-1 + ε) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_E hint_B, abs_mul,
      abs_of_pos (by positivity)]
    have hpt : ∀ x ∈ Set.Icc X (2 * X),
        |normalizedCyganError x - B x| ≤
          C_v * X ^ (-1 + ε) + 2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := fun x hx ↦ by
      have hv := hvor (by linarith : 1 ≤ X) hx.1 hx.2
      have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hx.1
      have htri : |normalizedCyganError x - B x| ≤
          |normalizedCyganError x - (B x - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))| +
            |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| := by
        have heq : normalizedCyganError x - B x =
            (normalizedCyganError x - (B x - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))) -
              (2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)) := by ring
        rw [heq]
        exact abs_sub _ _
      have hsaw : |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| =
          2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      exact htri.trans (add_le_add hv hsaw.le)
    have hint_norm : IntervalIntegrable (fun x : ℝ ↦ |normalizedCyganError x - B x|)
        volume X (2 * X) := by simpa [Real.norm_eq_abs] using (hint_E.sub hint_B).norm
    have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_norm
      (intervalIntegrable_const.add (hint_S.const_mul 2)) hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_S.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
    have hint_abs : |∫ x in X..(2 * X), (normalizedCyganError x - B x)| ≤
        ∫ x in X..(2 * X), |normalizedCyganError x - B x| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦ normalizedCyganError x - B x)
          (by linarith : X ≤ 2 * X)
    have hlog2 : (Real.log X) ^ 2 ≤ (3 / ε) ^ 2 * X ^ ε :=
      (log_pow_le_rpow (by linarith : 1 ≤ X) hε 2).trans_eq (by norm_num)
    have hXcomb : X ^ (-1 : ℝ) * X ^ ε = X ^ (-1 + ε) := by rw [← Real.rpow_add hX_pos]
    calc (1 / X) * |∫ x in X..(2 * X), (normalizedCyganError x - B x)|
        ≤ (1 / X) * (X * (C_v * X ^ (-1 + ε)) +
            2 * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) :=
          mul_le_mul_of_nonneg_left (hint_abs.trans (hmono.trans_eq (by ring))) (by positivity)
      _ = C_v * X ^ (-1 + ε) +
            2 * ((1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
          field_simp [hX_pos.ne']
      _ ≤ C_v * X ^ (-1 + ε) + 2 * (C_T * X ^ (-1 : ℝ) * (Real.log X) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hT X hX2) zero_le_two)
      _ ≤ C_v * X ^ (-1 + ε) + 2 * (C_T * X ^ (-1 : ℝ) * ((3 / ε) ^ 2 * X ^ ε)) := by gcongr
      _ = (C_v + 2 * C_T * (3 / ε) ^ 2) * X ^ (-1 + ε) := by
          rw [show 2 * (C_T * X ^ (-1 : ℝ) * ((3 / ε) ^ 2 * X ^ ε)) =
            2 * C_T * (3 / ε) ^ 2 * (X ^ (-1 : ℝ) * X ^ ε) by ring, hXcomb]; ring
  have hB_int_bd : |(1 / X) * ∫ x in X..(2 * X), B x| ≤
      (Real.sqrt 2 / Real.pi ^ 2) * S_32 * X ^ (-1 + ε) := by
    have hcont_m : ∀ m : ℕ, Continuous (fun x : ℝ ↦
        (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)) :=
      fun _ ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun m _ ↦ (hcont_m m).intervalIntegrable X (2 * X)]
    have hsum_cos : |∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        ∫ x in X..(2 * X), (sumTwoSquares m : ℝ) / (m : ℝ) *
          Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)| ≤
        (1 / Real.pi) * S_32 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
          |∫ x in X..(2 * X), (sumTwoSquares m : ℝ) / (m : ℝ) *
            Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)| ≤
          (1 / Real.pi) * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ (3 / 2 : ℝ)) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity)]
        have hcos := abs_integral_cos_le hsq_pos.ne' X
        rw [abs_of_pos hsq_pos] at hcos
        have hr2_sq : (sumTwoSquares m : ℝ) ≤ (sumTwoSquares m : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero (sumTwoSquares m)
        have hpow32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]
          norm_num
        calc (sumTwoSquares m : ℝ) / (m : ℝ) *
              |∫ x in X..(2 * X), Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)|
            ≤ (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) * (Real.pi * Real.sqrt (m : ℝ))⁻¹ :=
              mul_le_mul (div_le_div_of_nonneg_right hr2_sq hm_pos.le) hcos
                (abs_nonneg _) (by positivity)
          _ = (1 / Real.pi) * ((sumTwoSquares m : ℝ) ^ 2 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
              field_simp [Real.pi_ne_zero, hm_pos.ne', hsq_pos.ne']
          _ = (1 / Real.pi) * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ (3 / 2 : ℝ)) := by
              rw [hpow32]
      have hshift : ∀ N : ℕ,
          ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ (3 / 2 : ℝ) =
            ∑ k ∈ Finset.range N,
              (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_range_succ, ih]
      calc ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, |∫ x in X..(2 * X), _|
          ≤ ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
              (1 / Real.pi) * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ (3 / 2 : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (1 / Real.pi) *
              ∑ k ∈ Finset.range ⌊X ^ 2⌋₊,
                (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Finset.mul_sum, hshift]
        _ ≤ (1 / Real.pi) * S_32 :=
            mul_le_mul_of_nonneg_left (hsum_32.sum_le_tsum _ fun _ _ ↦ by positivity)
              (by positivity)
    have hX_inv_le : X⁻¹ ≤ X ^ (-1 + ε) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / X), abs_neg,
      abs_of_pos (by positivity : 0 < Real.sqrt 2 / Real.pi)]
    calc (1 / X) * (Real.sqrt 2 / Real.pi * |∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, _|)
        ≤ X⁻¹ * (Real.sqrt 2 / Real.pi * ((1 / Real.pi) * S_32)) := by
          rw [one_div]; gcongr
      _ = (Real.sqrt 2 / Real.pi ^ 2) * S_32 * X⁻¹ := by
          rw [one_div, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]
          ring
      _ ≤ (Real.sqrt 2 / Real.pi ^ 2) * S_32 * X ^ (-1 + ε) :=
          mul_le_mul_of_nonneg_left hX_inv_le (by positivity)
  have htri : |(1 / X) * ∫ x in X..(2 * X), normalizedCyganError x| ≤
      |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x) -
        ((1 / X) * ∫ x in X..(2 * X), B x)| +
      |(1 / X) * ∫ x in X..(2 * X), B x| := by
    have heq : (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x =
        (((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x) -
          ((1 / X) * ∫ x in X..(2 * X), B x)) +
        ((1 / X) * ∫ x in X..(2 * X), B x) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  refine (htri.trans (add_le_add hdiff_bd hB_int_bd)).trans ?_
  have : 0 ≤ X ^ (-1 + ε) := Real.rpow_nonneg hX_pos.le _
  dsimp only [C]
  nlinarith

/-! ### 3. Truncated Voronoi Tail Exponential Sum (``–``) -/

private noncomputable def voronoiCosPartial (N : ℕ) (x : ℝ) : ℝ :=
  -(Real.sqrt 2 / Real.pi) * ∑ m ∈ Finset.Icc 1 N,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)

private lemma continuous_voronoiCosPartial (N : ℕ) : Continuous (voronoiCosPartial N) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

private lemma exists_abs_voronoiCosPartial_le_log :
    ∃ K > 0, ∀ {X : ℝ}, 2 ≤ X → ∀ {N : ℕ}, N ≤ ⌊X ^ 2⌋₊ → ∀ x : ℝ,
      |voronoiCosPartial N x| ≤ K * Real.log X := by
  obtain ⟨C_l, hC_l, hlog⟩ := exists_sum_sumTwoSquares_div_le_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨(Real.sqrt 2 / Real.pi) * C_l * (2 + (Real.log 2)⁻¹), by positivity,
    fun {X} hX2 {N} hNX x ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [voronoiCosPartial, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
      mul_zero, abs_zero]
    positivity
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_le : (N : ℝ) ≤ X ^ 2 := (Nat.cast_le.mpr hNX).trans (Nat.floor_le (sq_nonneg X))
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log X :=
      (Real.log_le_log (Nat.cast_pos.mpr hN1) hN_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log X :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2) |>
        fun h ↦ by rwa [div_eq_inv_mul] at h
    have hsum_le : |∑ m ∈ Finset.Icc 1 N,
        (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)| ≤
        C_l * (2 + (Real.log 2)⁻¹) * Real.log X := by
      calc |∑ m ∈ Finset.Icc 1 N, _|
          ≤ ∑ m ∈ Finset.Icc 1 N,
              |(sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _ ≤ C_l * (1 + Real.log (N : ℝ)) := hlog N hN1
        _ ≤ C_l * ((2 + (Real.log 2)⁻¹) * Real.log X) :=
            mul_le_mul_of_nonneg_left (by linarith) hC_l.le
        _ = C_l * (2 + (Real.log 2)⁻¹) * Real.log X := by ring
    dsimp only [voronoiCosPartial]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

private noncomputable def tailCutoffCoeff (N m : ℕ) : ℝ :=
  if N < m then (sumTwoSquares m : ℝ) / (m : ℝ) else 0

private noncomputable def tailCutoffExpSum (N : ℕ) (X x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
    (tailCutoffCoeff N m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)

private lemma continuous_tailCutoffExpSum (N : ℕ) (X : ℝ) : Continuous (tailCutoffExpSum N X) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal))

private lemma voronoiCosPartial_sub_eq_re {N : ℕ} {X : ℝ} (hNX : N ≤ ⌊X ^ 2⌋₊) (x : ℝ) :
    voronoiCosPartial ⌊X ^ 2⌋₊ x - voronoiCosPartial N x =
      -(Real.sqrt 2 / Real.pi) * (tailCutoffExpSum N X x).re := by
  have hre : (tailCutoffExpSum N X x).re =
      ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        tailCutoffCoeff N m * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x) := by
    dsimp only [tailCutoffExpSum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt (m : ℝ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * Real.sqrt (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  dsimp only [voronoiCosPartial]
  rw [← mul_sub, hre]
  congr 1
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 ⌊X ^ 2⌋₊ := Finset.Icc_subset_Icc_right hNX
  have hfilt : (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun m ↦ ¬ N < m) = Finset.Icc 1 N := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hNX⟩, h2⟩⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊X ^ 2⌋₊)
    (fun m ↦ N < m)
    (fun m ↦ (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x))).symm
  rw [hfilt] at hsplit
  rw [hsplit, add_sub_cancel_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [tailCutoffCoeff]
  split_ifs <;> simp

private lemma exists_dyadicAvg_norm_tailCutoffExpSum_le :
    ∃ C > 0, ∀ {X Y : ℝ}, 2 ≤ X → 2 ≤ Y → Y ≤ X ^ 2 →
      (1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum ⌊Y⌋₊ X x‖ ≤
        C * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₂, hC₂, hsum₂, hbd₂⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  obtain ⟨C₃, hC₃, hsum₃, hbd₃⟩ := exists_tsum_tail_sumTwoSquares_sq_div_three_halves
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let A₀ : ℝ := 2 + (Real.log 2)⁻¹
  let C_ms : ℝ := 2 * (C₂ + (9 / 2 : ℝ) * C₃) * A₀
  refine ⟨Real.sqrt C_ms, Real.sqrt_pos.mpr (by positivity), fun {X Y} hX2 hY2 hYX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  let N : ℕ := ⌊Y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have hY2N : Y ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast Nat.le_floor hY2
    linarith [Nat.lt_floor_add_one Y]
  have hNinv_le : (N : ℝ)⁻¹ ≤ 2 * Y⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hN_pos]
    calc (1 : ℝ) = Y⁻¹ * Y := (inv_mul_cancel₀ hY_pos.ne').symm
      _ ≤ Y⁻¹ * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hY2N (by positivity)
      _ = 2 * Y⁻¹ * (N : ℝ) := by ring
  have hXinv_N : X⁻¹ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsqN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ X := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hX_pos.le]
      exact Real.sqrt_le_sqrt (hNY.trans hYX2)
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (by positivity) hsqN
  let s : Finset ℕ := Finset.Icc 1 ⌊X ^ 2⌋₊
  let a : ℕ → ℝ := tailCutoffCoeff N
  have hint_real : IntervalIntegrable (fun x : ℝ ↦ ‖tailCutoffExpSum N X x‖ ^ 2)
      volume X (2 * X) :=
    ((continuous_tailCutoffExpSum N X).norm.pow 2).intervalIntegrable X (2 * X)
  have hW_int : ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖ ^ 2 ≤
      X * (∑ m ∈ s, a m ^ 2) + (9 / 2 : ℝ) * ∑ m ∈ s, a m ^ 2 * Real.sqrt (m : ℝ) :=
    integral_norm_expSqrtSum_sq_le a ⌊X ^ 2⌋₊ hX_pos.le
  have hshift : ∀ (f : ℕ → ℝ) (K : ℕ), ∑ m ∈ Finset.Icc 1 K, f m =
      ∑ k ∈ Finset.range K, f (k + 1) := fun f K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), Finset.sum_range_succ, ih]
  have hS2_le : ∑ m ∈ s, a m ^ 2 ≤ C₂ * (N : ℝ)⁻¹ * (1 + Real.log (2 * (N : ℝ))) := by
    have hts : Summable fun k : ℕ ↦
        if N < k + 1 then (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 :=
      hsum₂.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]
    rw [hshift (fun m ↦ a m ^ 2) ⌊X ^ 2⌋₊]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      ((hts.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans (hbd₂ N hN1))
    dsimp only [a, tailCutoffCoeff]; split_ifs <;> [rw [div_pow]; simp]
  have hS3_le : ∑ m ∈ s, a m ^ 2 * Real.sqrt (m : ℝ) ≤
      C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (N : ℝ))) := by
    have hts : Summable fun k : ℕ ↦ if N < k + 1 then
        (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0 :=
      hsum₃.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]
    rw [hshift (fun m ↦ a m ^ 2 * Real.sqrt (m : ℝ)) ⌊X ^ 2⌋₊]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      ((hts.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans (hbd₃ N hN1))
    dsimp only [a, tailCutoffCoeff]
    split_ifs
    · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpow : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hk_pos _).ne',
          ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hk_pos]; norm_num
      rw [hpow, div_div_eq_mul_div, div_pow]; ring_nf; exact le_rfl
    · simp
  have hN_mul : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_add hN_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have h1logN : 1 + Real.log (2 * (N : ℝ)) ≤ A₀ * Real.log Y := by
    have h2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log Y :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * (N : ℝ) ≤ Y ^ 2)).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log Y := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY2
    dsimp only [A₀]; linarith
  have hms : (1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖ ^ 2 ≤
      C_ms * Y⁻¹ * Real.log Y := by
    have hS3_nn : 0 ≤ ∑ m ∈ s, a m ^ 2 * Real.sqrt (m : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    calc (1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖ ^ 2
        ≤ (1 / X) * (X * (∑ m ∈ s, a m ^ 2) +
            (9 / 2 : ℝ) * ∑ m ∈ s, a m ^ 2 * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hW_int (by positivity)
      _ = ∑ m ∈ s, a m ^ 2 +
            (9 / 2 : ℝ) * X⁻¹ * ∑ m ∈ s, a m ^ 2 * Real.sqrt (m : ℝ) := by
          field_simp [hX_pos.ne']
      _ ≤ C₂ * (N : ℝ)⁻¹ * (1 + Real.log (2 * (N : ℝ))) +
            (9 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
              (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (N : ℝ)))) :=
          add_le_add hS2_le (mul_le_mul (mul_le_mul_of_nonneg_left hXinv_N (by positivity))
            hS3_le hS3_nn (by positivity))
      _ = (C₂ + (9 / 2 : ℝ) * C₃) * (N : ℝ)⁻¹ * (1 + Real.log (2 * (N : ℝ))) := by
          rw [show (9 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
              (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (N : ℝ)))) =
              ((9 / 2 : ℝ) * C₃) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
                (1 + Real.log (2 * (N : ℝ))) by ring, hN_mul]; ring
      _ ≤ (C₂ + (9 / 2 : ℝ) * C₃) * (2 * Y⁻¹) * (A₀ * Real.log Y) := by
          have : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := add_nonneg zero_le_one
            (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]))
          gcongr
      _ = C_ms * Y⁻¹ * Real.log Y := by dsimp only [C_ms]; ring
  have hlogY_pos : 0 < Real.log Y :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY2)
  let B : ℝ := C_ms * Y⁻¹ * Real.log Y
  have hB_pos : 0 < B := by positivity
  let t : ℝ := Real.sqrt B
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hB_pos
  have hint_norm : IntervalIntegrable (fun x : ℝ ↦ ‖tailCutoffExpSum N X x‖) volume X (2 * X) :=
    (continuous_tailCutoffExpSum N X).norm.intervalIntegrable X (2 * X)
  have hpt : ∀ x ∈ Set.Icc X (2 * X),
      ‖tailCutoffExpSum N X x‖ ≤ t / 2 + (2 * t)⁻¹ * ‖tailCutoffExpSum N X x‖ ^ 2 := fun x _ ↦ by
    have h1 : 2 * t * ‖tailCutoffExpSum N X x‖ ≤ t ^ 2 + ‖tailCutoffExpSum N X x‖ ^ 2 := by
      nlinarith [sq_nonneg (t - ‖tailCutoffExpSum N X x‖)]
    exact ((le_div_iff₀' (by positivity : 0 < 2 * t)).mpr h1).trans_eq
      (by field_simp [ht_pos.ne'])
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_norm
    (intervalIntegrable_const.add (hint_real.const_mul (2 * t)⁻¹)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_real.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  have hlin : ∀ J : ℝ, (1 / X) * ((2 * X - X) * (t / 2) + (2 * t)⁻¹ * J) =
      t / 2 + (2 * t)⁻¹ * ((1 / X) * J) := fun _ ↦ by field_simp [hX_pos.ne']; ring
  have hstep : (1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖ ≤
      t / 2 + (2 * t)⁻¹ * ((1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (hlin _)
  have ht_eq : t = Real.sqrt C_ms * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ (1 / 2 : ℝ) := by
    dsimp only [t, B]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, Real.sqrt_eq_rpow Y, ← Real.rpow_neg hY_pos.le]
  calc (1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum N X x‖
      ≤ t / 2 + (2 * t)⁻¹ * B :=
        hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hms (by positivity)))
    _ = t := by
        have hsq : t ^ 2 = B := Real.sq_sqrt hB_pos.le
        rw [← hsq]; field_simp [ht_pos.ne']; ring
    _ = Real.sqrt C_ms * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ (1 / 2 : ℝ) := ht_eq

/-! ### 4. Cosine Power Expansion and Diophantine Split (``–``) -/

private lemma voronoiCosPartial_pow_eq (j N : ℕ) (x : ℝ) :
    voronoiCosPartial N x ^ j =
      (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
        ∑ e ∈ signTuples j,
          ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 N),
            (∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)) *
              Real.cos (2 * Real.pi * (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) * x) := by
  have hcos_pair : ∀ θ : ℝ, ((Real.cos θ : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ * ∑ s ∈ ({-1, 1} : Finset ℤ), Complex.exp ((((s : ℝ) * θ : ℝ) : ℂ) * Complex.I) :=
    fun θ ↦ by
      rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
      push_cast
      rw [Complex.cos]
      ring_nf
  let S : ℝ := ∑ m ∈ Finset.Icc 1 N,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)
  have hS_pow_c : ((S ^ j : ℝ) : ℂ) =
      ((2 : ℂ)⁻¹) ^ j *
        ∑ e ∈ signTuples j,
          ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 N),
            ((∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi *
                (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    have hS_c : (S : ℂ) = ∑ m ∈ Finset.Icc 1 N,
        (((sumTwoSquares m : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          ((2 : ℂ)⁻¹ * ∑ s ∈ ({-1, 1} : Finset ℤ),
            Complex.exp ((((s : ℝ) * (2 * Real.pi * Real.sqrt (m : ℝ) * x) : ℝ) : ℂ) *
              Complex.I)) := by
      dsimp only [S]
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.ofReal_mul, hcos_pair]
    rw [Complex.ofReal_pow, hS_c, Finset.sum_pow']
    have hinner : ∀ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 N),
        (∏ i : Fin j, (((sumTwoSquares (m i) : ℝ) / (m i : ℝ) : ℝ) : ℂ) *
          ((2 : ℂ)⁻¹ * ∑ s ∈ ({-1, 1} : Finset ℤ),
            Complex.exp ((((s : ℝ) * (2 * Real.pi * Real.sqrt (m i : ℝ) * x) : ℝ) : ℂ) *
              Complex.I))) =
        ((2 : ℂ)⁻¹) ^ j * ∑ e ∈ signTuples j,
          ((∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi *
              (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) * x : ℝ) : ℂ) * Complex.I) :=
      fun m _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← Complex.ofReal_prod, signTuples_def, Finset.prod_univ_sum,
          mul_left_comm _ (((2 : ℂ)⁻¹) ^ j), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        congr 1
        rw [← Complex.exp_sum]
        have hsum_arg : (∑ i : Fin j,
            (((e i : ℝ) * (2 * Real.pi * Real.sqrt (m i : ℝ) * x) : ℝ) : ℂ) * Complex.I) =
            ((2 * Real.pi * (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) * x : ℝ) : ℂ) *
              Complex.I := by
          push_cast; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_arg]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
  have hS_pow_r : S ^ j = (2⁻¹ : ℝ) ^ j *
      ∑ e ∈ signTuples j,
        ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 N),
          (∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)) *
            Real.cos (2 * Real.pi * (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) * x) := by
    have hre := congrArg Complex.re hS_pow_c
    rw [Complex.ofReal_re, show ((2 : ℂ)⁻¹) ^ j = (((2⁻¹ : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    rw [hre]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hpref : (-(Real.sqrt 2 / Real.pi)) ^ j * (2⁻¹ : ℝ) ^ j =
      (-1 / (Real.sqrt 2 * Real.pi)) ^ j := by
    rw [← mul_pow]
    congr 1
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr zero_lt_two).ne']
    nlinarith [hsq2]
  change (-(Real.sqrt 2 / Real.pi) * S) ^ j = _
  rw [mul_pow, hS_pow_r, ← mul_assoc, hpref]

private lemma exists_dyadicAvg_voronoiCosPartial_pow_sub_zeroSum_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C > 0, ∀ {X Y : ℝ}, 2 ≤ X → 2 ≤ Y → Y ≤ X ^ 2 →
      |((1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊Y⌋₊ x ^ j) -
        ((-1 / (Real.sqrt 2 * Real.pi)) ^ j *
          ∑ e ∈ signTuples j,
            ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
              if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
                ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)
              else 0)| ≤
        C * (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
  obtain ⟨c_Z, hc_Z, hZ⟩ := exists_abs_signedSum_sqrt_ge j hj
  obtain ⟨C_l, hC_l, hlog_sum⟩ := exists_sum_sumTwoSquares_div_le_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let B₀ : ℝ := 2 + (Real.log 2)⁻¹
  let C : ℝ := (1 / (Real.sqrt 2 * Real.pi)) ^ j * (2 : ℝ) ^ j * (C_l * B₀) ^ j *
    (Real.pi * c_Z)⁻¹
  refine ⟨C + 1, by positivity, fun {X Y} hX2 hY2 hYX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  let M_set := Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊)
  let w : (Fin j → ℕ) → ℝ := fun m ↦ ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)
  let ω : (Fin j → ℤ) → (Fin j → ℕ) → ℝ := fun e m ↦
    ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)
  have hcont_m : ∀ (e : Fin j → ℤ) (m : Fin j → ℕ),
      Continuous (fun x : ℝ ↦ w m * Real.cos (2 * Real.pi * ω e m * x)) := fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_e : ∀ e : Fin j → ℤ,
      Continuous (fun x : ℝ ↦ ∑ m ∈ M_set, w m * Real.cos (2 * Real.pi * ω e m * x)) :=
    fun e ↦ continuous_finsetSum _ fun m _ ↦ hcont_m e m
  have hint_eq : (1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊Y⌋₊ x ^ j =
      (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
        ∑ e ∈ signTuples j, ∑ m ∈ M_set,
          w m * ((1 / X) * ∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω e m * x)) := by
    simp_rw [voronoiCosPartial_pow_eq]
    change (1 / X) * ∫ x in X..(2 * X), (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
        ∑ e ∈ signTuples j, ∑ m ∈ M_set, w m * Real.cos (2 * Real.pi * ω e m * x) = _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun e _ ↦ (hcont_e e).intervalIntegrable X (2 * X)]
    rw [← mul_assoc, mul_comm (1 / X), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hcont_m e m).intervalIntegrable X (2 * X),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hint_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_pow,
    show |-1 / (Real.sqrt 2 * Real.pi)| = 1 / (Real.sqrt 2 * Real.pi) by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]]
  have hterm_bd : ∀ e ∈ signTuples j, ∀ m ∈ M_set,
      |w m * ((1 / X) * ∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω e m * x)) -
        (if ω e m = 0 then w m else 0)| ≤
      w m * ((Real.pi * c_Z)⁻¹ * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2)) :=
    fun e he m hm ↦ by
      have hw_nn : 0 ≤ w m := Finset.prod_nonneg fun _ _ ↦ by positivity
      by_cases h0 : ω e m = 0
      · simp only [h0, ↓reduceIte, mul_zero, zero_mul, Real.cos_zero,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have : w m * ((1 / X) * (2 * X - X)) - w m = 0 := by field_simp [hX_pos.ne']; ring
        rw [this, abs_zero]; positivity
      · simp only [h0, ↓reduceIte, sub_zero]
        rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (by positivity : 0 < 1 / X)]
        have hm_bd : ∀ i : Fin j, 1 ≤ m i ∧ (m i : ℝ) ≤ Y := fun i ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i)
          exact ⟨h1, (Nat.cast_le.mpr h2).trans (Nat.floor_le hY_pos.le)⟩
        have he_sign : ∀ i : Fin j, e i = 1 ∨ e i = -1 := fun i ↦
          (mem_signTuples_iff.mp he i).symm
        have hdioph := hZ Y (by linarith) m hm_bd e he_sign h0
        have hpos_low : 0 < c_Z * Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ ((j : ℝ) - 2)) := by positivity
        have hcos := abs_integral_cos_le h0 X
        have hinv_ω : (Real.pi * |ω e m|)⁻¹ ≤
            (Real.pi * c_Z)⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
          have h1 : (Real.pi * |ω e m|)⁻¹ ≤
              (Real.pi * (c_Z * Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ ((j : ℝ) - 2))))⁻¹ :=
            inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hdioph Real.pi_pos.le)
          refine h1.trans_eq ?_
          rw [← mul_assoc, mul_inv, ← Real.rpow_neg hY_pos.le]
          congr 1; congr 1; ring
        calc w m * (1 / X * |∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω e m * x)|)
            ≤ w m * (X⁻¹ * ((Real.pi * c_Z)⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2))) := by
              rw [one_div]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hcos.trans hinv_ω) (by positivity)) hw_nn
          _ = w m * ((Real.pi * c_Z)⁻¹ * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2)) := by ring
  have hw_sum : ∑ m ∈ M_set, w m ≤ (C_l * B₀ * Real.log X) ^ j := by
    have hprod_sum : ∑ m ∈ M_set, w m =
        (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (sumTwoSquares k : ℝ) / (k : ℝ)) ^ j :=
      (Finset.sum_pow' (Finset.Icc 1 ⌊Y⌋₊)
        (fun k : ℕ ↦ (sumTwoSquares k : ℝ) / (k : ℝ)) j).symm
    have hfl1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hlogY : Real.log (⌊Y⌋₊ : ℝ) ≤ 2 * Real.log X :=
      (Real.log_le_log (Nat.cast_pos.mpr hfl1)
        ((Nat.floor_le hY_pos.le).trans hYX2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
    have h1_bd : ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (sumTwoSquares k : ℝ) / (k : ℝ) ≤
        C_l * B₀ * Real.log X := by
      calc ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (sumTwoSquares k : ℝ) / (k : ℝ)
          ≤ C_l * (1 + Real.log (⌊Y⌋₊ : ℝ)) := hlog_sum ⌊Y⌋₊ hfl1
        _ ≤ C_l * (B₀ * Real.log X) := mul_le_mul_of_nonneg_left (by dsimp [B₀]; linarith) hC_l.le
        _ = C_l * B₀ * Real.log X := by ring
    rw [hprod_sum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1_bd j
  have hcard_e : (signTuples j).card = 2 ^ j := by
    rw [signTuples_def, Fintype.card_piFinset_const, Finset.card_pair (by decide : (-1 : ℤ) ≠ 1)]
  have hsum_all :
      |∑ e ∈ signTuples j, (∑ m ∈ M_set, w m *
          ((1 / X) * ∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω e m * x)) -
        ∑ m ∈ M_set, if ω e m = 0 then w m else 0)| ≤
      (2 : ℝ) ^ j * (C_l * B₀) ^ j * (Real.pi * c_Z)⁻¹ *
        (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
    calc |∑ e ∈ signTuples j, _|
        ≤ ∑ e ∈ signTuples j, ∑ m ∈ M_set,
            |w m * ((1 / X) * ∫ x in X..(2 * X), Real.cos (2 * Real.pi * ω e m * x)) -
              (if ω e m = 0 then w m else 0)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ signTuples j, ∑ m ∈ M_set,
            w m * ((Real.pi * c_Z)⁻¹ * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2)) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun m hm ↦ hterm_bd e he m hm
      _ = (2 : ℝ) ^ j * (∑ m ∈ M_set, w m) *
            ((Real.pi * c_Z)⁻¹ * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2)) := by
          simp_rw [← Finset.sum_mul, Finset.sum_const, hcard_e, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 : ℝ) ^ j * (C_l * B₀ * Real.log X) ^ j *
            ((Real.pi * c_Z)⁻¹ * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2)) := by
          gcongr
      _ = (2 : ℝ) ^ j * (C_l * B₀) ^ j * (Real.pi * c_Z)⁻¹ *
            (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
          rw [mul_pow]; ring
  have hlogX_nn : 0 ≤ (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
    have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    positivity
  calc (1 / (Real.sqrt 2 * Real.pi)) ^ j * |∑ e ∈ signTuples j, _|
      ≤ C * (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
        exact (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans_eq (by dsimp [C]; ring)
    _ ≤ (C + 1) * (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) := by
        nlinarith

/-! ### 5. Quantitative Asymptotic (``) and Proposition 4 (``) -/

private lemma exists_dyadicAvg_pow_voronoi_replace_le (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j) -
        ((1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)| ≤
        C * X ^ (-1 + ε) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨C_v, hC_v, hvor⟩ := exists_normalizedCyganError_voronoi_expansion hδ
  obtain ⟨C_T, hC_T, hT⟩ := exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le
  obtain ⟨C_E, hC_E, hE_log⟩ := exists_abs_normalizedCyganError_le_log
  obtain ⟨K_B, hK_B, hB_log⟩ := exists_abs_voronoiCosPartial_le_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let K_E : ℝ := C_E * (2 + (Real.log 2)⁻¹)
  let K_0 : ℝ := max K_E K_B
  have hK0_pos : 0 < K_0 := lt_of_lt_of_le hK_B (le_max_right _ _)
  let L₁ : ℝ := (((j - 1 : ℕ) : ℝ) + 1) / δ
  let L₂ : ℝ := (((j + 1 : ℕ) : ℝ) + 1) / ε
  let C : ℝ := (j : ℝ) * K_0 ^ (j - 1) * (C_v * L₁ ^ (j - 1) + 2 * C_T * L₂ ^ (j + 1))
  refine ⟨C + 1, by positivity, fun X hX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hint_Ej : IntervalIntegrable (fun x : ℝ ↦ normalizedCyganError x ^ j) volume X (2 * X) :=
    intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) j
  have hint_Bj : IntervalIntegrable (fun x : ℝ ↦ voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)
      volume X (2 * X) :=
    ((continuous_voronoiCosPartial ⌊X ^ 2⌋₊).pow j).intervalIntegrable X (2 * X)
  have hint_S : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)
      volume X (2 * X) := intervalIntegrable_inv_sq_mul_abs_sawtoothCircleSum hX2
  have hM_pt : ∀ x ∈ Set.Icc X (2 * X),
      |normalizedCyganError x| ≤ K_0 * Real.log X ∧
        |voronoiCosPartial ⌊X ^ 2⌋₊ x| ≤ K_0 * Real.log X := fun x hx ↦ by
    refine ⟨?_, (hB_log hX2 le_rfl x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_nn)⟩
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hlog_x : 1 + Real.log x ≤ (2 + (Real.log 2)⁻¹) * Real.log X := by
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
        rw [← div_eq_inv_mul, one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) hX2
      have h2 : Real.log x ≤ 2 * Real.log X :=
        (Real.log_le_log (by linarith) (by nlinarith [hx.2] : x ≤ X ^ 2)).trans_eq
          (by rw [Real.log_pow, Nat.cast_ofNat])
      linarith
    calc |normalizedCyganError x|
        ≤ C_E * (1 + Real.log x) := hE_log x hx1
      _ ≤ C_E * ((2 + (Real.log 2)⁻¹) * Real.log X) := mul_le_mul_of_nonneg_left hlog_x hC_E.le
      _ = K_E * Real.log X := by dsimp [K_E]; ring
      _ ≤ K_0 * Real.log X := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_nn
  have hpt : ∀ x ∈ Set.Icc X (2 * X),
      |normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j| ≤
        (j : ℝ) * (K_0 * Real.log X) ^ (j - 1) *
          (C_v * X ^ (-1 + δ) + 2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)) :=
    fun x hx ↦ by
      obtain ⟨hE_x, hB_x⟩ := hM_pt x hx
      have hp := abs_pow_sub_pow_le (by positivity) hE_x hB_x j
      have hv := hvor (by linarith : 1 ≤ X) hx.1 hx.2
      have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hx.1
      have htri : |normalizedCyganError x - voronoiCosPartial ⌊X ^ 2⌋₊ x| ≤
          |normalizedCyganError x -
            (voronoiCosPartial ⌊X ^ 2⌋₊ x - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))| +
          2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
        have hsaw : |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| =
            2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
          rw [mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        rw [← hsaw]
        have heq : normalizedCyganError x - voronoiCosPartial ⌊X ^ 2⌋₊ x =
            (normalizedCyganError x -
              (voronoiCosPartial ⌊X ^ 2⌋₊ x - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))) -
            (2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)) := by ring
        rw [heq]
        exact abs_sub _ _
      exact hp.trans (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hv le_rfl))
        (by positivity))
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_Ej hint_Bj, abs_mul,
    abs_of_pos (by positivity)]
  have hint_norm : IntervalIntegrable
      (fun x : ℝ ↦ |normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j|)
      volume X (2 * X) := by simpa [Real.norm_eq_abs] using (hint_Ej.sub hint_Bj).norm
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_norm
    ((intervalIntegrable_const.add (hint_S.const_mul 2)).const_mul
      ((j : ℝ) * (K_0 * Real.log X) ^ (j - 1))) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hint_S.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  have hint_abs : |∫ x in X..(2 * X),
      (normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)| ≤
      ∫ x in X..(2 * X), |normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun x ↦ normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)
      (by linarith : X ≤ 2 * X)
  have hlog_j1 : (Real.log X) ^ (j - 1) * X ^ (-1 + δ) ≤ L₁ ^ (j - 1) * X ^ (-1 + ε) := by
    have h1 := log_pow_le_rpow (by linarith : 1 ≤ X) hδ (j - 1)
    have h2 : X ^ δ * X ^ (-1 + δ) = X ^ (-1 + ε) := by
      rw [← Real.rpow_add hX_pos]; dsimp [δ]; congr 1; ring
    calc (Real.log X) ^ (j - 1) * X ^ (-1 + δ)
        ≤ (L₁ ^ (j - 1) * X ^ δ) * X ^ (-1 + δ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
      _ = L₁ ^ (j - 1) * (X ^ δ * X ^ (-1 + δ)) := by ring
      _ = L₁ ^ (j - 1) * X ^ (-1 + ε) := by rw [h2]
  have hlog_jp1 : (Real.log X) ^ (j - 1) * (X ^ (-1 : ℝ) * (Real.log X) ^ 2) ≤
      L₂ ^ (j + 1) * X ^ (-1 + ε) := by
    have hp : (Real.log X) ^ (j - 1) * (Real.log X) ^ 2 = (Real.log X) ^ (j + 1) := by
      rw [← pow_add, show j - 1 + 2 = j + 1 by omega]
    have h1 := log_pow_le_rpow (by linarith : 1 ≤ X) hε (j + 1)
    have h2 : X ^ (-1 : ℝ) * X ^ ε = X ^ (-1 + ε) := by rw [← Real.rpow_add hX_pos]
    calc (Real.log X) ^ (j - 1) * (X ^ (-1 : ℝ) * (Real.log X) ^ 2)
        = X ^ (-1 : ℝ) * ((Real.log X) ^ (j - 1) * (Real.log X) ^ 2) := by ring
      _ = X ^ (-1 : ℝ) * (Real.log X) ^ (j + 1) := by rw [hp]
      _ ≤ X ^ (-1 : ℝ) * (L₂ ^ (j + 1) * X ^ ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L₂ ^ (j + 1) * (X ^ (-1 : ℝ) * X ^ ε) := by ring
      _ = L₂ ^ (j + 1) * X ^ (-1 + ε) := by rw [h2]
  have havg : (1 / X) * |∫ x in X..(2 * X),
      (normalizedCyganError x ^ j - voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)| ≤
      C * X ^ (-1 + ε) := by
    calc (1 / X) * |∫ x in X..(2 * X), _|
        ≤ (1 / X) * ((j : ℝ) * (K_0 * Real.log X) ^ (j - 1) *
            ((2 * X - X) * (C_v * X ^ (-1 + δ)) +
              2 * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)) :=
          mul_le_mul_of_nonneg_left (hint_abs.trans hmono) (by positivity)
      _ = (j : ℝ) * K_0 ^ (j - 1) * (Real.log X) ^ (j - 1) *
            (C_v * X ^ (-1 + δ) +
              2 * ((1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)) := by
          rw [mul_pow]; field_simp [hX_pos.ne']; ring
      _ ≤ (j : ℝ) * K_0 ^ (j - 1) * (Real.log X) ^ (j - 1) *
            (C_v * X ^ (-1 + δ) + 2 * (C_T * X ^ (-1 : ℝ) * (Real.log X) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hT X hX2) zero_le_two))
            (by positivity)
      _ = (j : ℝ) * K_0 ^ (j - 1) *
            (C_v * ((Real.log X) ^ (j - 1) * X ^ (-1 + δ)) +
              2 * C_T * ((Real.log X) ^ (j - 1) * (X ^ (-1 : ℝ) * (Real.log X) ^ 2))) := by ring
      _ ≤ (j : ℝ) * K_0 ^ (j - 1) *
            (C_v * (L₁ ^ (j - 1) * X ^ (-1 + ε)) +
              2 * C_T * (L₂ ^ (j + 1) * X ^ (-1 + ε))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hlog_j1 hC_v.le)
              (mul_le_mul_of_nonneg_left hlog_jp1 (by positivity))) (by positivity)
      _ = C * X ^ (-1 + ε) := by dsimp [C]; ring
  have : 0 ≤ X ^ (-1 + ε) := Real.rpow_nonneg hX_pos.le _
  linarith

private lemma exists_dyadicAvg_pow_voronoi_truncate_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C > 0, ∀ {X Y : ℝ}, 2 ≤ X → 2 ≤ Y → Y ≤ X ^ 2 →
      |((1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j) -
        ((1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊Y⌋₊ x ^ j)| ≤
        C * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K_B, hK_B, hB_log⟩ := exists_abs_voronoiCosPartial_le_log
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_dyadicAvg_norm_tailCutoffExpSum_le
  let C : ℝ := (j : ℝ) * K_B ^ (j - 1) * (Real.sqrt 2 / Real.pi) * C_tail * 2
  refine ⟨C + 1, by positivity, fun {X Y} hX2 hY2 hYX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hNX : ⌊Y⌋₊ ≤ ⌊X ^ 2⌋₊ := Nat.floor_mono hYX2
  have hint_1 : IntervalIntegrable (fun x : ℝ ↦ voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j)
      volume X (2 * X) :=
    ((continuous_voronoiCosPartial ⌊X ^ 2⌋₊).pow j).intervalIntegrable X (2 * X)
  have hint_2 : IntervalIntegrable (fun x : ℝ ↦ voronoiCosPartial ⌊Y⌋₊ x ^ j)
      volume X (2 * X) :=
    ((continuous_voronoiCosPartial ⌊Y⌋₊).pow j).intervalIntegrable X (2 * X)
  have hint_W : IntervalIntegrable (fun x : ℝ ↦ ‖tailCutoffExpSum ⌊Y⌋₊ X x‖) volume X (2 * X) :=
    (continuous_tailCutoffExpSum ⌊Y⌋₊ X).norm.intervalIntegrable X (2 * X)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hpt : ∀ x ∈ Set.Icc X (2 * X),
      |voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j| ≤
        (j : ℝ) * (K_B * Real.log X) ^ (j - 1) * (Real.sqrt 2 / Real.pi) *
          ‖tailCutoffExpSum ⌊Y⌋₊ X x‖ := fun x _ ↦ by
    have hp := abs_pow_sub_pow_le (by positivity)
      (hB_log hX2 le_rfl x) (hB_log hX2 hNX x) j
    have hd : |voronoiCosPartial ⌊X ^ 2⌋₊ x - voronoiCosPartial ⌊Y⌋₊ x| ≤
        (Real.sqrt 2 / Real.pi) * ‖tailCutoffExpSum ⌊Y⌋₊ X x‖ := by
      rw [voronoiCosPartial_sub_eq_re hNX x, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    exact (hp.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq (by ring)
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_1 hint_2, abs_mul,
    abs_of_pos (by positivity)]
  have hint_norm : IntervalIntegrable
      (fun x : ℝ ↦ |voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j|)
      volume X (2 * X) := by simpa [Real.norm_eq_abs] using (hint_1.sub hint_2).norm
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_norm
    (hint_W.const_mul ((j : ℝ) * (K_B * Real.log X) ^ (j - 1) * (Real.sqrt 2 / Real.pi))) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_abs : |∫ x in X..(2 * X),
      (voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j)| ≤
      ∫ x in X..(2 * X), |voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun x ↦ voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j)
      (by linarith : X ≤ 2 * X)
  have hlogY_sqrt : (Real.log Y) ^ (1 / 2 : ℝ) ≤ 2 * Real.log X := by
    have hlogY_le : Real.log Y ≤ 2 * Real.log X :=
      (Real.log_le_log hY_pos hYX2).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    have hlogX_ge12 : (1 / 2 : ℝ) ≤ Real.log X := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2]
    have hsq_le : 2 * Real.log X ≤ 4 * (Real.log X) ^ 2 := by nlinarith
    calc (Real.log Y) ^ (1 / 2 : ℝ)
        ≤ (2 * Real.log X) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogY_le (by norm_num)
      _ ≤ (4 * (Real.log X) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)
      _ = 2 * Real.log X := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) * (Real.log X) ^ 2 = (2 * Real.log X) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hp_add : (Real.log X) ^ (j - 1) * Real.log X = (Real.log X) ^ j := by
    conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ]
  have hbd_main : (1 / X) * |∫ x in X..(2 * X),
      (voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j - voronoiCosPartial ⌊Y⌋₊ x ^ j)| ≤
      C * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by
    calc (1 / X) * |∫ x in X..(2 * X), _|
        ≤ (1 / X) * (((j : ℝ) * (K_B * Real.log X) ^ (j - 1) * (Real.sqrt 2 / Real.pi)) *
            ∫ x in X..(2 * X), ‖tailCutoffExpSum ⌊Y⌋₊ X x‖) :=
          mul_le_mul_of_nonneg_left (hint_abs.trans hmono) (by positivity)
      _ = (j : ℝ) * K_B ^ (j - 1) * (Real.sqrt 2 / Real.pi) * (Real.log X) ^ (j - 1) *
            ((1 / X) * ∫ x in X..(2 * X), ‖tailCutoffExpSum ⌊Y⌋₊ X x‖) := by
          rw [mul_pow]; ring
      _ ≤ (j : ℝ) * K_B ^ (j - 1) * (Real.sqrt 2 / Real.pi) * (Real.log X) ^ (j - 1) *
            (C_tail * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (htail hX2 hY2 hYX2) (by positivity)
      _ ≤ (j : ℝ) * K_B ^ (j - 1) * (Real.sqrt 2 / Real.pi) * (Real.log X) ^ (j - 1) *
            (C_tail * Y ^ (-(1 / 2 : ℝ)) * (2 * Real.log X)) := by
          have : 0 ≤ (Real.log Y) ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
          gcongr
      _ = C * ((Real.log X) ^ (j - 1) * Real.log X) * Y ^ (-(1 / 2 : ℝ)) := by dsimp [C]; ring
      _ = C * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by rw [hp_add]
  have hnn : 0 ≤ (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by positivity
  have hstep : C * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) ≤
      (C + 1) * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by
    calc C * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ))
        = C * ((Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (C + 1) * ((Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (C + 1) * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := by ring
  exact hbd_main.trans hstep

/-- Quantitative dyadic $j$-th moment estimate: for every integer $j \ge 1$ and every
$\varepsilon > 0$, there exists $C > 0$ such that for all $X \ge 2$,
$$\Big|\frac{1}{X} \int_X^{2X} \widehat{\mathcal{E}}_1(x)^j\,dx -
  \mathrm{momentSeriesValue}(j)\Big| \le C\, X^{-\eta_j + \varepsilon},$$
where $\eta_j = 2^{1-j}$. -/
theorem exists_dyadicAvg_pow_normalizedCyganError_approx (j : ℕ) (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j) - momentSeriesValue j| ≤
        C * X ^ (-powerMomentExponent j + ε) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [powerMomentExponent_one]
    simpa only [pow_one] using exists_dyadicAvg_normalizedCyganError_one_approx hε
  · have hj_ge2 : 2 ≤ j := hj2
    obtain ⟨C_rep, hC_rep, hrep⟩ := exists_dyadicAvg_pow_voronoi_replace_le j hj hε
    obtain ⟨C_tr, hC_tr, htr⟩ := exists_dyadicAvg_pow_voronoi_truncate_le j hj
    obtain ⟨C_dio, hC_dio, hdio⟩ := exists_dyadicAvg_voronoiCosPartial_pow_sub_zeroSum_le j hj
    obtain ⟨C_mom, hC_mom, hmom⟩ := exists_zeroSum_sqrt_momentSeries_approx j hj
    obtain ⟨C_E, hC_E, hE_log⟩ := exists_abs_normalizedCyganError_le_log
    let α : ℝ := (2 : ℝ) ^ (2 - (j : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le1 : α ≤ 1 := by
      dsimp [α]
      have : 2 - (j : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj_ge2
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two this
    let X₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ ((j : ℝ) - 2))
    have hX₀_ge2 : 2 ≤ X₀ := by
      dsimp [X₀]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) - 2) :=
        Real.one_le_rpow one_le_two (by linarith [show (2 : ℝ) ≤ j by exact_mod_cast hj_ge2])
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two this
    let L_j : ℝ := (((j : ℝ) + 1) / ε) ^ j
    let L_3 : ℝ := (((3 : ℝ) + 1) / ε) ^ 3
    let C_large : ℝ := C_rep + (C_tr + C_dio) * L_j + 8 * C_mom * L_3
    let B_small : ℝ := (C_E * (1 + Real.log (2 * X₀))) ^ j + |momentSeriesValue j|
    let m_low : ℝ := min ((2 : ℝ) ^ (-powerMomentExponent j + ε))
      (X₀ ^ (-powerMomentExponent j + ε))
    have hm_low_pos : 0 < m_low := lt_min (by positivity) (by positivity)
    have hCL_nn : 0 ≤ C_large := by dsimp [C_large, L_j, L_3]; positivity
    have hBs_nn : 0 ≤ B_small := by
      dsimp [B_small]
      have hlog_nn : 0 ≤ Real.log (2 * X₀) := Real.log_nonneg (by linarith)
      positivity
    have hdiv_nn : 0 ≤ B_small / m_low := div_nonneg hBs_nn hm_low_pos.le
    refine ⟨C_large + B_small / m_low + 1, by linarith, fun X hX2 ↦ ?_⟩
    by_cases hXX₀ : X₀ ≤ X
    · have hX_pos : 0 < X := by linarith
      let Y : ℝ := X ^ α
      have hα_inv : ((2 : ℝ) ^ ((j : ℝ) - 2)) * α = 1 := by
        dsimp [α]
        rw [← Real.rpow_add zero_lt_two, show ((j : ℝ) - 2) + (2 - (j : ℝ)) = 0 by ring,
          Real.rpow_zero]
      have hY_ge2 : 2 ≤ Y := by
        dsimp [Y]
        have h1 := Real.rpow_le_rpow (by positivity) hXX₀ hα_pos.le
        dsimp [X₀] at h1
        rwa [← Real.rpow_mul zero_le_two, hα_inv, Real.rpow_one] at h1
      have hY_le_X2 : Y ≤ X ^ 2 := by
        dsimp [Y]
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hα_le1.trans one_le_two)
      have hY_pos : 0 < Y := by linarith
      have hY_half : Y ^ (-(1 / 2 : ℝ)) = X ^ (-powerMomentExponent j) := by
        dsimp [Y, α]
        rw [powerMomentExponent_def, ← Real.rpow_mul hX_pos.le]
        have hmul : (2 : ℝ) ^ (2 - (j : ℝ)) * (-(1 / 2 : ℝ)) = -(2 : ℝ) ^ (1 - (j : ℝ)) := by
          have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          rw [mul_neg, this, ← Real.rpow_add zero_lt_two]
          congr 1; congr 1; ring
        rw [hmul]
      have hY_dio : X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) =
          X ^ (-powerMomentExponent j) := by
        rw [sub_eq_add_neg, Real.rpow_add hY_pos, hY_half]
        have hYX : Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2)) = X := by
          dsimp [Y]
          rw [← Real.rpow_mul hX_pos.le, mul_comm, hα_inv, Real.rpow_one]
        rw [hYX, ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]
      have h1_rep : X ^ (-1 + ε) ≤ X ^ (-powerMomentExponent j + ε) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hp_le1 : powerMomentExponent j ≤ 1 := by
          rw [powerMomentExponent_def]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
            have : (2 : ℝ) ≤ j := by exact_mod_cast hj_ge2
            linarith)
        linarith
      have hlogj : (Real.log X) ^ j * X ^ (-powerMomentExponent j) ≤
          L_j * X ^ (-powerMomentExponent j + ε) := by
        have h1 := log_pow_le_rpow (by linarith : 1 ≤ X) hε j
        calc (Real.log X) ^ j * X ^ (-powerMomentExponent j)
            ≤ (L_j * X ^ ε) * X ^ (-powerMomentExponent j) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = L_j * (X ^ (-powerMomentExponent j) * X ^ ε) := by ring
          _ = L_j * X ^ (-powerMomentExponent j + ε) := by rw [← Real.rpow_add hX_pos]
      have hlogY3 : Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 ≤
          8 * L_3 * X ^ (-powerMomentExponent j + ε) := by
        have hly : Real.log Y ≤ 2 * Real.log X :=
          (Real.log_le_log hY_pos hY_le_X2).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
        have hly3 : (Real.log Y) ^ 3 ≤ 8 * (Real.log X) ^ 3 :=
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hly 3).trans_eq (by ring)
        have h1 := log_pow_le_rpow (by linarith : 1 ≤ X) hε 3
        calc Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3
            ≤ X ^ (-powerMomentExponent j) * (8 * (L_3 * X ^ ε)) := by
              rw [hY_half]
              exact mul_le_mul_of_nonneg_left
                (hly3.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) (by positivity)
          _ = 8 * L_3 * (X ^ (-powerMomentExponent j) * X ^ ε) := by ring
          _ = 8 * L_3 * X ^ (-powerMomentExponent j + ε) := by rw [← Real.rpow_add hX_pos]
      let I₁ := (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j
      let I₂ := (1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊X ^ 2⌋₊ x ^ j
      let I₃ := (1 / X) * ∫ x in X..(2 * X), voronoiCosPartial ⌊Y⌋₊ x ^ j
      let I₄ := (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
        ∑ e ∈ signTuples j,
          ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
            if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
              ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)
            else 0
      have hb1 : |I₁ - I₂| ≤ C_rep * X ^ (-powerMomentExponent j + ε) :=
        (hrep X hX2).trans (mul_le_mul_of_nonneg_left h1_rep hC_rep.le)
      have hb2 : |I₂ - I₃| ≤ C_tr * L_j * X ^ (-powerMomentExponent j + ε) := by
        calc |I₂ - I₃|
            ≤ C_tr * (Real.log X) ^ j * Y ^ (-(1 / 2 : ℝ)) := htr hX2 hY_ge2 hY_le_X2
          _ = C_tr * ((Real.log X) ^ j * X ^ (-powerMomentExponent j)) := by
              rw [hY_half, mul_assoc]
          _ ≤ C_tr * (L_j * X ^ (-powerMomentExponent j + ε)) :=
              mul_le_mul_of_nonneg_left hlogj hC_tr.le
          _ = C_tr * L_j * X ^ (-powerMomentExponent j + ε) := by ring
      have hb3 : |I₃ - I₄| ≤ C_dio * L_j * X ^ (-powerMomentExponent j + ε) := by
        calc |I₃ - I₄|
            ≤ C_dio * (Real.log X) ^ j * X⁻¹ * Y ^ ((2 : ℝ) ^ ((j : ℝ) - 2) - 1 / 2) :=
              hdio hX2 hY_ge2 hY_le_X2
          _ = C_dio * ((Real.log X) ^ j * X ^ (-powerMomentExponent j)) := by
              rw [mul_assoc (C_dio * (Real.log X) ^ j), hY_dio, mul_assoc]
          _ ≤ C_dio * (L_j * X ^ (-powerMomentExponent j + ε)) :=
              mul_le_mul_of_nonneg_left hlogj hC_dio.le
          _ = C_dio * L_j * X ^ (-powerMomentExponent j + ε) := by ring
      have hb4 : |I₄ - momentSeriesValue j| ≤
          8 * C_mom * L_3 * X ^ (-powerMomentExponent j + ε) := by
        calc |I₄ - momentSeriesValue j|
            ≤ C_mom * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := hmom Y hY_ge2
          _ = C_mom * (Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3) := by ring
          _ ≤ C_mom * (8 * L_3 * X ^ (-powerMomentExponent j + ε)) :=
              mul_le_mul_of_nonneg_left hlogY3 hC_mom.le
          _ = 8 * C_mom * L_3 * X ^ (-powerMomentExponent j + ε) := by ring
      have htri : |I₁ - momentSeriesValue j| ≤
          |I₁ - I₂| + |I₂ - I₃| + |I₃ - I₄| + |I₄ - momentSeriesValue j| := by
        have h12 := abs_sub_le I₁ I₂ (momentSeriesValue j)
        have h23 := abs_sub_le I₂ I₃ (momentSeriesValue j)
        have h34 := abs_sub_le I₃ I₄ (momentSeriesValue j)
        linarith
      have htot : |I₁ - momentSeriesValue j| ≤ C_large * X ^ (-powerMomentExponent j + ε) :=
        (htri.trans (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)).trans_eq
          (by dsimp [C_large]; ring)
      have hpos_rpow : 0 ≤ X ^ (-powerMomentExponent j + ε) := Real.rpow_nonneg hX_pos.le _
      exact htot.trans (mul_le_mul_of_nonneg_right (by linarith) hpos_rpow)
    · push Not at hXX₀
      have hX_pos : 0 < X := by linarith
      have hint_Ej : IntervalIntegrable (fun x : ℝ ↦ normalizedCyganError x ^ j)
          volume X (2 * X) :=
        intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) j
      have hint_bd : |(1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j| ≤
          (C_E * (1 + Real.log (2 * X₀))) ^ j := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hpt : ∀ x ∈ Set.Icc X (2 * X),
            ‖normalizedCyganError x ^ j‖ ≤ (C_E * (1 + Real.log (2 * X₀))) ^ j := fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ j
          refine (hE_log x (by linarith [hx.1])).trans (mul_le_mul_of_nonneg_left ?_ hC_E.le)
          exact add_le_add_right
            (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])) 1
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := X) (b := 2 * X) (C := (C_E * (1 + Real.log (2 * X₀))) ^ j) fun x hx ↦
          hpt x (Set.Ioc_subset_Icc_self ((Set.uIoc_of_le (by linarith : X ≤ 2 * X)) ▸ hx))
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * X - X)] at h
        calc (1 / X) * |∫ x in X..(2 * X), normalizedCyganError x ^ j|
            ≤ (1 / X) * ((C_E * (1 + Real.log (2 * X₀))) ^ j * (2 * X - X)) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = (C_E * (1 + Real.log (2 * X₀))) ^ j := by field_simp [hX_pos.ne']; ring
      have hsmall_bd : |((1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j) -
          momentSeriesValue j| ≤ B_small :=
        (abs_sub _ _).trans (add_le_add hint_bd le_rfl)
      have hm_le : m_low ≤ X ^ (-powerMomentExponent j + ε) := by
        rcases le_or_gt 0 (-powerMomentExponent j + ε) with hexp | hexp
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow zero_le_two hX2 hexp)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hX_pos hXX₀.le hexp.le)
      have hB_le : B_small ≤ (B_small / m_low) * X ^ (-powerMomentExponent j + ε) := by
        calc B_small = (B_small / m_low) * m_low := (div_mul_cancel₀ _ hm_low_pos.ne').symm
          _ ≤ (B_small / m_low) * X ^ (-powerMomentExponent j + ε) :=
              mul_le_mul_of_nonneg_left hm_le hdiv_nn
      have hpos_rpow : 0 ≤ X ^ (-powerMomentExponent j + ε) := Real.rpow_nonneg hX_pos.le _
      exact (hsmall_bd.trans hB_le).trans (mul_le_mul_of_nonneg_right (by linarith) hpos_rpow)

/-- Convergence of the dyadic $j$-th power moment of $\widehat{\mathcal{E}}_1(x)$ to
`momentSeriesValue j` as $X \to \infty$: for every integer $j \ge 1$,
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \widehat{\mathcal{E}}_1(x)^j\,dx
  = \sum_{s=1}^j \sum_{\substack{\ell_1 + \dots + \ell_s = j \\ \ell_i \ge 1}}
      \frac{j!}{\ell_1! \cdots \ell_s!}
      \sum_{1 \le m_1 < \dots < m_s} \prod_{i=1}^s \Xi(m_i, \ell_i).$$ -/
theorem tendsto_dyadicAvg_pow_normalizedCyganError (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ j)
      atTop (𝓝 (momentSeriesValue j)) := by
  let ε : ℝ := powerMomentExponent j / 2
  have hε : 0 < ε := half_pos (powerMomentExponent_pos j)
  obtain ⟨C, _, hbd⟩ := exists_dyadicAvg_pow_normalizedCyganError_approx j hj hε
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun X : ℝ ↦ C * X ^ (-(powerMomentExponent j / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop hε).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX2
  rw [Real.norm_eq_abs, show -(powerMomentExponent j / 2) = -powerMomentExponent j + ε by
    dsimp [ε]; ring]
  exact hbd X hX2

/-- Uniform dyadic $L^j$ moment bound: for every $j \in \mathbb{N}$, there exists $C > 0$ such
that for all $X \ge 2$,
$$\frac{1}{X} \int_X^{2X} |\widehat{\mathcal{E}}_1(x)|^j\,dx \le C.$$ -/
theorem exists_dyadicAvg_abs_pow_normalizedCyganError_le (j : ℕ) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X), |normalizedCyganError x| ^ j ≤ C := by
  let m : ℕ := 2 * max j 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  obtain ⟨C_m, hC_m, hbd_m⟩ := exists_dyadicAvg_pow_normalizedCyganError_approx m hm1
    (ε := powerMomentExponent m / 2) (half_pos (powerMomentExponent_pos m))
  refine ⟨1 + |momentSeriesValue m| + C_m + 1, by positivity, fun X hX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hint_abs : IntervalIntegrable (fun x : ℝ ↦ |normalizedCyganError x| ^ j)
      volume X (2 * X) := by
    simpa [abs_pow] using (intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) j).norm
  have hint_m : IntervalIntegrable (fun x : ℝ ↦ normalizedCyganError x ^ m)
      volume X (2 * X) :=
    intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) m
  have hpt : ∀ x ∈ Set.Icc X (2 * X),
      |normalizedCyganError x| ^ j ≤ 1 + normalizedCyganError x ^ m := fun x _ ↦ by
    have hnn_m : 0 ≤ normalizedCyganError x ^ m := by
      dsimp [m]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have habs_m : |normalizedCyganError x| ^ m = normalizedCyganError x ^ m := by
      rw [← abs_pow, abs_of_nonneg hnn_m]
    by_cases h1 : |normalizedCyganError x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h1).trans (le_add_of_nonneg_right hnn_m)
    · push Not at h1
      have hjm : j ≤ m := by dsimp [m]; omega
      calc |normalizedCyganError x| ^ j
          ≤ |normalizedCyganError x| ^ m := pow_le_pow_right₀ h1.le hjm
        _ = normalizedCyganError x ^ m := habs_m
        _ ≤ 1 + normalizedCyganError x ^ m := le_add_of_nonneg_left zero_le_one
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_abs
    (intervalIntegrable_const.add hint_m) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_m,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have havg : (1 / X) * ∫ x in X..(2 * X), |normalizedCyganError x| ^ j ≤
      1 + (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ m :=
    (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by field_simp [hX_pos.ne']; ring)
  have hm_rpow : X ^ (-powerMomentExponent m + powerMomentExponent m / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [powerMomentExponent_pos m])
  have hm_val : (1 / X) * ∫ x in X..(2 * X), normalizedCyganError x ^ m ≤
      |momentSeriesValue m| + C_m := by
    have h1 := (abs_sub_le_iff.mp (hbd_m X hX2)).1
    have h2 : C_m * X ^ (-powerMomentExponent m + powerMomentExponent m / 2) ≤ C_m :=
      mul_le_of_le_one_right hC_m.le hm_rpow
    have h3 := le_abs_self (momentSeriesValue m)
    linarith
  linarith

end Papers.arxiv_2110_10796
