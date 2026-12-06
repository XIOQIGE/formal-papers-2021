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

public import Papers.arxiv_2110_10796.CircleDefs

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.BesselContourBounds
import Papers.arxiv_2110_10796.CircleArithmeticTails
import Papers.arxiv_2110_10796.ZetaCircle
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Voronoi-Type Truncated Cosine Approximation for Weighted Circle Lattice Sums

Proves Lemma 1 (``) of `arXiv:2110.10796v1`, establishing the Voronoi-type truncated
cosine approximation for the Riesz-weighted Euclidean circle error
$$R(Y) = \sum_{0 \le m \le Y} r_2(m)\left(1 - \frac{m}{Y}\right)^{1/2} - \frac{2\pi}{3} Y
  = -\frac{1}{2\pi} \sum_{1 \le m \le M} \frac{r_2(m)}{m} \cos\bigl(2\pi\sqrt{mY}\bigr)
    + O_{\varepsilon}\bigl(Y^{-1/2 + \varepsilon}\bigr)$$
for $Y \ge 1$ and $M \asymp Y$, together with the logarithmic corollary
$|R(Y)| \ll 1 + \log Y$.

## Main declarations

* `Papers.arxiv_2110_10796.exists_circleWeightedError_voronoi_approx`:
  Lemma 1 (``), truncated Voronoi cosine approximation for `circleWeightedError`.
* `Papers.arxiv_2110_10796.exists_abs_circleWeightedError_le_log`:
  logarithmic upper bound $|R(Y)| \le C (1 + \log Y)$ for $Y \ge 1$.

## Source correspondence

Formalizes Section 2.1, Lemma 1 and its proof (``–``, lines 333–592),
plus the logarithmic bound on $R(Y)$ invoked in Section 2.2 (line 743), of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Elementary Real, Logarithmic, and Clipped-Logarithm Helpers -/

private lemma log_le_inv_mul_rpow {Y ε : ℝ} (hY : 0 < Y) (hε : 0 < ε) :
    Real.log Y ≤ ε⁻¹ * Y ^ ε := by
  rw [inv_mul_eq_div, le_div_iff₀ hε, Real.rpow_def_of_pos hY, mul_comm]
  linarith [Real.add_one_le_exp (ε * Real.log Y)]

private lemma clippedInvLog_eq_ite_of_le {T M m : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    (if m = M then T else min T (Real.log (M / m))⁻¹) = clippedInvLog T (m / M) := by
  by_cases heq : m = M
  · subst heq; simp [div_self hm.ne']
  · have hlog : 0 < Real.log (M / m) := Real.log_pos ((one_lt_div hm).mpr (lt_of_le_of_ne hmM heq))
    rw [clippedInvLog_div_symm, clippedInvLog_def]; simp [heq, hlog.ne', abs_of_pos hlog]

private lemma clippedInvLog_eq_min_of_gt {T M m : ℝ} (hM : 0 < M) (hMm : M < m) :
    min T (Real.log (m / M))⁻¹ = clippedInvLog T (m / M) := by
  have hlog : 0 < Real.log (m / M) := Real.log_pos ((one_lt_div hM).mpr hMm)
  rw [clippedInvLog_def]; simp [hlog.ne', abs_of_pos hlog]

/-! ### 2. Completed Mellin Kernel and Phragmén–Lindelöf Horizontal Bound (`eq:2.6`–`eq:2.7`) -/

private noncomputable def voronoiMellinIntegrand (Y : ℝ) (s : ℂ) : ℂ :=
  circleZeta s * (Complex.Gamma s * Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2)) *
    (Y : ℂ) ^ s

private noncomputable def voronoiCompletedFactor (s : ℂ) : ℂ :=
  Function.update (fun u : ℂ ↦ (u - 1) * circleZeta u) 1 (Real.pi : ℂ) s *
    (Complex.Gamma (s + 1) * Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2))

private lemma voronoiCompletedFactor_eq_of_ne {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    voronoiCompletedFactor s = s * (s - 1) * (circleZeta s *
      (Complex.Gamma s * Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2))) := by
  dsimp only [voronoiCompletedFactor]; rw [Function.update_of_ne hs1, Complex.Gamma_add_one s hs0]
  ring

private lemma differentiableAt_voronoiCompletedFactor {s : ℂ} (hs : -1 / 2 < s.re) :
    DifferentiableAt ℂ voronoiCompletedFactor s := by
  have hG : ∀ c : ℝ, 0 < s.re + c →
      DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + (c : ℂ))) s := fun c hc ↦
    (Complex.differentiableAt_Gamma (s + (c : ℂ)) fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp
      s (differentiableAt_id.add_const _)
  exact (differentiable_update_sub_one_mul_circleZeta s).mul (((hG 1 (by linarith)).mul_const _).div
    (by simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using hG (3 / 2) (by linarith))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)))

private lemma gamma_mul_circleZeta_of_re_eq_neg {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    {s : ℂ} (hs_re : s.re = -δ) :
    Complex.Gamma s * circleZeta s =
      (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (1 - s) * circleZeta (1 - s) := by
  have hs_nint : ∀ n : ℤ, s ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn; simp [hs_re] at hre
    rcases le_or_gt n (-1) with h | h
    · linarith [show (n : ℝ) ≤ -1 by exact_mod_cast h]
    · linarith [show (0 : ℝ) ≤ n by exact_mod_cast (by omega : 0 ≤ n)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc Complex.Gamma s * circleZeta s
      = (Real.pi : ℂ) ^ s * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s) := by
        rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hpi, add_neg_cancel,
          Complex.cpow_zero, one_mul]
    _ = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-(1 - s))) *
          Complex.Gamma (1 - s) * circleZeta (1 - s) := by
        rw [circleZeta_functional_eq hs_nint]; ring
    _ = _ := by rw [← Complex.cpow_add _ _ hpi, show s + -(1 - s) = 2 * s - 1 by ring]

private lemma norm_circleZeta_le_on_one_add_delta :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 8 → ∀ {s : ℂ}, s.re = 1 + δ →
      ‖circleZeta s‖ ≤ C * δ⁻¹ := by
  obtain ⟨C_d, hC_d, hdir⟩ := exists_sum_sumTwoSquares_div_rpow_le_inv_sub
  refine ⟨C_d, hC_d, fun {δ} hδ _ {s} hs_re ↦ ?_⟩
  rw [circleZeta_eq_LSeries (by linarith)]
  refine (norm_tsum_le_tsum_norm (summable_sumTwoSquares_mul_cpow (by linarith)).norm).trans ?_
  convert (hdir (1 + δ) (by linarith) (by linarith)).2 using 1
  · refine tsum_congr fun m ↦ ?_
    have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hm0, neg_re, hs_re, Real.rpow_neg hm0.le, div_eq_mul_inv]
  · rw [show (1 + δ) - 1 = δ by ring, div_eq_mul_inv]

private lemma exists_gamma_div_strip_bound :
    ∃ C > 0, ∀ {s₁ s₂ : ℂ}, 7 / 8 ≤ s₁.re → s₁.re ≤ 3 → 7 / 8 ≤ s₂.re → s₂.re ≤ 3 →
      |s₁.im| = |s₂.im| →
      ‖Complex.Gamma s₁ / Complex.Gamma s₂‖ ≤ C * (1 + |s₁.im|) ^ (s₁.re - s₂.re) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds (7 / 8) 3
  let B : Set ℂ := Set.Icc (7 / 8 : ℝ) 3 ×ℂ Set.Icc (-1 : ℝ) 1
  have hGc : ContinuousOn Complex.Gamma B := fun z hz ↦ (Complex.differentiableAt_Gamma z fun m hm ↦
    by have := congrArg Complex.re hm; simp at this; linarith [hz.1.1, Nat.cast_nonneg (α := ℝ) m]
    ).continuousAt.continuousWithinAt
  have hB : B.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn hB hGc.norm
  obtain ⟨z_min, hz_m, hz_min⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMinOn hB hGc.norm
  have hm0 : 0 < ‖Complex.Gamma z_min‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith [hz_m.1.1]))
  let qB : ℝ := ‖Complex.Gamma z_max‖ / ‖Complex.Gamma z_min‖
  let C₀ : ℝ := (max qB (c₂ / c₁) + 1) * 8
  refine ⟨C₀, by dsimp only [C₀, qB]; positivity, fun {s₁ s₂} h1l h1h h2l h2h him_eq ↦ ?_⟩
  have h2_ge : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (s₁.re - s₂.re) :=
    (by norm_num : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  by_cases him : |s₁.im| ≤ 1
  · have hquo : ‖Complex.Gamma s₁ / Complex.Gamma s₂‖ ≤ qB := by
      rw [norm_div]; exact div_le_div₀ (norm_nonneg _) (hz_max ⟨⟨h1l, h1h⟩, abs_le.mp him⟩) hm0
        (hz_min ⟨⟨h2l, h2h⟩, abs_le.mp (him_eq ▸ him)⟩)
    have hpow : (1 / 8 : ℝ) ≤ (1 + |s₁.im|) ^ (s₁.re - s₂.re) := by
      rcases le_total 0 (s₁.re - s₂.re) with hp0 | hp0
      · exact (by norm_num : (1 / 8 : ℝ) ≤ 1).trans
          (Real.one_le_rpow (by linarith [abs_nonneg s₁.im]) hp0)
      · exact h2_ge.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp0)
    exact hquo.trans
      ((show qB ≤ C₀ / 8 by dsimp only [C₀]; linarith [le_max_left qB (c₂ / c₁)]).trans
        (by nlinarith [show 0 ≤ C₀ by dsimp only [C₀, qB]; positivity]))
  · push Not at him; have ht0 : 0 < |s₁.im| := by linarith
    have hnum := (hstrip s₁.re ⟨h1l, h1h⟩ s₁.im him.le).2
    have hden := (hstrip s₂.re ⟨h2l, h2h⟩ s₂.im (him_eq ▸ him.le)).1
    rw [← (Complex.re_add_im s₁).symm] at hnum; rw [← (Complex.re_add_im s₂).symm, ← him_eq] at hden
    have hquo : ‖Complex.Gamma s₁ / Complex.Gamma s₂‖ ≤ (c₂ / c₁) * |s₁.im| ^ (s₁.re - s₂.re) := by
      rw [norm_div]; refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
      have : Real.exp (-Real.pi * |s₁.im| / 2) ≠ 0 := (Real.exp_pos _).ne'
      rw [← show |s₁.im| ^ (s₁.re - 1 / 2) / |s₁.im| ^ (s₂.re - 1 / 2) =
        |s₁.im| ^ (s₁.re - s₂.re) by rw [← Real.rpow_sub ht0]; congr 1; ring]; field_simp
    have hpow : |s₁.im| ^ (s₁.re - s₂.re) ≤ 8 * (1 + |s₁.im|) ^ (s₁.re - s₂.re) := by
      rcases le_total 0 (s₁.re - s₂.re) with hp0 | hp0
      · exact (Real.rpow_le_rpow ht0.le (by linarith) hp0).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
      · have h1 : (2 : ℝ) ^ (s₁.re - s₂.re) * |s₁.im| ^ (s₁.re - s₂.re) ≤
            (1 + |s₁.im|) ^ (s₁.re - s₂.re) := by
          rw [← Real.mul_rpow zero_le_two ht0.le]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp0
        linarith [(mul_le_mul_of_nonneg_right h2_ge (by positivity)).trans h1]
    exact hquo.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by
      nlinarith [show c₂ / c₁ * 8 ≤ C₀ by dsimp only [C₀]; linarith [le_max_right qB (c₂ / c₁)],
        Real.rpow_nonneg (by positivity : 0 ≤ 1 + |s₁.im|) (s₁.re - s₂.re)]))

private lemma exists_voronoiCompletedFactor_edge_bounds :
    ∃ C > 0,
      (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 8 → ∀ {s : ℂ}, s.re = 1 + δ →
        ‖voronoiCompletedFactor s‖ ≤ C * δ⁻¹ * (1 + |s.im|) ^ (1 / 2 : ℝ)) ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 8 → ∀ {s : ℂ}, s.re = -δ →
        ‖voronoiCompletedFactor s‖ ≤ C * δ⁻¹ * (1 + |s.im|) ^ (3 / 2 + 2 * δ : ℝ)) := by
  obtain ⟨C_Z, hC_Z, hZ_bd⟩ := norm_circleZeta_le_on_one_add_delta
  obtain ⟨C_G, hC_G, hG_bd⟩ := exists_gamma_div_strip_bound
  let g32 : ℝ := ‖Complex.Gamma (3 / 2 : ℂ)‖; let K : ℝ := 2 * C_Z * C_G * (g32 + 1)
  refine ⟨K, by dsimp only [K, g32]; positivity, fun {δ} hδ hδ8 {s} hs_re ↦ ?_,
      fun {δ} hδ hδ8 {s} hs_re ↦ ?_⟩
  · have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith
    have hs1_le : ‖s - 1‖ ≤ 1 + |s.im| := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans
      (by simp [hs_re, abs_of_pos hδ]; linarith)
    have hG := hG_bd (s₁ := s + 1) (s₂ := s + 3 / 2) (by simp [hs_re]; linarith)
      (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simp)
    rw [show (s + 1).re - (s + 3 / 2).re = -(1 / 2 : ℝ) by simp; ring,
      show |(s + 1).im| = |s.im| by simp] at hG
    have hpow : (1 + |s.im|) * (1 + |s.im|) ^ (-(1 / 2 : ℝ)) = (1 + |s.im|) ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (1 + |s.im|)]; rw [← Real.rpow_add (by positivity)]; norm_num
    dsimp only [voronoiCompletedFactor]
    rw [Function.update_of_ne hs1, mul_div_right_comm (Complex.Gamma (s + 1)), norm_mul, norm_mul,
      norm_mul]
    refine (mul_le_mul (mul_le_mul hs1_le (hZ_bd hδ hδ8 hs_re) (norm_nonneg _) (by positivity))
      (mul_le_mul hG (by dsimp only [g32]; linarith : ‖Complex.Gamma (3 / 2 : ℂ)‖ ≤ g32 + 1)
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [show (1 + |s.im|) * (C_Z * δ⁻¹) * (C_G * (1 + |s.im|) ^ (-(1 / 2 : ℝ)) * (g32 + 1)) =
      (C_Z * C_G * (g32 + 1)) * δ⁻¹ * ((1 + |s.im|) * (1 + |s.im|) ^ (-(1 / 2 : ℝ))) by ring, hpow]
    have : 0 ≤ C_Z * C_G * (g32 + 1) := by positivity
    dsimp only [K]; gcongr; linarith
  · have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; linarith
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith
    have hfac_eq : voronoiCompletedFactor s = (Real.pi : ℂ) ^ (2 * s - 1) * (s * (s - 1)) *
        circleZeta (1 - s) *
          (Complex.Gamma (1 - s) / Complex.Gamma (s + 3 / 2) * Complex.Gamma (3 / 2 : ℂ)) := by
      rw [voronoiCompletedFactor_eq_of_ne hs0 hs1,
        show s * (s - 1) * (circleZeta s * (Complex.Gamma s * Complex.Gamma (3 / 2 : ℂ) /
          Complex.Gamma (s + 3 / 2))) = s * (s - 1) * ((Complex.Gamma s * circleZeta s) *
            Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2)) by ring,
        gamma_mul_circleZeta_of_re_eq_neg hδ hδ8 hs_re]; ring
    have hpi : ‖(Real.pi : ℂ) ^ (2 * s - 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
        (by simp [hs_re]; linarith)
    have hs_le : ‖s‖ ≤ 1 + |s.im| := (Complex.norm_le_abs_re_add_abs_im s).trans
      (by rw [hs_re, abs_neg, abs_of_pos hδ]; linarith)
    have hs1_le : ‖s - 1‖ ≤ 2 * (1 + |s.im|) := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans
      (by simp [hs_re, abs_of_neg (by linarith : -δ - 1 < 0)]; linarith [abs_nonneg s.im])
    have hsp : ‖s * (s - 1)‖ ≤ 2 * (1 + |s.im|) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hs_le hs1_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hG := hG_bd (s₁ := 1 - s) (s₂ := s + 3 / 2) (by simp [hs_re]; linarith)
      (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simp)
    rw [show (1 - s).re - (s + 3 / 2).re = -1 / 2 + 2 * δ by simp [hs_re]; ring,
      show |(1 - s).im| = |s.im| by simp] at hG
    have hpow : (1 + |s.im|) ^ 2 * (1 + |s.im|) ^ (-1 / 2 + 2 * δ : ℝ) =
        (1 + |s.im|) ^ (3 / 2 + 2 * δ : ℝ) := by
      rw [← Real.rpow_natCast (1 + |s.im|) 2, ← Real.rpow_add (by positivity)]; congr 1; push_cast
      ring
    rw [hfac_eq, norm_mul, norm_mul, norm_mul, norm_mul (Complex.Gamma _ / _)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul hpi hsp (norm_nonneg _) zero_le_one)
        (hZ_bd hδ hδ8 (s := 1 - s) (by simp [hs_re])) (norm_nonneg _) (by positivity))
      (mul_le_mul hG (by dsimp only [g32]; linarith : ‖Complex.Gamma (3 / 2 : ℂ)‖ ≤ g32 + 1)
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
      (by rw [← hpow]; dsimp only [K]; ring)

private lemma exists_voronoiCompletedFactor_strip_bound :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ w : ℂ, -1 / 8 ≤ w.re → w.re ≤ 9 / 8 →
      ‖voronoiCompletedFactor w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨C_s, A_s, hC_s, hA_s, hZ⟩ := exists_norm_circleZeta_le_on_strip (-1 / 8) (9 / 8)
  obtain ⟨C_G, hC_G, hG_bd⟩ := exists_gamma_div_strip_bound
  have hcont : ContinuousOn voronoiCompletedFactor
      (Set.Icc (-1 / 8 : ℝ) (9 / 8) ×ℂ Set.Icc (-1) 1) := fun w hw ↦
    (differentiableAt_voronoiCompletedFactor (by linarith [hw.1.1])).continuousAt.continuousWithinAt
  obtain ⟨w₀, _, hw₀_max⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hcont.norm
  let T₀ : ℝ := 2 * C_s * (C_G * ‖Complex.Gamma (3 / 2 : ℂ)‖)
  let K : ℝ := max ‖voronoiCompletedFactor w₀‖ T₀ + 1
  have hK : 0 < K := by dsimp only [K, T₀]; positivity
  refine ⟨K, A_s + 1, hK, by linarith, fun w hw_lo hw_hi ↦ ?_⟩
  by_cases him : |w.im| ≤ 1
  · exact (hw₀_max ⟨⟨hw_lo, hw_hi⟩, abs_le.mp him⟩).trans ((le_max_left _ T₀ |>.trans (by
      dsimp only [K]; linarith)).trans (le_mul_of_one_le_right hK.le
      (Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by linarith))))
  · push Not at him; have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
    have hG := (hG_bd (s₁ := w + 1) (s₂ := w + 3 / 2) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp)).trans (mul_le_of_le_one_right hC_G.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (w + 1).im])
        (by simp; norm_num)))
    have hw1_le : ‖w - 1‖ ≤ 2 * (1 + |w.im|) := (Complex.norm_le_abs_re_add_abs_im (w - 1)).trans
      (by simp only [sub_re, one_re, sub_im, one_im, sub_zero]
          linarith [abs_le.mpr (show -2 ≤ w.re - 1 ∧ w.re - 1 ≤ 2 by constructor <;> linarith)])
    dsimp only [voronoiCompletedFactor]
    rw [Function.update_of_ne hw1, mul_div_right_comm (Complex.Gamma (w + 1)), norm_mul, norm_mul,
      norm_mul]
    refine (mul_le_mul (mul_le_mul hw1_le (hZ w hw_lo hw_hi him.le) (norm_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
      (by positivity) (by positivity)).trans ?_
    rw [show 2 * (1 + |w.im|) * (C_s * (1 + |w.im|) ^ A_s) *
        (C_G * ‖Complex.Gamma (3 / 2 : ℂ)‖) =
        T₀ * ((1 + |w.im|) ^ A_s * (1 + |w.im|) ^ (1 : ℝ)) by
      rw [Real.rpow_one]; dsimp only [T₀]; ring, ← Real.rpow_add (by positivity)]
    have hle : T₀ ≤ K := (le_max_right _ T₀).trans (by dsimp only [K]; linarith)
    gcongr

private lemma exists_norm_voronoiMellinIntegrand_horiz_le :
    ∃ C > 0, ∀ {Y T δ σ t₀ : ℝ}, 0 < Y → 2 ≤ T → 0 < δ → δ ≤ 1 / 8 →
      -δ ≤ σ → σ ≤ 1 + δ → |t₀| = T →
      ‖voronoiMellinIntegrand Y ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
        C * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * (Y / T) ^ σ := by
  obtain ⟨C_e, hC_e, hR_edge, hL_edge⟩ := exists_voronoiCompletedFactor_edge_bounds
  obtain ⟨C_p, A_p, hC_p, hA_p, hpoly⟩ := exists_voronoiCompletedFactor_strip_bound
  let K_e : ℝ := Real.exp 2 * 8 * C_e
  refine ⟨K_e, by dsimp only [K_e]; positivity, fun {Y T δ σ t₀} hY hT hδ hδ8 hσ_lo hσ_hi ht₀ ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * voronoiCompletedFactor w
  have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) := by
    have hd : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc (-δ) (1 + δ)) := fun w hw ↦
      (((differentiableAt_id.sub_const _).pow 2).cexp.mul
        (differentiableAt_voronoiCompletedFactor (by linarith [hw.1]))).differentiableWithinAt
    exact ⟨hd.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hd.continuousOn.mono (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re))⟩
  have hgauss : ∀ {w : ℂ}, -δ ≤ w.re → w.re ≤ 1 + δ →
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp 2 * Real.exp (-((w.im - t₀) ^ 2)) :=
    fun {w} hw_lo hw_hi ↦ by
      rw [Complex.norm_exp, ← Real.exp_add, show ((w - (t₀ : ℂ) * I) ^ 2).re =
        w.re ^ 2 - (w.im - t₀) ^ 2 by simp [sq, Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith)
  have h_growth : ∃ A B : ℝ,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, A_p + 1, Asymptotics.IsBigO.of_bound (Real.exp 2 * C_p * (2 : ℝ) ^ A_p) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with w hw_n hw_m
    have h2 : ‖w‖ ^ A_p ≤ Real.exp ((A_p + 1) * ‖w‖ ^ (1 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_def_of_pos (by linarith)]
      have hlogw : Real.log ‖w‖ ≤ ‖w‖ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hlogw hA_p])
    have hw_poly := (hpoly w (by linarith [hw_m.1]) (by linarith [hw_m.2])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (show 1 + |w.im| ≤ 2 * ‖w‖ by linarith [Complex.abs_im_le_norm w]) hA_p) hC_p.le)
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [h]; rw [norm_mul]
    refine (mul_le_mul ((hgauss hw_m.1.le hw_m.2.le).trans (mul_le_of_le_one_right
      (Real.exp_pos 2).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w.im - t₀)]))))
      hw_poly (norm_nonneg _) (Real.exp_pos 2).le).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity),
      show Real.exp 2 * (C_p * ((2 : ℝ) ^ A_p * ‖w‖ ^ A_p)) =
        Real.exp 2 * C_p * (2 : ℝ) ^ A_p * ‖w‖ ^ A_p by ring]
    rw [Real.rpow_one] at h2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h_edge : ∀ (w : ℂ) (α : ℝ), 0 ≤ α → α ≤ 2 → -δ ≤ w.re → w.re ≤ 1 + δ →
      ‖voronoiCompletedFactor w‖ ≤ C_e * δ⁻¹ * (1 + |w.im|) ^ α → ‖h w‖ ≤ K_e * δ⁻¹ * T ^ α :=
    fun w α hα0 hα2 hw_lo hw_hi hfac ↦ by
      have htri : |w.im| ≤ T + |w.im - t₀| :=
        ht₀ ▸ (by ring_nf : |w.im| = |t₀ + (w.im - t₀)|).trans_le (abs_add_le _ _)
      have hprod : 1 + |w.im| ≤ 2 * T * (1 + |w.im - t₀|) := by nlinarith [abs_nonneg (w.im - t₀)]
      have hpow_le : (1 + |w.im|) ^ α ≤ 4 * T ^ α * (1 + |w.im - t₀|) ^ 2 := by
        refine (Real.rpow_le_rpow (by positivity) hprod hα0).trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by linarith)]
        gcongr
        · exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα2).trans_eq (by norm_num)
        · exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t₀)])
            hα2).trans_eq (Real.rpow_two _)
      have hsq_exp : (1 + |w.im - t₀|) ^ 2 ≤ 2 * Real.exp ((w.im - t₀) ^ 2) := by
        nlinarith [sq_nonneg (|w.im - t₀| - 1), sq_abs (w.im - t₀),
          Real.add_one_le_exp ((w.im - t₀) ^ 2)]
      have hexp_sq : Real.exp (-((w.im - t₀) ^ 2)) * (1 + |w.im - t₀|) ^ 2 ≤ 2 :=
        (mul_le_mul_of_nonneg_left hsq_exp (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
      dsimp only [h]; rw [norm_mul]
      refine (mul_le_mul (hgauss hw_lo hw_hi) (hfac.trans (mul_le_mul_of_nonneg_left hpow_le
        (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
      rw [show Real.exp 2 * Real.exp (-((w.im - t₀) ^ 2)) *
          (C_e * δ⁻¹ * (4 * T ^ α * (1 + |w.im - t₀|) ^ 2)) =
          (Real.exp (-((w.im - t₀) ^ 2)) * (1 + |w.im - t₀|) ^ 2) *
            (Real.exp 2 * 4 * C_e * δ⁻¹ * T ^ α) by ring]
      exact (mul_le_mul_of_nonneg_right hexp_sq (by positivity)).trans_eq
        (by dsimp only [K_e]; ring)
  set z : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
  have hz_re : z.re = σ := by simp [z]
  have hz_im : z.im = t₀ := by simp [z]
  have h_interp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow (by linarith)
    h_diffCont h_growth
    (fun w hw ↦ h_edge w (3 / 2 + 2 * δ) (by linarith) (by linarith) hw.ge (by linarith [hw])
      (hL_edge hδ hδ8 hw))
    (fun w hw ↦ h_edge w (1 / 2) (by norm_num) (by norm_num) (by linarith [hw]) hw.le
      (hR_edge hδ hδ8 hw))
    (z := z) ⟨by rw [hz_re]; exact hσ_lo, by rw [hz_re]; exact hσ_hi⟩
  set θ : ℝ := (z.re - -δ) / (1 + δ - -δ)
  have hexp_interp : (K_e * δ⁻¹ * T ^ (3 / 2 + 2 * δ : ℝ)) ^ (1 - θ) *
      (K_e * δ⁻¹ * T ^ (1 / 2 : ℝ)) ^ θ = K_e * δ⁻¹ * T ^ (3 / 2 + δ - σ : ℝ) := by
    have hbase : 0 < K_e * δ⁻¹ := by dsimp only [K_e]; positivity
    rw [Real.mul_rpow hbase.le (by positivity), Real.mul_rpow hbase.le (by positivity),
      ← Real.rpow_mul hT0.le, ← Real.rpow_mul hT0.le, mul_mul_mul_comm,
      ← Real.rpow_add hbase, sub_add_cancel, Real.rpow_one, ← Real.rpow_add hT0]
    congr 2; dsimp only [θ]; rw [hz_re]; have hden : (1 : ℝ) + δ - -δ ≠ 0 := by linarith
    field_simp [hden]; ring
  rw [hexp_interp] at h_interp
  have hfac_z : ‖voronoiCompletedFactor z‖ ≤ K_e * δ⁻¹ * T ^ (3 / 2 + δ - σ : ℝ) := by
    have hexp_ge1 : 1 ≤ ‖Complex.exp ((z - (t₀ : ℂ) * I) ^ 2)‖ := by
      rw [show z - (t₀ : ℂ) * I = (σ : ℂ) by dsimp only [z]; ring, Complex.norm_exp,
        show ((σ : ℂ) ^ 2).re = σ ^ 2 by simp [sq]]
      exact Real.one_le_exp (sq_nonneg σ)
    dsimp only [h] at h_interp; rw [norm_mul] at h_interp
    exact (le_mul_of_one_le_left (norm_nonneg _) hexp_ge1).trans h_interp
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hz_im; rw [← hz_im, abs_zero] at ht₀; linarith
  have hz1 : z ≠ 1 := fun h1 ↦ by rw [h1, one_im] at hz_im; rw [← hz_im, abs_zero] at ht₀; linarith
  have hprod_ge : T ^ 2 ≤ ‖z * (z - 1)‖ := by
    rw [sq, norm_mul]
    exact mul_le_mul (by rw [← ht₀, ← hz_im]; exact Complex.abs_im_le_norm z)
      (by rw [← (by simp [hz_im, ht₀] : |(z - 1).im| = T)]; exact Complex.abs_im_le_norm _)
      hT0.le (norm_nonneg _)
  have hmul_bd : T ^ 2 * ‖voronoiMellinIntegrand Y z‖ ≤
      K_e * δ⁻¹ * T ^ (3 / 2 + δ - σ : ℝ) * Y ^ σ := by
    refine (mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)).trans ?_
    rw [← norm_mul, show z * (z - 1) * voronoiMellinIntegrand Y z =
        voronoiCompletedFactor z * (Y : ℂ) ^ z by
      dsimp only [voronoiMellinIntegrand]; rw [voronoiCompletedFactor_eq_of_ne hz0 hz1]; ring,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hz_re]
    gcongr
  have hT_id : T ^ (3 / 2 + δ - σ : ℝ) * Y ^ σ / T ^ 2 = T ^ (δ - 1 / 2 : ℝ) * (Y / T) ^ σ := by
    rw [Real.div_rpow hY.le hT0.le, mul_div_assoc',
      div_eq_div_iff (by positivity) (by positivity), ← Real.rpow_two T]
    calc T ^ (3 / 2 + δ - σ : ℝ) * Y ^ σ * T ^ σ
        = (T ^ (3 / 2 + δ - σ : ℝ) * T ^ σ) * Y ^ σ := by ring
      _ = (T ^ (δ - 1 / 2 : ℝ) * T ^ (2 : ℝ)) * Y ^ σ := by
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; congr 2; ring
      _ = T ^ (δ - 1 / 2 : ℝ) * Y ^ σ * T ^ (2 : ℝ) := by ring
  refine ((le_div_iff₀' (sq_pos_of_pos hT0)).mpr hmul_bd).trans_eq ?_
  rw [mul_assoc (K_e * δ⁻¹), mul_div_assoc (K_e * δ⁻¹), hT_id, ← mul_assoc]

/-! ### 3. Truncated Mellin Inversion (`eq:2.3`) and Residue Shift (`eq:2.8`) -/

private lemma exists_voronoi_mellin_trunc_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {Y T δ : ℝ}, 2 ≤ Y → 1 ≤ T → 0 < δ → δ ≤ 1 / 8 → Y ^ δ = Real.exp 1 →
      ‖((∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) : ℝ) :
            ℂ) - (1 + (2 * (Real.pi : ℂ) * I)⁻¹ *
            (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)))‖ ≤
        C * Y * T ^ (-(3 / 2 : ℝ)) * (δ⁻¹ + Y ^ (ε / 2) * (T / Y + Real.log Y)) := by
  obtain ⟨C_mt, hC_mt, hmt⟩ := circleWeightKernel_mellin_tail_bound (b := 9 / 8) zero_lt_one
  obtain ⟨C_ms, hC_ms, hms⟩ := exists_tsum_sumTwoSquares_minInvLog_le (half_pos hε)
  refine ⟨Real.pi⁻¹ * C_mt * Real.exp 1 * C_ms, by positivity, fun {Y T δ} hY2 hT1 hδ hδ8 hYδ ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  set σ : ℝ := 1 + δ; have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  let g : ℝ → ℂ := fun t ↦ circleZeta ((σ : ℂ) + (t : ℂ) * I) *
    mellin (circleWeightKernel (1 / 2)) ((σ : ℂ) + (t : ℂ) * I) * (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
  have hmellin : ∀ t : ℝ, mellin (circleWeightKernel (1 / 2)) ((σ : ℂ) + (t : ℂ) * I) =
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * Complex.Gamma (3 / 2 : ℂ) /
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I + 3 / 2) := fun t ↦ by
    rw [mellin_circleWeightKernel (by norm_num) (by simp; linarith),
      show ((1 / 2 : ℝ) : ℂ) + 1 = (3 / 2 : ℂ) by norm_num, add_assoc]; norm_num
  have hg_int :=
    integrable_circleZeta_mul_mellin_circleWeightKernel (w := 1 / 2) (by norm_num) hσ1 hY0
  have hdiff_eq :
      ((∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) : ℝ) :
          ℂ) - (1 + (2 * (Real.pi : ℂ) * I)⁻¹ *
            (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y ((σ : ℂ) + (t : ℂ) * I))) =
      (1 / (2 * Real.pi) : ℂ) * ((∫ t in Set.Ioi T, g t) + (∫ t in Set.Iio (-T), g t)) := by
    have hsum_eq :
        ((∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) : ℝ) :
            ℂ) = 1 + (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t := by
      push_cast; rw [tsum_sumTwoSquares_mul_circleWeightKernel_eq_sum hY0,
        tsum_sumTwoSquares_mul_circleWeightKernel_eq_integral (by norm_num) hσ1 hY0]
    simp_rw [show ∀ t : ℝ, voronoiMellinIntegrand Y ((σ : ℂ) + (t : ℂ) * I) = g t from fun t ↦ by
      dsimp only [g, voronoiMellinIntegrand]; rw [hmellin t]]
    rw [hsum_eq, show (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, g t) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, g t by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero],
      ← MeasureTheory.integral_Iic_eq_integral_Iio]
    linear_combination (1 / (2 * Real.pi) : ℂ) *
      (-(intervalIntegral.integral_Iic_add_Ioi (b := T) hg_int.integrableOn
          hg_int.integrableOn) +
        intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T) hg_int.integrableOn
          hg_int.integrableOn)
  have hms_bd := hms hδ (by linarith) hT1 hY2
  have htail_piece : ∀ S : Set ℝ, (S = Set.Ioi T ∨ S = Set.Iio (-T)) →
      ‖∫ t in S, g t‖ ≤ C_mt * Real.exp 1 * Y * T ^ (-(3 / 2 : ℝ)) *
        (C_ms * (δ⁻¹ + Y ^ (ε / 2) * (T / Y + Real.log Y))) := fun S hS ↦ by
    have htsum_S : ∫ t in S, g t = ∑' m : ℕ, (sumTwoSquares (m + 1) : ℂ) *
          ∫ t in S, mellin (circleWeightKernel (1 / 2)) ((σ : ℂ) + (t : ℂ) * I) *
            ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I) :=
      hS.elim (fun h ↦ h ▸ integral_Ioi_circleZeta_mul_mellin_eq_tsum (by norm_num) hσ1 hY0 T)
        (fun h ↦ h ▸ integral_Iio_circleZeta_mul_mellin_eq_tsum (by norm_num) hσ1 hY0 T)
    let b : ℕ → ℝ := fun m ↦ (C_mt * Real.exp 1 * Y * T ^ (-(3 / 2 : ℝ))) *
      ((sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) *
        (1 + clippedInvLog T (Y / ((m + 1 : ℕ) : ℝ))))
    have hterm_le : ∀ m : ℕ, ‖(sumTwoSquares (m + 1) : ℂ) *
          ∫ t in S, mellin (circleWeightKernel (1 / 2)) ((σ : ℂ) + (t : ℂ) * I) *
            ((Y : ℂ) / ((m + 1 : ℕ) : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ b m := fun m ↦ by
      have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      simp_rw [hmellin]
      have hmt_m := hmt (σ := σ) (by dsimp only [σ]; linarith) (by dsimp only [σ]; linarith)
        (Nat.succ_pos m) hY0 hT1
      have hdiv := div_one_add_mul_abs_log_le_clippedInvLog (by linarith : 0 ≤ T)
        (Y / ((m + 1 : ℕ) : ℝ))
      have hbase := (hS.elim (fun h ↦ h ▸ hmt_m.1) (fun h ↦ h ▸ hmt_m.2)).trans
        (mul_le_mul_of_nonneg_left (hdiv.trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
      have hY_pow : (Y / ((m + 1 : ℕ) : ℝ)) ^ σ = Real.exp 1 * Y / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) := by
        dsimp only [σ]; rw [Real.div_rpow hY0.le hm0.le, Real.rpow_add hY0, Real.rpow_one,
          hYδ, mul_comm Y]
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)).trans_eq
        (by rw [hY_pow]; dsimp only [b]; ring)
    have hnorm_s := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hms_bd.1.mul_left _)
    rw [htsum_S]
    refine (norm_tsum_le_tsum_norm hnorm_s).trans
      ((hnorm_s.tsum_le_tsum hterm_le (hms_bd.1.mul_left _)).trans ?_)
    dsimp only [b]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hms_bd.2 (by positivity)
  rw [hdiff_eq, norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = (2 * Real.pi)⁻¹ by
    simp [abs_of_pos Real.pi_pos, mul_comm]]
  have hsum_tail := (norm_add_le (∫ t in Set.Ioi T, g t) (∫ t in Set.Iio (-T), g t)).trans
    (add_le_add (htail_piece _ (Or.inl rfl)) (htail_piece _ (Or.inr rfl)))
  exact (mul_le_mul_of_nonneg_left hsum_tail (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero]; ring)

private lemma rectInt_voronoiMellinIntegrand_eq {Y δ T : ℝ}
    (hY : 0 < Y) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hT : 0 < T) :
    RiemannZeta.rectInt (voronoiMellinIntegrand Y) (-δ) (1 + δ) (-T) T =
      2 * (Real.pi : ℂ) * I * (((2 * Real.pi / 3 * Y : ℝ) : ℂ) - 1) := by
  let G : ℂ → ℂ := fun s ↦ voronoiCompletedFactor s * (Y : ℂ) ^ s
  have hGd : DifferentiableOn ℂ G {s : ℂ | -1 / 2 < s.re} := fun s hs ↦
    ((differentiableAt_voronoiCompletedFactor hs).mul (by
      rw [funext fun z : ℂ ↦ show (Y : ℂ) ^ z = Complex.exp ((Real.log Y : ℂ) * z) by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
          ← Complex.ofReal_log hY.le]]
      exact ((differentiableAt_const _).mul differentiableAt_id).cexp)).differentiableWithinAt
  have hd1 := (Complex.differentiableOn_dslope ((isOpen_lt continuous_const
    Complex.continuous_re).mem_nhds (by simp; norm_num : (1 : ℂ) ∈ _))).mpr hGd
  have hd0 := (Complex.differentiableOn_dslope ((isOpen_lt continuous_const
    Complex.continuous_re).mem_nhds (by simp; norm_num : (0 : ℂ) ∈ _))).mpr hGd
  let F_reg : ℂ → ℂ := fun s ↦ dslope G 1 s - dslope G 0 s
  have hrect0 : RiemannZeta.rectInt F_reg (-δ) (1 + δ) (-T) T = 0 :=
    RiemannZeta.rectInt_eq_zero_of_diff (by linarith) (by linarith)
      ((hd1.sub hd0).mono fun z hz ↦ show -1 / 2 < z.re by linarith [hz.1.1])
  let S : Set ℂ := Set.uIcc (-δ) (1 + δ) ×ℂ {-T, T} ∪ {-δ, 1 + δ} ×ℂ Set.uIcc (-T) T
  have hS_ne : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1 ∧ -1 / 2 < z.re := fun z hz ↦ by
    simp only [S, mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff,
      uIcc_of_le (by linarith : -δ ≤ 1 + δ), uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hz
    rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, _⟩ <;>
      refine ⟨fun h ↦ by simp [h] at *; linarith, fun h ↦ by simp [h] at *; linarith, ?_⟩ <;>
      first | linarith [hre.1] | linarith
  let P : ℂ → ℂ := fun s ↦ (-G 1) * (s - 1)⁻¹ + G 0 * (s - 0)⁻¹
  have hpt : ∀ z ∈ S, F_reg z = voronoiMellinIntegrand Y z + P z := fun z hz ↦ by
    obtain ⟨hz0, hz1, _⟩ := hS_ne z hz; dsimp only [F_reg, P, G]
    rw [dslope_of_ne _ hz1, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      show voronoiCompletedFactor z * (Y : ℂ) ^ z = z * (z - 1) * voronoiMellinIntegrand Y z by
        dsimp only [voronoiMellinIntegrand]; rw [voronoiCompletedFactor_eq_of_ne hz0 hz1]; ring]
    field_simp [sub_ne_zero.mpr hz1, sub_ne_zero.mpr hz0, hz0]; ring
  have hC : ∀ a : ℝ, -δ < a → a < 1 + δ → ContinuousOn (fun z : ℂ ↦ (z - (a : ℂ))⁻¹) S :=
    fun a ha0 ha1 ↦ RiemannZeta.continuousOn_rectEdges_inv_sub
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hC1 : ContinuousOn (fun z : ℂ ↦ (z - 1)⁻¹) S := by
    simpa using hC 1 (by linarith) (by linarith)
  have hC0 : ContinuousOn (fun z : ℂ ↦ (z - 0)⁻¹) S := by
    simpa using hC 0 (by linarith) (by linarith)
  have hP_c : ContinuousOn P S := (hC1.const_mul (-G 1)).add (hC0.const_mul (G 0))
  have hI_c : ContinuousOn (voronoiMellinIntegrand Y) S :=
    (((hd1.sub hd0).continuousOn.mono fun z hz ↦ (hS_ne z hz).2.2).sub hP_c).congr fun z hz ↦ by
      change voronoiMellinIntegrand Y z = F_reg z - P z; rw [hpt z hz, add_sub_cancel_right]
  have hrect_s : RiemannZeta.rectInt (fun z ↦ voronoiMellinIntegrand Y z + P z)
      (-δ) (1 + δ) (-T) T = 0 := hrect0 ▸ RiemannZeta.rectInt_congr
    (fun x hx ↦ (hpt _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)).symm)
    (fun x hx ↦ (hpt _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)).symm)
    (fun y hy ↦ (hpt _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)).symm)
    (fun y hy ↦ (hpt _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)).symm)
  have hrect_P : RiemannZeta.rectInt P (-δ) (1 + δ) (-T) T =
      2 * (Real.pi : ℂ) * I * (-G 1 + G 0) := by
    dsimp only [P]
    rw [RiemannZeta.rectInt_add_continuous (hC1.const_mul (-G 1)) (hC0.const_mul (G 0)),
      RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_const_mul,
      RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith),
      RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith)]
    ring
  rw [RiemannZeta.rectInt_add_continuous hI_c hP_c, hrect_P,
    show G 0 = 1 by dsimp only [G, voronoiCompletedFactor]; rw [Function.update_of_ne
      (by norm_num : (0 : ℂ) ≠ 1), circleZeta_zero]; simp [div_self
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < (3 / 2 : ℂ).re))],
    show G 1 = ((2 * Real.pi / 3 * Y : ℝ) : ℂ) by
      dsimp only [G, voronoiCompletedFactor]
      rw [Function.update_self, Complex.Gamma_add_one (1 : ℂ) one_ne_zero, Complex.Gamma_one,
        mul_one, add_comm (1 : ℂ) (3 / 2), Complex.Gamma_add_one (3 / 2 : ℂ) (by norm_num),
        Complex.cpow_one]
      field_simp [Complex.Gamma_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < (3 / 2 : ℂ).re)]
      push_cast; ring] at hrect_s
  linear_combination hrect_s

/-! ### 4. Functional Equation and Bessel Contour Series (`eq:2.9`–`eq:2.10`) -/

private lemma voronoiMellinIntegrand_eq_tsum_besselMellinKernel {Y δ : ℝ}
    (hY : 0 < Y) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {s : ℂ} (hs_re : s.re = -δ) :
    voronoiMellinIntegrand Y s = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∑' m : ℕ, ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
          besselMellinKernel (3 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; congr 1; ring
  have hpi_pow : (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (3 / 2 : ℂ) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) ^ s := by
    rw [hG32, sub_eq_add_neg, Complex.cpow_add _ _ hpi, Complex.cpow_neg_one, ← div_eq_mul_inv,
      ← show ((Real.pi ^ 2 : ℝ) : ℂ) ^ s = (Real.pi : ℂ) ^ (2 * s) by
        rw [show ((Real.pi ^ 2 : ℝ) : ℂ) = (Real.pi : ℂ) * (Real.pi : ℂ) by push_cast; ring,
          Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le Real.pi_pos.le,
          ← Complex.cpow_add _ _ hpi, two_mul],
      ← show ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) / (Real.pi : ℂ) =
          ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) by
        rw [← Complex.ofReal_div]; congr 1
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
        linarith [Real.mul_self_sqrt Real.pi_pos.le]]
    ring
  have hrew : voronoiMellinIntegrand Y s = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        (circleZeta (1 - s) * (Complex.Gamma (1 - s) / Complex.Gamma (s + 3 / 2) *
          (((Real.pi ^ 2 : ℝ) : ℂ) ^ s * (Y : ℂ) ^ s))) := by
    rw [show voronoiMellinIntegrand Y s = (Complex.Gamma s * circleZeta s) *
        Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2) * (Y : ℂ) ^ s by
      dsimp only [voronoiMellinIntegrand]; ring,
      gamma_mul_circleZeta_of_re_eq_neg hδ hδ8 hs_re,
      show (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (1 - s) * circleZeta (1 - s) *
        Complex.Gamma (3 / 2 : ℂ) / Complex.Gamma (s + 3 / 2) * (Y : ℂ) ^ s =
        ((Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (3 / 2 : ℂ)) * (circleZeta (1 - s) *
          (Complex.Gamma (1 - s) / Complex.Gamma (s + 3 / 2) * (Y : ℂ) ^ s)) by ring, hpi_pow]
    ring
  rw [hrew, circleZeta_eq_LSeries (s := 1 - s) (by simp [hs_re]; linarith), ← tsum_mul_right]
  congr 1; refine tsum_congr fun m ↦ ?_
  have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [besselMellinKernel_def, show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num,
    show ((m + 1 : ℕ) : ℂ) ^ (-(1 - s)) = ((m + 1 : ℕ) : ℂ) ^ s / ((m + 1 : ℕ) : ℂ) by
      rw [show -(1 - s) = s + (-1 : ℂ) by ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), Complex.cpow_neg_one,
        div_eq_mul_inv],
    ← show ((Real.pi ^ 2 : ℝ) : ℂ) ^ s * ((m + 1 : ℕ) : ℂ) ^ s * (Y : ℂ) ^ s =
        ((Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y : ℝ) : ℂ) ^ s by
      rw [← Complex.ofReal_natCast (m + 1),
        ← Complex.mul_cpow_ofReal_nonneg (sq_nonneg Real.pi) hm0.le, ← Complex.ofReal_mul,
        ← Complex.mul_cpow_ofReal_nonneg (by positivity) hY.le, ← Complex.ofReal_mul]]
  ring

private lemma contourIntegral_neg_delta_eq_tsum_besselContourIntegral {Y δ T : ℝ}
    (hY : 0 < Y) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hT : 0 ≤ T) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y ((-δ : ℂ) + (t : ℂ) * I)) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∑' m : ℕ, ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
          besselContourIntegral (3 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) (-δ) T := by
  let S : Set ℝ := Set.Ioc (-T) T
  let F : ℕ → ℝ → ℂ := fun m t ↦ ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
    (besselMellinKernel (3 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) ((-δ : ℂ) + (t : ℂ) * I) * I)
  let q : ℝ → ℂ := fun t ↦
    Complex.Gamma (1 - ((-δ : ℂ) + (t : ℂ) * I)) /
      Complex.Gamma (((-δ : ℂ) + (t : ℂ) * I) + ((3 / 2 : ℝ) : ℂ))
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun t ↦ by
    set z : ℂ := (-δ : ℂ) + (t : ℂ) * I
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (1 - s)) z :=
      (Complex.differentiableAt_Gamma (1 - z) fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp [z] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).comp z
          ((differentiableAt_const 1).sub differentiableAt_id)
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + ((3 / 2 : ℝ) : ℂ))) z :=
      (Complex.differentiableAt_Gamma (z + ((3 / 2 : ℝ) : ℂ)) fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp [z] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (differentiableAt_id.add_const _)
    exact (h1.div h2 (Complex.Gamma_ne_zero_of_re_pos (by simp [z]; linarith))).continuousAt.comp
      (g := fun s ↦ Complex.Gamma (1 - s) / Complex.Gamma (s + ((3 / 2 : ℝ) : ℂ)))
      (f := fun x : ℝ ↦ (-δ : ℂ) + (x : ℂ) * I) (by fun_prop)
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict S) := fun m ↦ by
    have hu : 0 < Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y := by positivity
    have hcont : Continuous (F m) := by
      rw [show F m = fun t : ℝ ↦ ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
          (q t * Complex.exp ((Real.log (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) : ℂ) *
            ((-δ : ℂ) + (t : ℂ) * I)) * I) from funext fun t ↦ by
        dsimp only [F, q]; rw [besselMellinKernel_def, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]]
      exact continuous_const.mul ((hq_cont.mul (by fun_prop)).mul continuous_const)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_norm : ∀ m : ℕ, ∀ t : ℝ, ‖F m t‖ = ((sumTwoSquares (m + 1) : ℝ) /
      ((m + 1 : ℕ) : ℝ) ^ (1 + δ)) * ((Real.pi ^ 2 * Y) ^ (-δ) * ‖q t‖) := fun m t ↦ by
    have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hu0 : 0 < Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y := by positivity
    dsimp only [F]
    rw [besselMellinKernel_def, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    change ((sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
      (‖q t‖ * (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) ^ ((-δ : ℂ) + (t : ℂ) * I).re) = _
    simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    rw [show (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) ^ (-δ) =
        (Real.pi ^ 2 * Y) ^ (-δ) * (((m + 1 : ℕ) : ℝ) ^ δ)⁻¹ by
      rw [show Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y = (Real.pi ^ 2 * Y) * ((m + 1 : ℕ) : ℝ) by ring,
        Real.mul_rpow (by positivity) hm0.le, Real.rpow_neg hm0.le],
      ← show ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ δ = ((m + 1 : ℕ) : ℝ) ^ (1 + δ) by
        nth_rw 1 [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add hm0]]
    field_simp [hm0.ne']
  have hF_sum : Summable fun m : ℕ ↦ ∫ t in S, ‖F m t‖ :=
    ((summable_sumTwoSquares_div_rpow (by linarith : 1 < 1 + δ)).mul_right
      ((Real.pi ^ 2 * Y) ^ (-δ) * ∫ t in S, ‖q t‖)).congr fun m ↦ by
      simp_rw [hF_norm m]; rw [integral_const_mul, integral_const_mul]
  have hI_eq : I * (∫ t in (-T)..T, voronoiMellinIntegrand Y ((-δ : ℂ) + (t : ℂ) * I)) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ∫ t in S, ∑' m : ℕ, F m t := by
    rw [mul_comm I, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [voronoiMellinIntegrand_eq_tsum_besselMellinKernel hY hδ hδ8 (by simp),
      mul_assoc, ← tsum_mul_right]
    exact congrArg _ (tsum_congr fun m ↦ by dsimp only [F]; ring)
  rw [hI_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    mul_left_comm, ← tsum_mul_left]
  congr 1; refine tsum_congr fun m ↦ ?_
  dsimp only [F, S]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    besselContourIntegral_def, Complex.ofReal_neg,
    show (2 * (Real.pi : ℂ) * I)⁻¹ = (2 * Real.pi * I)⁻¹ by rfl]
  ring

/-! ### 5. Tail Estimate (`eq:2.15`), Cosine Main Sum (`eq:2.25`), and Proof of Lemma 1 -/

private lemma abs_circleWeightedError_le_linear {Y : ℝ} (hY : 1 ≤ Y) :
    |circleWeightedError Y| ≤ 12 * Y := by
  have hY0 : 0 < Y := by linarith
  have hsub : ∀ m ∈ Finset.Icc 0 ⌊Y⌋₊, 0 ≤ 1 - (m : ℝ) / Y := fun m hm ↦ sub_nonneg.mpr
    ((div_le_one hY0).mpr ((Nat.le_floor_iff hY0.le).mp (Finset.mem_Icc.mp hm).2))
  have hnn : 0 ≤ ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
      (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hsub m hm) _)
  have hle : ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
      (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) ≤ 9 * Y :=
    (Finset.sum_le_sum fun m hm ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.rpow_le_one
      (hsub m hm) (by linarith [div_nonneg (Nat.cast_nonneg m) hY0.le]) (by norm_num))).trans
      (sum_sumTwoSquares_le hY)
  rw [circleWeightedError_def, abs_le]
  exact ⟨by nlinarith [Real.pi_le_four, Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma voronoi_T_bounds {c₁ c₂ Y M : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hY : 0 < Y)
    (hc₁M : c₁ * Y ≤ M) (hMc₂ : M ≤ c₂ * Y) :
    Real.pi * Real.sqrt c₁ * Y ≤ Real.pi * Real.sqrt (M * Y) ∧
      Real.pi * Real.sqrt (M * Y) ≤ Real.pi * Real.sqrt c₂ * Y := by
  have hsq : ∀ c : ℝ, 0 < c → Real.sqrt c * Y = Real.sqrt (c * (Y * Y)) := fun c hc ↦ by
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul_self hY.le]
  refine ⟨?_, ?_⟩ <;> [rw [mul_assoc, hsq c₁ hc₁]; rw [mul_assoc, hsq c₂ hc₂]] <;>
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) Real.pi_pos.le

private lemma voronoi_LM_bound {ε c₁ c₂ Y M : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hY : 4 ≤ Y) (hc₁M : c₁ * Y ≤ M) (hMc₂ : M ≤ c₂ * Y) :
    Real.pi * Real.sqrt (M * Y) / M + Real.log (2 * M) ≤
      ((Real.pi * Real.sqrt c₂ / c₁ + Real.log (max 1 (2 * c₂)) + 1) * (ε / 2)⁻¹) *
        Y ^ (ε / 2) := by
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := (mul_pos hc₁ hY0).trans_le hc₁M
  have hTM : Real.pi * Real.sqrt (M * Y) / M ≤ Real.pi * Real.sqrt c₂ / c₁ :=
    (div_le_div_iff₀ hM0 hc₁).mpr <| by
      nlinarith [mul_le_mul_of_nonneg_right (voronoi_T_bounds hc₁ hc₂ hY0 hc₁M hMc₂).2 hc₁.le,
        mul_le_mul_of_nonneg_left hc₁M (by positivity : 0 ≤ Real.pi * Real.sqrt c₂)]
  have hlog1 : 1 ≤ Real.log Y := by
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ Y)
  have hlog2M : Real.log (2 * M) ≤ (Real.log (max 1 (2 * c₂)) + 1) * Real.log Y := by
    have h2 := (Real.log_le_log (by positivity) ((by linarith : 2 * M ≤ 2 * c₂ * Y).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) hY0.le))).trans_eq
      (Real.log_mul (by positivity) hY0.ne')
    nlinarith [le_mul_of_one_le_right (Real.log_nonneg (le_max_left 1 (2 * c₂))) hlog1]
  have h_pow : Real.log Y ≤ (ε / 2)⁻¹ * Y ^ (ε / 2) := log_le_inv_mul_rpow hY0 (half_pos hε)
  refine (add_le_add (hTM.trans (le_mul_of_one_le_right (by positivity) (hlog1.trans h_pow)))
    (hlog2M.trans (mul_le_mul_of_nonneg_left h_pow
      (add_nonneg (Real.log_nonneg (le_max_left _ _)) zero_le_one)))).trans_eq (by ring)

private lemma voronoi_horiz_edges_bound {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∀ {Y T δ : ℝ}, 1 ≤ Y → 2 ≤ T → 0 < δ → δ ≤ 1 / 8 →
      Y ^ δ = Real.exp 1 → δ⁻¹ = Real.log Y →
      Real.pi * Real.sqrt c₁ * Y ≤ T → T ≤ Real.pi * Real.sqrt c₂ * Y →
      ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + (T : ℂ) * I)))‖ ≤
        C * Y ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C_pl, hC_pl, hpl⟩ := exists_norm_voronoiMellinIntegrand_horiz_le
  let κ₁ : ℝ := Real.pi * Real.sqrt c₁; let κ₂ : ℝ := Real.pi * Real.sqrt c₂
  let A_yt : ℝ := (max 1 (max κ₁⁻¹ κ₂)) ^ (9 / 8 : ℝ)
  let A_tδ : ℝ := max 1 (κ₂ ^ (1 / 8 : ℝ)) * Real.exp 1
  have hκ₁ : 0 < κ₁ := by positivity
  have hA_tδ : 0 < A_tδ := by dsimp only [A_tδ]; positivity
  refine ⟨Real.pi⁻¹ * (5 / 4) * C_pl * A_tδ * κ₁ ^ (-(1 / 2 : ℝ)) * A_yt * ε⁻¹,
    by positivity, fun {Y T δ} hY hT_ge2 hδ_pos hδ8 hYδ hδ_inv hT_lo hT_hi ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hpt : ∀ t₀ : ℝ, |t₀| = T →
      ‖∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
        (5 / 4) * (C_pl * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * A_yt) := fun t₀ ht₀ ↦ by
    have hseg : ∀ x ∈ uIoc (-δ) (1 + δ), ‖voronoiMellinIntegrand Y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
        C_pl * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * A_yt := fun x hx ↦ by
      rw [uIoc_of_le (by linarith : -δ ≤ 1 + δ)] at hx
      have hYT : (Y / T) ^ x ≤ A_yt := by
        have hB1 : (1 : ℝ) ≤ max 1 (max κ₁⁻¹ κ₂) := le_max_left _ _
        rcases le_total 0 x with hx0 | hx0
        · exact (Real.rpow_le_rpow (by positivity) (((div_le_iff₀ hT0).mpr <|
            (by field_simp [hκ₁.ne'] : Y = κ₁⁻¹ * (κ₁ * Y)).trans_le
              (mul_le_mul_of_nonneg_left hT_lo (by positivity))).trans
              ((le_max_left _ _).trans (le_max_right _ _))) hx0).trans
            (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith [hx.2]))
        · rw [← neg_neg x, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          exact (Real.rpow_le_rpow (by positivity) (((div_le_iff₀ hY0).mpr hT_hi).trans
            ((le_max_right _ _).trans (le_max_right _ _))) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith [hx.1]))
      exact (hpl hY0 hT_ge2 hδ_pos hδ8 hx.1.le hx.2 ht₀).trans (by gcongr)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hseg
    rw [abs_of_nonneg (by linarith : 0 ≤ (1 + δ) - (-δ))] at hle
    exact hle.trans (by nlinarith [show 0 ≤ C_pl * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * A_yt by positivity])
  have hTδ : T ^ (δ - 1 / 2 : ℝ) ≤ A_tδ * κ₁ ^ (-(1 / 2 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) := by
    have hT_δ : T ^ δ ≤ A_tδ := (Real.rpow_le_rpow hT0.le hT_hi hδ_pos.le).trans_eq
      (by rw [Real.mul_rpow (by positivity) hY0.le, hYδ]) |>.trans (mul_le_mul_of_nonneg_right
        (by rcases le_or_gt 1 κ₂ with h1 | h1
            · exact (Real.rpow_le_rpow_of_exponent_le h1 hδ8).trans (le_max_right _ _)
            · exact (Real.rpow_le_one (by positivity) h1.le hδ_pos.le).trans (le_max_left _ _))
        (Real.exp_pos 1).le)
    rw [show (δ - 1 / 2 : ℝ) = δ + -(1 / 2 : ℝ) by ring, Real.rpow_add hT0]
    exact (mul_le_mul hT_δ
      ((Real.rpow_le_rpow_of_nonpos (by positivity) hT_lo (by norm_num)).trans_eq
        (Real.mul_rpow hκ₁.le hY0.le)) (by positivity) hA_tδ.le).trans_eq (by ring)
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hsub := (norm_sub_le
    (∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
    (∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + (T : ℂ) * I))).trans
    (add_le_add (hpt (-T) (by rw [abs_neg, abs_of_pos hT0])) (hpt T (abs_of_pos hT0)))
  refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_
  rw [show (2 * Real.pi)⁻¹ * (5 / 4 * (C_pl * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * A_yt) +
      5 / 4 * (C_pl * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) * A_yt)) =
    Real.pi⁻¹ * (5 / 4) * C_pl * A_yt * δ⁻¹ * T ^ (δ - 1 / 2 : ℝ) by
      field_simp [Real.pi_ne_zero]; ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hδ_inv ▸ log_le_inv_mul_rpow hY0 hε)
    (by positivity)) hTδ (by positivity) (by positivity)).trans_eq ?_
  rw [show Real.pi⁻¹ * (5 / 4) * C_pl * A_yt * (ε⁻¹ * Y ^ ε) *
    (A_tδ * κ₁ ^ (-(1 / 2 : ℝ)) * Y ^ (-(1 / 2 : ℝ))) =
    Real.pi⁻¹ * (5 / 4) * C_pl * A_tδ * κ₁ ^ (-(1 / 2 : ℝ)) * A_yt * ε⁻¹ *
      (Y ^ (-(1 / 2 : ℝ)) * Y ^ ε) by ring, ← Real.rpow_add hY0]

private noncomputable def besselTerm (Y δ T : ℝ) (m : ℕ) : ℂ :=
  ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
    besselContourIntegral (3 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) (-δ) T

private lemma voronoi_bessel_tail_bound {ε c₁ c₂ : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∀ {Y M δ : ℝ}, 4 ≤ Y → 1 ≤ M → c₁ * Y ≤ M → M ≤ c₂ * Y →
      0 < δ → δ ≤ 1 / 8 → δ⁻¹ = Real.log Y →
      M ^ δ ≤ Real.exp (1 + max 0 (Real.log c₂) / Real.log 4) →
      (Summable fun m : ℕ ↦
        if ¬ m < ⌊M⌋₊ then besselTerm Y δ (Real.pi * Real.sqrt (M * Y)) m else 0) ∧
      (Summable fun m : ℕ ↦
        if m < ⌊M⌋₊ then besselTerm Y δ (Real.pi * Real.sqrt (M * Y)) m else 0) ∧
      ‖((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
          ∑' m : ℕ, (if ¬ m < ⌊M⌋₊ then besselTerm Y δ (Real.pi * Real.sqrt (M * Y)) m else 0)‖ ≤
        C * Y ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C_gt, hC_gt, hgt_bd⟩ := norm_besselContourIntegral_gt hc₁ (Real.exp_pos _)
  obtain ⟨C_tm, hC_tm, htm_bd⟩ := exists_tsum_tail_sumTwoSquares_minInvLog_le (half_pos hε)
  obtain ⟨C_dir, hC_dir, hdir_bd⟩ := exists_sum_sumTwoSquares_div_rpow_le_inv_sub
  let L_M : ℝ := (Real.pi * Real.sqrt c₂ / c₁ + Real.log (max 1 (2 * c₂)) + 1) * (ε / 2)⁻¹
  have hL_pos : 0 < L_M := by
    have := Real.log_nonneg (le_max_left (1 : ℝ) (2 * c₂)); dsimp only [L_M]; positivity
  refine ⟨(2 * Real.sqrt Real.pi)⁻¹ * C_gt * (C_tm * c₁ ^ (ε / 2 - 1 / 4 : ℝ) * L_M + C_dir * ε⁻¹),
    by positivity, fun {Y M δ} hY4 hM1 hc₁M hMc₂ hδ hδ8 hδ_inv hM_δ ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  set T : ℝ := Real.pi * Real.sqrt (M * Y)
  have hT_ge1 : 1 ≤ T := by
    have : 2 ≤ Real.sqrt (M * Y) :=
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith))
    dsimp only [T]; nlinarith [Real.two_le_pi]
  have hT0 : 0 < T := by linarith
  have htm_res := htm_bd hT_ge1 hM1
  have hdir_res := hdir_bd (1 + δ) (by linarith) (by linarith)
  let maj : ℕ → ℝ := fun m ↦
    C_gt * (Y ^ (-(1 / 4 : ℝ)) * (if M < ((m + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
          (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0) +
      Y ^ (-(1 / 2 : ℝ)) * ((sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ)))
  have hmaj_sum : Summable maj := ((htm_res.1.mul_left _).add (hdir_res.1.mul_left _)).mul_left C_gt
  have hpt : ∀ m : ℕ, ‖if ¬ m < ⌊M⌋₊ then besselTerm Y δ T m else 0‖ ≤ maj m := fun m ↦ by
    by_cases hm : m < ⌊M⌋₊
    · simp only [hm, not_true_eq_false, ↓reduceIte, norm_zero]
      refine mul_nonneg hC_gt.le (add_nonneg (mul_nonneg (by positivity) ?_) (by positivity))
      split_ifs <;> [exact mul_nonneg (by positivity)
        (by linarith [clippedInvLog_nonneg hT0.le (((m + 1 : ℕ) : ℝ) / M)]); exact le_rfl]
    · simp only [hm, not_false_eq_true, ↓reduceIte]
      have hm_gt : M < ((m + 1 : ℕ) : ℝ) :=
        Nat.lt_of_floor_lt (Nat.lt_succ_of_le (Nat.le_of_not_lt hm))
      have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hjb := hgt_bd hY4 hM1 hc₁M hδ hδ8 hM_δ hm_gt
      dsimp only at hjb; rw [clippedInvLog_eq_min_of_gt (by linarith : 0 < M) hm_gt] at hjb
      dsimp only [besselTerm, maj]; simp only [hm_gt, ↓reduceIte]
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hjb (by positivity)).trans_eq ?_
      rw [show (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * (C_gt *
          ((((m + 1 : ℕ) : ℝ) * Y) ^ (-(1 / 4 : ℝ)) *
            (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) +
            Y ^ (-(1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-δ))) = C_gt * ((sumTwoSquares (m + 1) : ℝ) *
          ((((m + 1 : ℕ) : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) * Y) ^ (-(1 / 4 : ℝ))) *
          (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) + Y ^ (-(1 / 2 : ℝ)) *
          (sumTwoSquares (m + 1) : ℝ) * ((((m + 1 : ℕ) : ℝ))⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (-δ)))
          by ring,
        show (((m + 1 : ℕ) : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) * Y) ^ (-(1 / 4 : ℝ)) =
          Y ^ (-(1 / 4 : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) by
          rw [Real.mul_rpow hm0.le hY0.le, ← Real.rpow_neg_one ((m + 1 : ℕ) : ℝ), ← mul_assoc,
            mul_comm (((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ)), ← Real.rpow_add hm0,
            show -(1 / 4 : ℝ) + -1 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hm0.le, div_eq_mul_inv]
          ring,
        show (((m + 1 : ℕ) : ℝ))⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (-δ) =
          (((m + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹ by
          rw [← Real.rpow_neg_one ((m + 1 : ℕ) : ℝ), ← Real.rpow_add hm0, ← Real.rpow_neg hm0.le]
          congr 2; ring]
      ring
  have htail_sum := Summable.of_norm_bounded hmaj_sum hpt
  refine ⟨htail_sum, summable_of_ne_finset_zero (s := Finset.range ⌊M⌋₊) fun m hm ↦ by
    rw [Finset.mem_range] at hm; simp [hm], ?_⟩
  have hmaj_tsum : (∑' m : ℕ, maj m) ≤
      C_gt * (C_tm * c₁ ^ (ε / 2 - 1 / 4 : ℝ) * L_M + C_dir * ε⁻¹) * Y ^ (-(1 / 2 : ℝ) + ε) := by
    dsimp only [maj]
    rw [tsum_mul_left, (htm_res.1.mul_left _).tsum_add (hdir_res.1.mul_left _),
      tsum_mul_left, tsum_mul_left]
    have h1 :
        Y ^ (-(1 / 4 : ℝ)) *
            ∑' m : ℕ, (if M < ((m + 1 : ℕ) : ℝ) then
              (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) *
                (1 + clippedInvLog T (((m + 1 : ℕ) : ℝ) / M)) else 0) ≤
          C_tm * c₁ ^ (ε / 2 - 1 / 4 : ℝ) * L_M * Y ^ (-(1 / 2 : ℝ) + ε) := by
      have hM_pow : M ^ (ε / 2 - 1 / 4 : ℝ) ≤ c₁ ^ (ε / 2 - 1 / 4 : ℝ) * Y ^ (ε / 2 - 1 / 4 : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hc₁M (by linarith)).trans_eq
          (Real.mul_rpow hc₁.le hY0.le)
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hM_pow hC_tm.le)
        (voronoi_LM_bound hε hc₁ hc₂ hY4 hc₁M hMc₂)
        (add_nonneg (div_nonneg hT0.le (by linarith)) (Real.log_nonneg (by linarith)))
        (by positivity)
      refine (mul_le_mul_of_nonneg_left (htm_res.2.trans hprod) (by positivity)).trans_eq ?_
      have hY_sum :
          Y ^ (-(1 / 4 : ℝ)) * Y ^ (ε / 2 - 1 / 4 : ℝ) * Y ^ (ε / 2) = Y ^ (-(1 / 2 : ℝ) + ε) := by
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; congr 1; ring
      calc Y ^ (-(1 / 4 : ℝ)) * (C_tm * (c₁ ^ (ε / 2 - 1 / 4 : ℝ) * Y ^ (ε / 2 - 1 / 4 : ℝ)) *
            ((Real.pi * Real.sqrt c₂ / c₁ + Real.log (max 1 (2 * c₂)) + 1) * (ε / 2)⁻¹ *
              Y ^ (ε / 2)))
          = C_tm * c₁ ^ (ε / 2 - 1 / 4 : ℝ) * L_M *
              (Y ^ (-(1 / 4 : ℝ)) * Y ^ (ε / 2 - 1 / 4 : ℝ) * Y ^ (ε / 2)) := by
            dsimp only [L_M]; ring
        _ = C_tm * c₁ ^ (ε / 2 - 1 / 4 : ℝ) * L_M * Y ^ (-(1 / 2 : ℝ) + ε) := by
            rw [hY_sum]
    have hd := hdir_res.2; rw [show (1 + δ) - 1 = δ by ring, div_eq_mul_inv, hδ_inv] at hd
    have h2 :
        Y ^ (-(1 / 2 : ℝ)) * ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + δ) ≤
          C_dir * ε⁻¹ * Y ^ (-(1 / 2 : ℝ) + ε) := by
      refine (mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left (log_le_inv_mul_rpow hY0 hε) hC_dir.le))
        (by positivity)).trans_eq ?_
      rw [Real.rpow_add hY0]; ring
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_gt.le).trans_eq (by ring)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt Real.pi)), one_div]
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm htail_sum.norm).trans
    ((htail_sum.norm.tsum_le_tsum hpt hmaj_sum).trans hmaj_tsum)) (by positivity)).trans_eq
    (by ring)

private lemma voronoi_bessel_cosine_bound {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∀ {Y M δ : ℝ}, 4 ≤ Y → 1 ≤ M → c₁ * Y ≤ M → M ≤ c₂ * Y →
      0 < δ → δ ≤ 1 / 8 → M ^ δ ≤ Real.exp (1 + max 0 (Real.log c₂) / Real.log 4) →
      ‖((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * (∑ k ∈ Finset.Icc 1 ⌊M⌋₊,
          ((sumTwoSquares k : ℂ) / (k : ℂ)) * besselContourIntegral (3 / 2)
            (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) (Real.pi * Real.sqrt (M * Y))) +
        (((1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) *
          Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y)) : ℝ) : ℂ)‖ ≤
        C * Y ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C_le, hC_le, hle_bd⟩ := norm_besselContourIntegral_sub_cos_le hc₁ (Real.exp_pos _)
  obtain ⟨C_sm, hC_sm, hsm_bd⟩ := exists_sum_sumTwoSquares_minInvLog_le (half_pos hε)
  let L_M : ℝ := (Real.pi * Real.sqrt c₂ / c₁ + Real.log (max 1 (2 * c₂)) + 1) * (ε / 2)⁻¹
  have hL_pos : 0 < L_M := by
    have := Real.log_nonneg (le_max_left (1 : ℝ) (2 * c₂)); dsimp only [L_M]; positivity
  refine ⟨(2 * Real.sqrt Real.pi)⁻¹ * C_le * C_sm * c₂ ^ (ε / 2) * L_M,
    by positivity, fun {Y M δ} hY4 hM1 hc₁M hMc₂ hδ hδ8 hM_δ ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  set T : ℝ := Real.pi * Real.sqrt (M * Y)
  have hT1 : 1 ≤ T := by
    have : 2 ≤ Real.sqrt (M * Y) :=
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith))
    dsimp only [T]; nlinarith [Real.two_le_pi]
  have hrew : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * (∑ k ∈ Finset.Icc 1 ⌊M⌋₊,
        ((sumTwoSquares k : ℂ) / (k : ℂ)) *
          besselContourIntegral (3 / 2) (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) T) +
      (((1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) *
        Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y)) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊M⌋₊,
        ((sumTwoSquares k : ℂ) / (k : ℂ)) *
          (besselContourIntegral (3 / 2) (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) T -
            (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
              Complex.cos (2 * Real.pi * Real.sqrt ((k : ℝ) * Y)))) := by
    rw [Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff : (1 / (2 * (Real.sqrt Real.pi : ℂ))) * (Real.sqrt Real.pi : ℂ)⁻¹ =
        1 / (2 * (Real.pi : ℂ)) := by
      rw [one_div, one_div, ← mul_inv, mul_assoc,
        show (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]]
    rw [show (Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) by
        rw [show (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow],
      show Complex.cos (2 * Real.pi * Real.sqrt ((k : ℝ) * Y)) =
          ((Real.cos (2 * Real.pi * Real.sqrt ((k : ℝ) * Y)) : ℝ) : ℂ) by
        rw [show (2 : ℂ) * (Real.pi : ℂ) * (Real.sqrt ((k : ℝ) * Y) : ℂ) =
          ((2 * Real.pi * Real.sqrt ((k : ℝ) * Y) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos]]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_inv]
    linear_combination -((sumTwoSquares k : ℂ) / (k : ℂ) *
      (Real.cos (2 * Real.pi * Real.sqrt ((k : ℝ) * Y)) : ℂ)) * hcoeff
  rw [show ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * (∑ k ∈ Finset.Icc 1 ⌊M⌋₊,
      ((sumTwoSquares k : ℂ) / (k : ℂ)) * besselContourIntegral (3 / 2)
        (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) (Real.pi * Real.sqrt (M * Y))) + _ = _ from hrew,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  have hsum_err :
      ‖∑ k ∈ Finset.Icc 1 ⌊M⌋₊, ((sumTwoSquares k : ℂ) / (k : ℂ)) *
          (besselContourIntegral (3 / 2) (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) T -
            (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
              Complex.cos (2 * Real.pi * Real.sqrt ((k : ℝ) * Y))))‖ ≤
        C_le * Y ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 ⌊M⌋₊,
            (sumTwoSquares k : ℝ) / (k : ℝ) * (1 + clippedInvLog T ((k : ℝ) / M)) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkM : (k : ℝ) ≤ M := (Nat.le_floor_iff hM0.le).mp (Finset.mem_Icc.mp hk).2
    have hjb := hle_bd hY4 hM1 hc₁M hδ hδ8 hM_δ hk1 hkM
    dsimp only at hjb; rw [clippedInvLog_eq_ite_of_le (by linarith) hkM] at hjb
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hjb (by positivity)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (hsum_err.trans (mul_le_mul_of_nonneg_left
    (hsm_bd hT1 hM1) (by positivity))) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hM0.le hMc₂ (by linarith)).trans_eq
      (Real.mul_rpow hc₂.le hY0.le)) hC_sm.le)
    (voronoi_LM_bound hε hc₁ hc₂ hY4 hc₁M hMc₂)
    (add_nonneg (div_nonneg (by positivity) hM0.le) (Real.log_nonneg (by linarith)))
    (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [show (2 * Real.sqrt Real.pi)⁻¹ * (C_le * Y ^ (-(1 / 2 : ℝ)) *
    (C_sm * (c₂ ^ (ε / 2) * Y ^ (ε / 2)) * (L_M * Y ^ (ε / 2)))) =
    ((2 * Real.sqrt Real.pi)⁻¹ * C_le * C_sm * c₂ ^ (ε / 2) * L_M) *
      (Y ^ (-(1 / 2 : ℝ)) * Y ^ (ε / 2) * Y ^ (ε / 2)) by dsimp only [L_M]; ring,
    ← Real.rpow_add hY0, ← Real.rpow_add hY0]; congr 2; ring

private lemma exists_voronoi_large_Y_bound {ε c₁ c₂ : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ {Y M : ℝ}, max (Real.exp 8) (4 / c₁) ≤ Y → c₁ * Y ≤ M → M ≤ c₂ * Y →
      |circleWeightedError Y + (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
          (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))| ≤
        C * Y ^ (-(1 / 2 : ℝ) + ε) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨C_tr, hC_tr, htrunc⟩ := exists_voronoi_mellin_trunc_error hε
  obtain ⟨C₂, hC₂, hhoriz⟩ := voronoi_horiz_edges_bound hε hc₁ hc₂
  obtain ⟨C₃, hC₃, hgt_tail⟩ := voronoi_bessel_tail_bound hε hε8 hc₁ hc₂
  obtain ⟨C₄, hC₄, hle_cos⟩ := voronoi_bessel_cosine_bound hε hc₁ hc₂
  let κ₁ : ℝ := Real.pi * Real.sqrt c₁; let κ₂ : ℝ := Real.pi * Real.sqrt c₂
  have hκ₁ : 0 < κ₁ := by positivity
  let C₁ : ℝ := C_tr * κ₁ ^ (-(3 / 2 : ℝ)) * ((ε / 2)⁻¹ + κ₂ + (ε / 2)⁻¹)
  refine ⟨C₁ + C₂ + C₃ + C₄ + 1, by dsimp only [C₁]; positivity, fun {Y M} hY_big hc₁M hMc₂ ↦ ?_⟩
  have hY_exp : Real.exp 8 ≤ Y := (le_max_left _ _).trans hY_big
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 8) hY_exp
  have hY9 : 9 ≤ Y := (by linarith [Real.add_one_le_exp (8 : ℝ)] : (9 : ℝ) ≤ Real.exp 8).trans
    hY_exp
  have hM4 : 4 ≤ M := by
    have h4 : 4 / c₁ ≤ Y := (le_max_right _ _).trans hY_big
    linarith [(by field_simp [hc₁.ne'] : (4 : ℝ) = c₁ * (4 / c₁)).trans_le
      (mul_le_mul_of_nonneg_left h4 hc₁.le)]
  have hM1 : 1 ≤ M := by linarith
  set δ : ℝ := 1 / Real.log Y; set T : ℝ := Real.pi * Real.sqrt (M * Y)
  have hlogY_ge : 8 ≤ Real.log Y := by simpa using Real.log_le_log (Real.exp_pos 8) hY_exp
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ8 : δ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hlogY_ge
  have hδ_inv : δ⁻¹ = Real.log Y := by dsimp only [δ]; rw [one_div, inv_inv]
  have hYδ : Y ^ δ = Real.exp 1 := by
    dsimp only [δ]; rw [Real.rpow_def_of_pos hY0, mul_one_div, div_self (by linarith)]
  have hMδ := rpow_inv_log_le_of_le_mul hc₂ (by linarith) hM1 hMc₂
  have hT2 : 2 ≤ T := by
    have : 4 ≤ Real.sqrt (M * Y) :=
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by nlinarith))
    dsimp only [T]; nlinarith [Real.two_le_pi]
  have hT0 : 0 < T := by linarith
  obtain ⟨hT_lo, hT_hi⟩ := voronoi_T_bounds hc₁ hc₂ hY0 hc₁M hMc₂
  set wSum : ℝ := ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)
  set E_trunc : ℂ := (wSum : ℂ) - (1 + (2 * (Real.pi : ℂ) * I)⁻¹ *
    (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)))
  have hE₁ : ‖E_trunc‖ ≤ C₁ * Y ^ (-(1 / 2 : ℝ) + ε) := by
    have hYT : Y * T ^ (-(3 / 2 : ℝ)) ≤ κ₁ ^ (-(3 / 2 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) := by
      have hT_r := (Real.rpow_le_rpow_of_nonpos (by positivity) hT_lo (by norm_num :
        (-(3 / 2 : ℝ) ≤ 0))).trans_eq (Real.mul_rpow hκ₁.le hY0.le)
      refine (mul_le_mul_of_nonneg_left hT_r hY0.le).trans_eq ?_
      rw [show Y * (κ₁ ^ (-(3 / 2 : ℝ)) * Y ^ (-(3 / 2 : ℝ))) =
        κ₁ ^ (-(3 / 2 : ℝ)) * (Y ^ (1 : ℝ) * Y ^ (-(3 / 2 : ℝ))) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hY0]; norm_num
    have hδ_le : δ⁻¹ ≤ (ε / 2)⁻¹ * Y ^ ε := hδ_inv ▸ (log_le_inv_mul_rpow hY0 (half_pos hε)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (by positivity))
    have h2 : Y ^ (ε / 2) * (T / Y + Real.log Y) ≤ (κ₂ + (ε / 2)⁻¹) * Y ^ ε := by
      have hTY : T / Y ≤ κ₂ * Y ^ (ε / 2) := ((div_le_iff₀ hY0).mpr hT_hi).trans
        (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by linarith) (half_pos hε).le))
      refine (mul_le_mul_of_nonneg_left (add_le_add hTY (log_le_inv_mul_rpow hY0 (half_pos hε)))
        (by positivity)).trans_eq ?_
      rw [show Y ^ (ε / 2) * (κ₂ * Y ^ (ε / 2) + (ε / 2)⁻¹ * Y ^ (ε / 2)) =
        (κ₂ + (ε / 2)⁻¹) * (Y ^ (ε / 2) * Y ^ (ε / 2)) by ring, ← Real.rpow_add hY0, add_halves]
    refine (htrunc (Y := Y) (T := T) (δ := δ) (by linarith) (by linarith) hδ0 hδ8 hYδ).trans ?_
    rw [mul_assoc C_tr Y]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hYT hC_tr.le)
      (by linarith [hδ_le, h2] : δ⁻¹ + Y ^ (ε / 2) * (T / Y + Real.log Y) ≤
        ((ε / 2)⁻¹ + κ₂ + (ε / 2)⁻¹) * Y ^ ε) (by positivity) (by positivity)).trans_eq ?_
    rw [show (-(1 / 2 : ℝ) + ε) = -(1 / 2 : ℝ) + ε from rfl, Real.rpow_add hY0]; dsimp only [C₁]
    ring
  have hrect := rectInt_voronoiMellinIntegrand_eq hY0 hδ0 hδ8 hT0
  rw [RiemannZeta.rectInt_def] at hrect
  set H_edges : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ *
    ((∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in (-δ)..(1 + δ), voronoiMellinIntegrand Y ((x : ℂ) + (T : ℂ) * I)))
  have hshift :
      (2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
        (((2 * Real.pi / 3 * Y : ℝ) : ℂ) - 1) + (2 * (Real.pi : ℂ) * I)⁻¹ *
            (I * ∫ t in (-T)..T, voronoiMellinIntegrand Y ((-δ : ℂ) + (t : ℂ) * I)) - H_edges := by
    have hmul := congrArg (fun w : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * w) hrect
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_mul] at hmul
    dsimp only [H_edges]; push_cast at hmul ⊢; linear_combination hmul
  have hH_bd : ‖H_edges‖ ≤ C₂ * Y ^ (-(1 / 2 : ℝ) + ε) :=
    hhoriz (by linarith) hT2 hδ0 hδ8 hYδ hδ_inv hT_lo hT_hi
  obtain ⟨htail_sum, hhead_sum, hS_gt⟩ := hgt_tail (by linarith) hM1 hc₁M hMc₂ hδ0 hδ8 hδ_inv hMδ
  have hS_le := hle_cos (by linarith) hM1 hc₁M hMc₂ hδ0 hδ8 hMδ
  have hsplit : (∑' m : ℕ, besselTerm Y δ T m) =
      (∑ k ∈ Finset.Icc 1 ⌊M⌋₊, ((sumTwoSquares k : ℂ) / (k : ℂ)) *
        besselContourIntegral (3 / 2) (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) T) +
      (∑' m : ℕ, if ¬ m < ⌊M⌋₊ then besselTerm Y δ T m else 0) := by
    have h1 : (∑' m : ℕ, besselTerm Y δ T m) =
        (∑' m : ℕ, if m < ⌊M⌋₊ then besselTerm Y δ T m else 0) +
          (∑' m : ℕ, if ¬ m < ⌊M⌋₊ then besselTerm Y δ T m else 0) := by
      dsimp only [T]; rw [← hhead_sum.tsum_add htail_sum]
      exact tsum_congr fun m ↦ by by_cases hm : m < ⌊M⌋₊ <;> simp [hm]
    rw [h1, tsum_eq_sum (s := Finset.range ⌊M⌋₊) fun m hm ↦ by
      rw [Finset.mem_range] at hm; simp [hm]]
    congr 1; exact Finset.sum_nbij' (· + 1) (· - 1)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; simp [hm, besselTerm])
  set cosSum : ℝ := (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))
  set E_le : ℂ := ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
      (∑ k ∈ Finset.Icc 1 ⌊M⌋₊, ((sumTwoSquares k : ℂ) / (k : ℂ)) *
        besselContourIntegral (3 / 2) (Real.pi ^ 2 * (k : ℝ) * Y) (-δ) T) + (cosSum : ℂ)
  set E_gt : ℂ := ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
    ∑' m : ℕ, (if ¬ m < ⌊M⌋₊ then besselTerm Y δ T m else 0)
  have hdecomp : ((circleWeightedError Y + cosSum : ℝ) : ℂ) = E_trunc - H_edges + E_le + E_gt := by
    push_cast; rw [show (circleWeightedError Y : ℂ) = (wSum : ℂ) - ((2 * Real.pi / 3 * Y : ℝ) : ℂ)
      by rw [circleWeightedError_def, Complex.ofReal_sub]]
    dsimp only [E_trunc, E_le, E_gt]
    rw [hshift, contourIntegral_neg_delta_eq_tsum_besselContourIntegral hY0 hδ0 hδ8 hT0.le]
    exact (by rw [show (∑' m : ℕ, ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
        besselContourIntegral (3 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) (-δ) T) =
        ∑' m : ℕ, besselTerm Y δ T m from rfl, hsplit]; ring)
  rw [show |circleWeightedError Y + cosSum| = ‖((circleWeightedError Y + cosSum : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hdecomp]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
  have := add_le_add (add_le_add (add_le_add hE₁ hH_bd) hS_le) hS_gt
  nlinarith [Real.rpow_nonneg hY0.le (-(1 / 2 : ℝ) + ε)]

/-- **Lemma 1** (``): Voronoi-type truncated cosine approximation for the weighted
circle lattice error $R(Y)$ when $Y \ge 1$ and $c_1 Y \le M \le c_2 Y$ ($M \asymp Y$). -/
theorem exists_circleWeightedError_voronoi_approx {ε c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ {Y M : ℝ}, 1 ≤ Y → c₁ * Y ≤ M → M ≤ c₂ * Y →
      |circleWeightedError Y +
          (1 / (2 * Real.pi)) *
            ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
              (sumTwoSquares m : ℝ) / (m : ℝ) *
                Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))| ≤
        C * Y ^ (-(1 / 2 : ℝ) + ε) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨C_big, _, hbig⟩ :=
    exists_voronoi_large_Y_bound (lt_min hε (by norm_num)) (min_le_right _ _) hc₁ hc₁₂
  let Y₀ : ℝ := max (Real.exp 8) (4 / c₁)
  have hY₀0 : 0 < Y₀ := lt_of_lt_of_le (Real.exp_pos 8) (le_max_left _ _)
  let C_comp : ℝ := (12 * Y₀ + 9 * max 1 (c₂ * Y₀)) / Y₀ ^ (-(1 / 2 : ℝ))
  let C_all : ℝ := max C_comp C_big + 1
  have hC_all : 0 < C_all := by
    have : 0 ≤ C_comp := by dsimp only [C_comp]; positivity
    have := this.trans (le_max_left C_comp C_big); dsimp only [C_all]; linarith
  refine ⟨C_all, hC_all, fun {Y M} hY hc₁M hMc₂ ↦ ?_⟩
  set cosSum : ℝ := (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊M⌋₊,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))
  suffices hmain :
      |circleWeightedError Y + cosSum| ≤ C_all * Y ^ (-(1 / 2 : ℝ) + min ε (1 / 8)) from
    hmain.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith [min_le_left ε (1 / 8)])) hC_all.le)
  rcases lt_or_ge Y Y₀ with hY_small | hY_large
  · have hcos_sum : |cosSum| ≤ 9 * max 1 (c₂ * Y₀) := by
      dsimp only [cosSum]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity))).trans ?_
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by linarith)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (div_le_self (Nat.cast_nonneg _) hm1))).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          (Finset.mem_Icc.mp hm).2.trans (Nat.floor_mono ((hMc₂.trans (mul_le_mul_of_nonneg_left
            hY_small.le hc₂.le)).trans (le_max_right _ _)))⟩)
          (fun _ _ _ ↦ Nat.cast_nonneg _)).trans (sum_sumTwoSquares_le (le_max_left _ _)))
    have hY_pow_lo : Y₀ ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-(1 / 2 : ℝ) + min ε (1 / 8)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hY_small.le (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hY
          (by linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 8)]))
    have hC_comp_le : C_comp ≤ C_all :=
      (le_max_left C_comp C_big).trans (by dsimp only [C_all]; linarith)
    have hlin : |circleWeightedError Y| ≤ 12 * Y₀ :=
      (abs_circleWeightedError_le_linear hY).trans (by nlinarith)
    refine ((abs_add_le _ _).trans (add_le_add hlin hcos_sum)).trans ?_
    rw [show 12 * Y₀ + 9 * max 1 (c₂ * Y₀) = C_comp * Y₀ ^ (-(1 / 2 : ℝ)) by
      dsimp only [C_comp]; rw [div_mul_cancel₀ _ (by positivity)]]
    gcongr
  · exact (hbig hY_large hc₁M hMc₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_right C_comp C_big).trans (by dsimp only [C_all]; linarith))
      (Real.rpow_nonneg (by linarith) _))

/-- Logarithmic upper bound $|R(Y)| \le C (1 + \log Y)$ for $Y \ge 1$ (`main.tex`, line 743),
deduced from `exists_circleWeightedError_voronoi_approx` at $\varepsilon = 1 / 2$ and $M = Y$. -/
theorem exists_abs_circleWeightedError_le_log :
    ∃ C > 0, ∀ Y : ℝ, 1 ≤ Y → |circleWeightedError Y| ≤ C * (1 + Real.log Y) := by
  obtain ⟨C₁, hC₁, hvor⟩ := exists_circleWeightedError_voronoi_approx
    (ε := 1 / 2) (c₁ := 1) (c₂ := 1) (by norm_num) one_pos le_rfl
  obtain ⟨C₂, hC₂, hlog⟩ := exists_sum_sumTwoSquares_div_le_log
  refine ⟨C₁ + C₂ / (2 * Real.pi), by positivity, fun Y hY ↦ ?_⟩
  have h1Y : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  set S : ℝ := (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))
  have hv := hvor hY (by linarith : 1 * Y ≤ Y) (by linarith : Y ≤ 1 * Y)
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero, mul_one] at hv
  have hS_le : |S| ≤ (C₂ / (2 * Real.pi)) * (1 + Real.log Y) := by
    dsimp only [S]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hsum_le : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) *
        Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * Y))| ≤
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hm0]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    have hlog_fl : 1 + Real.log (⌊Y⌋₊ : ℝ) ≤ 1 + Real.log Y :=
      add_le_add_right (Real.log_le_log (by exact_mod_cast h1Y) (Nat.floor_le (by linarith))) 1
    exact (mul_le_mul_of_nonneg_left ((hsum_le.trans (hlog ⌊Y⌋₊ h1Y)).trans
      (mul_le_mul_of_nonneg_left hlog_fl hC₂.le)) (by positivity)).trans_eq (by ring)
  have htri : |circleWeightedError Y| ≤ |circleWeightedError Y + S| + |S| :=
    (by ring_nf : |circleWeightedError Y| =
      |(circleWeightedError Y + S) - S|).trans_le (abs_sub _ _)
  have hC₁_le : C₁ ≤ C₁ * (1 + Real.log Y) := le_mul_of_one_le_right hC₁.le (by linarith)
  linarith

end Papers.arxiv_2110_10796
