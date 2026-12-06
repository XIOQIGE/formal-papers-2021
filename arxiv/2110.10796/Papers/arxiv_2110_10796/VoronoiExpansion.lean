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
public import Papers.arxiv_2110_10796.Counting

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.BesselMellin
import Papers.arxiv_2110_10796.TaylorDecomp
import Papers.arxiv_2110_10796.VoronoiCircle
import Papers.arxiv_2110_10796.ZetaCircle
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Voronoi Expansion for the Normalized Cygan–Korányi Error Term

Establishes Lemma 2 (``), Proposition 1 (``–``),
the trivial sawtooth bound $|x^{-2} T(x^2)| \ll 1$, and the logarithmic upper bound
$|\widehat{\mathcal{E}}_1(x)| \ll 1 + \log x$ from Sections 2.1–2.2 and 5 of
`arXiv:2110.10796v1`.

## Main declarations

* `Papers.arxiv_2110_10796.exists_abs_taylorCircleError_le`: Lemma 2 (``),
  uniform bound $|R_n(Y)| \le C \cdot 2^{-n} \sqrt{Y}$ for $n \ge 1$ and $Y > 0$.
* `Papers.arxiv_2110_10796.abs_inv_sq_mul_sawtoothCircleSum_le`: uniform bound
  $|x^{-2} T(x^2)| \le C$ for $x \ge 1$.
* `Papers.arxiv_2110_10796.exists_normalizedCyganError_voronoi_expansion`: Proposition 1
  (``), truncated Voronoi cosine expansion for $\widehat{\mathcal{E}}_1(x)$.
* `Papers.arxiv_2110_10796.exists_abs_normalizedCyganError_le_log`: logarithmic upper bound
  $|\widehat{\mathcal{E}}_1(x)| \le C (1 + \log x)$ for $x \ge 1$.

## Source correspondence

Formalizes Section 2.1 (`Lemma 2`, ``, lines 595–640), Section 2.2
(`Proposition 1`, ``, ``–``, lines 306–328,
708–753), and the trivial bound $|x^{-2} T(x^2)| \ll 1$ (line 1603) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Binomial Taylor Helpers and Small-Radius Bound for $R_n(Y)$ -/

private noncomputable def halfChoose (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n

private lemma abs_halfChoose_le (n : ℕ) : |halfChoose n| ≤ 1 :=
  abs_neg_one_pow_mul_ringChoose_half_le n

private lemma two_rpow_half_sub_nat (n : ℕ) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) - n) = Real.sqrt 2 * (1 / 2 : ℝ) ^ n := by
  rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow,
    Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]

private lemma taylorCircleSum_eq_mul_sum_one_sub {n : ℕ} {Y : ℝ} (hY : 0 < Y) :
    taylorCircleSum n Y =
      halfChoose n * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) * Y *
        ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
          (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ ((n : ℝ) + 1 / 2) := by
  rw [taylorCircleSum_def, neg_one_pow_div_factorial_mul_iteratedDeriv_sqrt n hY,
    Real.mul_rpow zero_le_two hY.le]
  have hsum : ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ ((n : ℝ) + 1 / 2) =
      Y ^ ((n : ℝ) + 1 / 2) * ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ ((n : ℝ) + 1 / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hm).2
    have h1m : 0 ≤ 1 - (m : ℝ) / Y := sub_nonneg.mpr ((div_le_one hY).mpr hm_le)
    rw [show Y - (m : ℝ) = Y * (1 - (m : ℝ) / Y) by field_simp, Real.mul_rpow hY.le h1m]; ring
  have hYpow : Y ^ ((1 / 2 : ℝ) - n) * Y ^ ((n : ℝ) + 1 / 2) = Y := by
    rw [← Real.rpow_add hY, show ((1 / 2 : ℝ) - n) + ((n : ℝ) + 1 / 2) = 1 by ring, Real.rpow_one]
  rw [hsum, ← halfChoose]; simp only [mul_assoc]
  rw [← mul_assoc (Y ^ ((1 / 2 : ℝ) - n)) (Y ^ ((n : ℝ) + 1 / 2)), hYpow]

private lemma taylorCircleCoeff_eq_mul_pi_div (n : ℕ) :
    taylorCircleCoeff n =
      halfChoose n * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) * (Real.pi / ((n : ℝ) + 3 / 2)) := by
  rw [taylorCircleCoeff_eq_choose, ← halfChoose]; ring

private lemma abs_taylorCircleError_small_Y {n : ℕ} (hn : 1 ≤ n) {Y : ℝ}
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    |taylorCircleError n Y| ≤ ((1 + Real.pi) * Real.sqrt 2) * (1 / 2 : ℝ) ^ n * Real.sqrt Y := by
  have hS : taylorCircleSum n Y = halfChoose n * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) * Y := by
    rw [taylorCircleSum_eq_mul_sum_one_sub hY0, Nat.floor_eq_zero.mpr hY1]
    simp [sumTwoSquares_zero]
  have h1 : Real.sqrt Y ≤ 1 := by simpa using Real.sqrt_le_sqrt hY1.le
  have hY_le : Y ≤ Real.sqrt Y := by nlinarith [Real.mul_self_sqrt hY0.le, Real.sqrt_nonneg Y]
  have hY2_le : Y ^ 2 ≤ Real.sqrt Y := by nlinarith
  have hS_bd : |taylorCircleSum n Y| ≤ Real.sqrt 2 * (1 / 2 : ℝ) ^ n * Real.sqrt Y := by
    rw [hS, two_rpow_half_sub_nat, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n), abs_of_pos hY0]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (abs_halfChoose_le n) (by positivity))
      hY_le hY0.le (by positivity)).trans_eq (by ring)
  have hc_bd : |taylorCircleCoeff n * Y ^ 2| ≤
      (Real.pi * Real.sqrt 2) * (1 / 2 : ℝ) ^ n * Real.sqrt Y := by
    rw [taylorCircleCoeff_eq_mul_pi_div, two_rpow_half_sub_nat, abs_mul, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n),
      abs_of_pos (by positivity : 0 < Real.pi / ((n : ℝ) + 3 / 2)), abs_of_nonneg (sq_nonneg Y)]
    have hpi_le : Real.pi / ((n : ℝ) + 3 / 2) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (abs_halfChoose_le n)
      (by positivity)) hpi_le (by positivity) (by positivity)) hY2_le (sq_nonneg Y)
      (by positivity)).trans_eq (by ring)
  have _ := hn; rw [taylorCircleError_def]
  exact (abs_sub _ _).trans ((add_le_add hS_bd hc_bd).trans_eq (by ring))

/-! ### 2. Mellin Contour Shift for $R_n(Y)$ ($n \ge 1$, $Y \ge 1$) -/

private noncomputable def taylorLeftAbscissa (n : ℕ) : ℝ :=
  if n = 1 then -(1 / 8 : ℝ) else -(1 / 2 : ℝ)

private lemma taylorLeftAbscissa_bounds (n : ℕ) :
    -(1 / 2 : ℝ) ≤ taylorLeftAbscissa n ∧ taylorLeftAbscissa n ≤ -(1 / 8 : ℝ) := by
  rw [taylorLeftAbscissa]; split_ifs <;> constructor <;> norm_num

private lemma taylorLeftAbscissa_not_int (n : ℕ) (k : ℤ) : taylorLeftAbscissa n ≠ (k : ℝ) := by
  intro h; rw [taylorLeftAbscissa] at h; split_ifs at h
  · have : (-1 : ℤ) = 8 * k := by exact_mod_cast (show -(1 : ℝ) = 8 * (k : ℝ) by linarith)
    omega
  · have : (-1 : ℤ) = 2 * k := by exact_mod_cast (show -(1 : ℝ) = 2 * (k : ℝ) by linarith)
    omega

private lemma gamma_mul_circleZeta_of_not_int {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    Complex.Gamma s * circleZeta s =
      (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (1 - s) * circleZeta (1 - s) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc Complex.Gamma s * circleZeta s
      = (Real.pi : ℂ) ^ s * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * circleZeta s) := by
        rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hpi, add_neg_cancel,
          Complex.cpow_zero, one_mul]
    _ = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-(1 - s))) *
          Complex.Gamma (1 - s) * circleZeta (1 - s) := by rw [circleZeta_functional_eq hs]; ring
    _ = _ := by rw [← Complex.cpow_add _ _ hpi, show s + -(1 - s) = 2 * s - 1 by ring]

private lemma norm_circleZeta_le_tsum {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : s.re = σ) :
    ‖circleZeta s‖ ≤ ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ := by
  rw [circleZeta_eq_LSeries (hs ▸ hσ)]
  refine (norm_tsum_le_tsum_norm (summable_sumTwoSquares_mul_cpow (hs ▸ hσ)).norm).trans_eq ?_
  refine tsum_congr fun m ↦ ?_
  have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hm0, neg_re, hs, Real.rpow_neg hm0.le, ← div_eq_mul_inv]

private noncomputable def taylorMellinIntegrand (n : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  circleZeta s *
    (Complex.Gamma s * Complex.Gamma ((n : ℂ) + 3 / 2) / Complex.Gamma (s + (n : ℂ) + 3 / 2)) *
    (Y : ℂ) ^ s

private noncomputable def taylorCompletedFactor (n : ℕ) (s : ℂ) : ℂ :=
  Function.update (fun u : ℂ ↦ (u - 1) * circleZeta u) 1 (Real.pi : ℂ) s *
    (Complex.Gamma (s + 1) * Complex.Gamma ((n : ℂ) + 3 / 2) / Complex.Gamma (s + (n : ℂ) + 3 / 2))

private lemma taylorCompletedFactor_eq_of_ne (n : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    taylorCompletedFactor n s =
      s * (s - 1) * (circleZeta s *
        (Complex.Gamma s * Complex.Gamma ((n : ℂ) + 3 / 2) /
          Complex.Gamma (s + (n : ℂ) + 3 / 2))) := by
  dsimp only [taylorCompletedFactor]
  rw [Function.update_of_ne hs1, Complex.Gamma_add_one s hs0]; ring

private lemma differentiableAt_taylorCompletedFactor (n : ℕ) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (taylorCompletedFactor n) s := by
  have hG : ∀ c : ℝ, 0 < s.re + c → DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + c)) s :=
    fun c hc ↦ (Complex.differentiableAt_Gamma (s + c) fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s (differentiableAt_id.add_const _)
  have hG32 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + (n : ℂ) + 3 / 2)) s := by
    rw [show (fun z : ℂ ↦ Complex.Gamma (z + (n : ℂ) + 3 / 2)) =
        fun z : ℂ ↦ Complex.Gamma (z + (((n : ℝ) + 3 / 2 : ℝ) : ℂ)) by funext z; push_cast; ring_nf]
    exact hG ((n : ℝ) + 3 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (differentiable_update_sub_one_mul_circleZeta s).mul
    (((hG 1 (by linarith)).mul_const _).div hG32
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])))

private lemma exists_taylorCompletedFactor_strip_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖taylorCompletedFactor n w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨C_s, A_s, hC_s, hA_s, hZ⟩ := exists_norm_circleZeta_le_on_strip (-1 / 2) (3 / 2)
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (1 / 2) ((n : ℝ) + 3)
  have hcont : ContinuousOn (taylorCompletedFactor n)
      (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-1) 1) := fun w hw ↦
    (differentiableAt_taylorCompletedFactor n
      (by linarith [hw.1.1])).continuousAt.continuousWithinAt
  obtain ⟨w₀, _, hw₀_max⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hcont.norm
  let g32 : ℝ := ‖Complex.Gamma ((n : ℂ) + 3 / 2)‖
  let T₀ : ℝ := 2 * C_s * ((c₂ / c₁) * g32)
  let K : ℝ := max ‖taylorCompletedFactor n w₀‖ T₀ + 1
  have hK : 0 < K := by dsimp only [K, T₀, g32]; positivity
  refine ⟨K, A_s + 1, hK, by linarith, fun w hw_lo hw_hi ↦ ?_⟩
  by_cases him : |w.im| ≤ 1
  · exact (hw₀_max ⟨⟨hw_lo, hw_hi⟩, abs_le.mp him⟩).trans ((le_max_left _ T₀ |>.trans
      (by dsimp only [K]; linarith)).trans (le_mul_of_one_le_right hK.le
        (Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by linarith))))
  · push Not at him
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
    have hw1_le : ‖w - 1‖ ≤ 2 * (1 + |w.im|) := (Complex.norm_le_abs_re_add_abs_im (w - 1)).trans
      (by simp only [sub_re, one_re, sub_im, one_im, sub_zero]
          linarith [abs_le.mpr (show -2 ≤ w.re - 1 ∧ w.re - 1 ≤ 2 by constructor <;> linarith)])
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum := (hstrip (w.re + 1) ⟨by linarith, by linarith⟩ w.im him.le).2
    have hden := (hstrip (w.re + n + 3 / 2) ⟨by linarith, by linarith⟩ w.im him.le).1
    have hG_div : ‖Complex.Gamma (w + 1) / Complex.Gamma (w + (n : ℂ) + 3 / 2)‖ ≤ c₂ / c₁ := by
      rw [show ((w.re + 1 : ℝ) : ℂ) + (w.im : ℂ) * I = w + 1 by apply Complex.ext <;> simp]
        at hnum
      rw [show ((w.re + n + 3 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I = w + (n : ℂ) + 3 / 2 by
        apply Complex.ext <;> simp] at hden
      rw [norm_div]; refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
      have hexp : Real.exp (-Real.pi * |w.im| / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hpow_le := Real.rpow_le_rpow_of_exponent_le him.le
        (show w.re + 1 - 1 / 2 ≤ w.re + n + 3 / 2 - 1 / 2 by linarith)
      have hpow_pos : 0 < |w.im| ^ (w.re + n + 3 / 2 - 1 / 2) :=
        Real.rpow_pos_of_pos (by linarith) _
      rw [show (c₂ * |w.im| ^ (w.re + 1 - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2)) /
          (c₁ * |w.im| ^ (w.re + n + 3 / 2 - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2)) =
          (c₂ / c₁) * (|w.im| ^ (w.re + 1 - 1 / 2) / |w.im| ^ (w.re + n + 3 / 2 - 1 / 2)) by
        field_simp [hexp]]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hpow_pos).mpr hpow_le)
    dsimp only [taylorCompletedFactor]
    rw [Function.update_of_ne hw1, mul_div_right_comm (Complex.Gamma (w + 1)), norm_mul, norm_mul,
      norm_mul]
    refine (mul_le_mul (mul_le_mul hw1_le (hZ w hw_lo hw_hi him.le) (norm_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_right hG_div (norm_nonneg _))
      (by positivity) (by positivity)).trans ?_
    rw [show 2 * (1 + |w.im|) * (C_s * (1 + |w.im|) ^ A_s) * ((c₂ / c₁) * g32) =
        T₀ * ((1 + |w.im|) ^ A_s * (1 + |w.im|) ^ (1 : ℝ)) by
      rw [Real.rpow_one]; dsimp only [T₀, g32]; ring, ← Real.rpow_add (by positivity)]
    have hle : T₀ ≤ K := (le_max_right _ T₀).trans (by dsimp only [K]; linarith); gcongr

private lemma exists_taylorCompletedFactor_edge_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ K > 0,
      (∀ s : ℂ, s.re = 3 / 2 → ‖taylorCompletedFactor n s‖ ≤ K * (1 + |s.im|) ^ (3 / 4 : ℝ)) ∧
      (∀ s : ℂ, s.re = taylorLeftAbscissa n →
        ‖taylorCompletedFactor n s‖ ≤ K * (1 + |s.im|) ^ (3 / 4 : ℝ)) := by
  set σ₁ : ℝ := taylorLeftAbscissa n
  obtain ⟨hσ₁_lo, hσ₁_hi⟩ := taylorLeftAbscissa_bounds n
  have hcont_line : ∀ c : ℝ, -1 < c →
      ∃ M > 0, ∀ t : ℝ, |t| ≤ 1 → ‖taylorCompletedFactor n ((c : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    intro c hc
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖taylorCompletedFactor n ((c : ℂ) + (t : ℂ) * I)‖)
        (Set.Icc (-1) 1) := ContinuousOn.norm fun t _ ↦
      ((differentiableAt_taylorCompletedFactor n (by simpa using hc)).continuousAt.comp
        (g := taylorCompletedFactor n) (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
        (by fun_prop)).continuousWithinAt
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
    exact ⟨‖taylorCompletedFactor n ((c : ℂ) + (t₀ : ℂ) * I)‖ + 1, by positivity,
      fun t ht ↦ (ht₀ (abs_le.mp ht)).trans (by linarith)⟩
  obtain ⟨M₁, _, hline_R⟩ := hcont_line (3 / 2) (by norm_num)
  obtain ⟨M₂, _, hline_L⟩ := hcont_line σ₁ (by linarith)
  obtain ⟨_, uR, _, huR, hGR⟩ := Complex.exists_vertical_Gamma_div_bounds (5 / 2) ((n : ℝ) + 3)
  obtain ⟨_, uL, _, huL, hGL⟩ :=
    Complex.exists_vertical_Gamma_div_bounds (1 - σ₁) (σ₁ + (n : ℝ) + 3 / 2)
  let B_R : ℝ := ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  let B_L : ℝ := ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 - σ₁)
  let g32 : ℝ := ‖Complex.Gamma ((n : ℂ) + 3 / 2)‖
  let K_R : ℝ := max M₁ (2 * B_R * uR * g32); let K_L : ℝ := max M₂ (8 * B_L * uL * g32)
  have hKR : K_R ≤ max K_R K_L + 1 := (le_max_left _ _).trans (by linarith)
  have hKL : K_L ≤ max K_R K_L + 1 := (le_max_right _ _).trans (by linarith)
  refine ⟨max K_R K_L + 1, by positivity, fun s hs_re ↦ ?_, fun s hs_re ↦ ?_⟩
  · by_cases him : |s.im| ≤ 1
    · rw [show s = ((3 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I by apply Complex.ext <;> simp [hs_re]]
      exact (hline_R s.im him).trans (((le_max_left M₁ _).trans hKR).trans (le_mul_of_one_le_right
        (by positivity) (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num))))
    · push Not at him
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith
      have hZ : ‖circleZeta s‖ ≤ B_R := norm_circleZeta_le_tsum (by norm_num) hs_re
      have hs1_le : ‖s - 1‖ ≤ 2 * |s.im| :=
        (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans (by simp [hs_re]; linarith)
      have hG : ‖Complex.Gamma (s + 1) / Complex.Gamma (s + (n : ℂ) + 3 / 2)‖ ≤
          uR * |s.im| ^ (-(3 / 2 : ℝ)) := by
        rw [show s + 1 = ((5 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I by
            apply Complex.ext <;> simp [hs_re]; norm_num,
          show s + (n : ℂ) + 3 / 2 = (((n : ℝ) + 3 : ℝ) : ℂ) + (s.im : ℂ) * I by
            apply Complex.ext <;> simp [hs_re]; ring]
        exact (hGR s.im him.le).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le him.le
            (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])) huR.le)
      have hpow : |s.im| * |s.im| ^ (-(3 / 2 : ℝ)) ≤ (1 + |s.im|) ^ (3 / 4 : ℝ) := by
        have him0 : 0 < |s.im| := by linarith
        nth_rw 1 [← Real.rpow_one |s.im|]
        rw [← Real.rpow_add him0, show (1 : ℝ) + -(3 / 2) = -(1 / 2) by norm_num]
        exact (Real.rpow_le_one_of_one_le_of_nonpos him.le (by norm_num)).trans
          (Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num))
      have hB_nn : 0 ≤ B_R := tsum_nonneg fun _ ↦ by positivity
      dsimp only [taylorCompletedFactor]
      rw [Function.update_of_ne hs1, mul_div_right_comm (Complex.Gamma (s + 1)),
        norm_mul, norm_mul, norm_mul]
      calc ‖s - 1‖ * ‖circleZeta s‖ *
            (‖Complex.Gamma (s + 1) / Complex.Gamma (s + (n : ℂ) + 3 / 2)‖ * g32)
          ≤ (2 * |s.im|) * B_R * ((uR * |s.im| ^ (-(3 / 2 : ℝ))) * g32) := by gcongr
        _ = (2 * B_R * uR * g32) * (|s.im| * |s.im| ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ (max K_R K_L + 1) * (1 + |s.im|) ^ (3 / 4 : ℝ) :=
            mul_le_mul ((le_max_right _ _).trans hKR) hpow (by positivity) (by positivity)
  · by_cases him : |s.im| ≤ 1
    · rw [show s = (σ₁ : ℂ) + (s.im : ℂ) * I by apply Complex.ext <;> simp [hs_re]]
      exact (hline_L s.im him).trans (((le_max_left M₂ _).trans hKL).trans (le_mul_of_one_le_right
        (by positivity) (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num))))
    · push Not at him
      have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; linarith
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith
      have hs_nint : ∀ k : ℤ, s ≠ (k : ℂ) := fun k hk ↦ taylorLeftAbscissa_not_int n k
        (by have := congrArg Complex.re hk; simp only [hs_re, intCast_re] at this; exact this)
      have hfac_eq : taylorCompletedFactor n s =
          (Real.pi : ℂ) ^ (2 * s - 1) * (s * (s - 1)) * circleZeta (1 - s) *
            (Complex.Gamma (1 - s) / Complex.Gamma (s + (n : ℂ) + 3 / 2) *
              Complex.Gamma ((n : ℂ) + 3 / 2)) := by
        rw [taylorCompletedFactor_eq_of_ne n hs0 hs1,
          show s * (s - 1) * (circleZeta s * (Complex.Gamma s * Complex.Gamma ((n : ℂ) + 3 / 2) /
            Complex.Gamma (s + (n : ℂ) + 3 / 2))) = s * (s - 1) *
              ((Complex.Gamma s * circleZeta s) * Complex.Gamma ((n : ℂ) + 3 / 2) /
                Complex.Gamma (s + (n : ℂ) + 3 / 2)) by ring,
          gamma_mul_circleZeta_of_not_int hs_nint]; ring
      have hpi_le : ‖(Real.pi : ℂ) ^ (2 * s - 1)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
          (by simp [hs_re]; linarith)
      have hZ : ‖circleZeta (1 - s)‖ ≤ B_L :=
        norm_circleZeta_le_tsum (by linarith) (by simp [hs_re])
      have hs_le : ‖s‖ ≤ 2 * |s.im| := (Complex.norm_le_abs_re_add_abs_im s).trans
        (by rw [hs_re]; have hσ₁_abs : |σ₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩; linarith)
      have hs1_le : ‖s - 1‖ ≤ 4 * |s.im| := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans
        (by simp only [sub_re, one_re, sub_im, one_im, sub_zero, hs_re]
            have := abs_le.mpr (show -2 ≤ σ₁ - 1 ∧ σ₁ - 1 ≤ 2 by constructor <;> linarith)
            linarith)
      have hsp : ‖s * (s - 1)‖ ≤ 8 * |s.im| ^ 2 := by
        rw [norm_mul]
        exact (mul_le_mul hs_le hs1_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hG : ‖Complex.Gamma (1 - s) / Complex.Gamma (s + (n : ℂ) + 3 / 2)‖ ≤
          uL * |s.im| ^ (-(5 / 4 : ℝ)) := by
        have hs_1 : ‖Complex.Gamma (1 - s)‖ =
            ‖Complex.Gamma (((1 - σ₁ : ℝ) : ℂ) + (s.im : ℂ) * I)‖ := by
          rw [show 1 - s = ((1 - σ₁ : ℝ) : ℂ) - (s.im : ℂ) * I by
              apply Complex.ext <;> simp [hs_re], Complex.norm_Gamma_sub_mul_I]
        rw [norm_div, hs_1, show s + (n : ℂ) + 3 / 2 =
          (((σ₁ + (n : ℝ) + 3 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I) by
            apply Complex.ext <;> simp [hs_re], ← norm_div]
        refine (hGL s.im him.le).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le him.le ?_) huL.le)
        rcases eq_or_ne n 1 with rfl | hn1
        · rw [show σ₁ = -(1 / 8 : ℝ) by simp [σ₁, taylorLeftAbscissa]]; norm_num
        · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          rw [show σ₁ = -(1 / 2 : ℝ) by simp [σ₁, taylorLeftAbscissa, hn1]]; linarith
      have hpow : |s.im| ^ 2 * |s.im| ^ (-(5 / 4 : ℝ)) ≤ (1 + |s.im|) ^ (3 / 4 : ℝ) := by
        have him0 : 0 < |s.im| := by linarith
        rw [← Real.rpow_two |s.im|, ← Real.rpow_add him0,
          show (2 : ℝ) + -(5 / 4) = 3 / 4 by norm_num]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hB_nn : 0 ≤ B_L := tsum_nonneg fun _ ↦ by positivity
      rw [hfac_eq, norm_mul, norm_mul, norm_mul, norm_mul (Complex.Gamma _ / _)]
      calc ‖(Real.pi : ℂ) ^ (2 * s - 1)‖ * ‖s * (s - 1)‖ * ‖circleZeta (1 - s)‖ *
            (‖Complex.Gamma (1 - s) / Complex.Gamma (s + (n : ℂ) + 3 / 2)‖ * g32)
          ≤ 1 * (8 * |s.im| ^ 2) * B_L * ((uL * |s.im| ^ (-(5 / 4 : ℝ))) * g32) := by gcongr
        _ = (8 * B_L * uL * g32) * (|s.im| ^ 2 * |s.im| ^ (-(5 / 4 : ℝ))) := by ring
        _ ≤ (max K_R K_L + 1) * (1 + |s.im|) ^ (3 / 4 : ℝ) :=
            mul_le_mul ((le_max_right _ _).trans hKL) hpow (by positivity) (by positivity)

private lemma integrable_taylorMellinIntegrand_left {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 0 < Y) :
    Integrable fun t : ℝ ↦
      taylorMellinIntegrand n Y ((taylorLeftAbscissa n : ℂ) + (t : ℂ) * I) * I := by
  set σ₁ : ℝ := taylorLeftAbscissa n
  obtain ⟨hσ₁_lo, _⟩ := taylorLeftAbscissa_bounds n
  obtain ⟨K, hK, _, hL⟩ := exists_taylorCompletedFactor_edge_bounds hn
  let f : ℝ → ℂ := fun t ↦ taylorMellinIntegrand n Y ((σ₁ : ℂ) + (t : ℂ) * I) * I
  have hf_eq : ∀ t : ℝ, f t =
      taylorCompletedFactor n ((σ₁ : ℂ) + (t : ℂ) * I) /
        (((σ₁ : ℂ) + (t : ℂ) * I) * (((σ₁ : ℂ) + (t : ℂ) * I) - 1)) *
        (Y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * I := fun t ↦ by
    set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    dsimp only [f, taylorMellinIntegrand]; rw [taylorCompletedFactor_eq_of_ne n hs0 hs1]
    field_simp [hs0, sub_ne_zero.mpr hs1]; ring
  have hcont : Continuous f := by
    rw [show f = fun t : ℝ ↦ taylorCompletedFactor n ((σ₁ : ℂ) + (t : ℂ) * I) /
        (((σ₁ : ℂ) + (t : ℂ) * I) * (((σ₁ : ℂ) + (t : ℂ) * I) - 1)) *
        Complex.exp ((Real.log Y : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I)) * I from funext fun t ↦ by
      rw [hf_eq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
        ← Complex.ofReal_log hY.le]]
    have hnum : Continuous fun t : ℝ ↦ taylorCompletedFactor n ((σ₁ : ℂ) + (t : ℂ) * I) :=
      continuous_iff_continuousAt.mpr fun t ↦
        ((differentiableAt_taylorCompletedFactor n (by simp; linarith)).continuousAt.comp
          (g := taylorCompletedFactor n) (f := fun x : ℝ ↦ (σ₁ : ℂ) + (x : ℂ) * I) (by fun_prop))
    have hden_ne : ∀ t : ℝ, ((σ₁ : ℂ) + (t : ℂ) * I) * (((σ₁ : ℂ) + (t : ℂ) * I) - 1) ≠ 0 :=
      fun t ↦ mul_ne_zero (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    exact ((hnum.div (by fun_prop) hden_ne).mul (by fun_prop)).mul continuous_const
  have hnorm_le : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ (2 * K * Y ^ σ₁) * |t| ^ (-(5 / 4 : ℝ)) := by
    intro t ht; set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I; have ht0 : 0 < |t| := by linarith
    have hprod_ge : |t| ^ 2 ≤ ‖s * (s - 1)‖ := by
      rw [sq, norm_mul]
      exact mul_le_mul (by simpa [s] using Complex.abs_im_le_norm s)
        (by simpa [s] using Complex.abs_im_le_norm (s - 1)) ht0.le (norm_nonneg _)
    have hpow : ‖(Y : ℂ) ^ s‖ = Y ^ σ₁ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [s]
    have h1t : (1 + |t|) ^ (3 / 4 : ℝ) ≤ 2 * |t| ^ (3 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) (by linarith : 1 + |t| ≤ 2 * |t|)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [Real.mul_rpow zero_le_two ht0.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity))
    have hfac := hL s (by simp [s, σ₁]); rw [show s.im = t by simp [s]] at hfac
    rw [hf_eq, norm_mul, Complex.norm_I, mul_one, norm_mul, norm_div, hpow]
    calc ‖taylorCompletedFactor n s‖ / ‖s * (s - 1)‖ * Y ^ σ₁
        ≤ (K * (1 + |t|) ^ (3 / 4 : ℝ)) / |t| ^ 2 * Y ^ σ₁ := by gcongr
      _ ≤ (K * (2 * |t| ^ (3 / 4 : ℝ))) / |t| ^ 2 * Y ^ σ₁ := by gcongr
      _ = (2 * K * Y ^ σ₁) * (|t| ^ (3 / 4 : ℝ) / |t| ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = (2 * K * Y ^ σ₁) * |t| ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_sub ht0]; norm_num
  have hIoi_base : IntegrableOn (fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hIic : IntegrableOn f (Set.Iic (-1)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) (s := Set.Ioi 1)
    rw [show Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) by ext t; simp [lt_neg]] at hmp
    refine (((hmp.mpr hIoi_base).congr_set_ae Iio_ae_eq_Iic.symm).const_mul
      (2 * K * Y ^ σ₁)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ≤ -1)
    simpa [abs_of_nonpos (by linarith : t ≤ 0)] using
      hnorm_le t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hIoi : IntegrableOn f (Set.Ioi 1) := by
    refine (hIoi_base.const_mul (2 * K * Y ^ σ₁)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    simpa [abs_of_pos (by linarith : 0 < t)] using
      hnorm_le t (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = (Set.Iic (-1) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ioi, true_iff]
    exact (lt_or_ge 1 t).elim Or.inr fun h ↦
      Or.inl ((le_or_gt t (-1)).elim Or.inl fun h1 ↦ Or.inr ⟨h1.le, h⟩)]
  exact (hIic.union hcont.continuousOn.integrableOn_Icc).union hIoi

private lemma tendsto_horiz_taylorMellin_zero {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 1 ≤ Y)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦ ∫ x in (taylorLeftAbscissa n)..(3 / 2 : ℝ),
        taylorMellinIntegrand n Y ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  set σ₁ : ℝ := taylorLeftAbscissa n
  obtain ⟨hσ₁_lo, hσ₁_hi⟩ := taylorLeftAbscissa_bounds n
  obtain ⟨K, _, hR_bd, hL_bd⟩ := exists_taylorCompletedFactor_edge_bounds hn
  obtain ⟨C_p, A_p, hC_p, hA_p, hpoly⟩ := exists_taylorCompletedFactor_strip_bound hn
  let K_e : ℝ := Real.exp (9 / 4) * 8 * K
  have hdecay : Tendsto (fun T : ℝ ↦ ((3 / 2 - σ₁) * K_e * Y ^ (3 / 2 : ℝ)) *
      T ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul _
  rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T (hT : 2 ≤ T)
  rw [Real.norm_of_nonneg (norm_nonneg _)]; have hT0 : 0 < T := by linarith
  set t₀ : ℝ := sgn * T; have ht₀ : |t₀| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT0]
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * taylorCompletedFactor n w
  have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo σ₁ (3 / 2)) := by
    have hd : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc σ₁ (3 / 2)) := fun w hw ↦
      (((differentiableAt_id.sub_const _).pow 2).cexp.mul
        (differentiableAt_taylorCompletedFactor n (by linarith [hw.1]))).differentiableWithinAt
    exact ⟨hd.mono (Set.preimage_mono Set.Ioo_subset_Icc_self), hd.continuousOn.mono
      (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re))⟩
  have hgauss : ∀ {w : ℂ}, σ₁ ≤ w.re → w.re ≤ 3 / 2 →
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp (9 / 4) * Real.exp (-((w.im - t₀) ^ 2)) :=
    fun {w} hw_lo hw_hi ↦ by
      rw [Complex.norm_exp, ← Real.exp_add, show ((w - (t₀ : ℂ) * I) ^ 2).re =
        w.re ^ 2 - (w.im - t₀) ^ 2 by simp [sq, Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith)
  have h_growth : ∃ A B : ℝ, h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ (3 / 2))]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, A_p + 1, Asymptotics.IsBigO.of_bound (Real.exp (9 / 4) * C_p * (2 : ℝ) ^ A_p) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with w hw_n hw_m
    have h2 : ‖w‖ ^ A_p ≤ Real.exp ((A_p + 1) * ‖w‖) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have hlogw : Real.log ‖w‖ ≤ ‖w‖ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hlogw hA_p])
    have hw_poly := (hpoly w (by linarith [hw_m.1]) (by linarith [hw_m.2])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (show 1 + |w.im| ≤ 2 * ‖w‖ by linarith [Complex.abs_im_le_norm w]) hA_p) hC_p.le)
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [h]; rw [norm_mul]
    refine (mul_le_mul ((hgauss hw_m.1.le hw_m.2.le).trans (mul_le_of_le_one_right
      (Real.exp_pos (9 / 4)).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w.im - t₀)]))))
      hw_poly (norm_nonneg _) (Real.exp_pos (9 / 4)).le).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity), show Real.exp (9 / 4) * (C_p * ((2 : ℝ) ^ A_p *
      ‖w‖ ^ A_p)) = Real.exp (9 / 4) * C_p * (2 : ℝ) ^ A_p * ‖w‖ ^ A_p by ring]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h_edge : ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ 3 / 2 →
      ‖taylorCompletedFactor n w‖ ≤ K * (1 + |w.im|) ^ (3 / 4 : ℝ) →
      ‖h w‖ ≤ K_e * T ^ (3 / 4 : ℝ) := fun w hw_lo hw_hi hfac ↦ by
    have htri : |w.im| ≤ T + |w.im - t₀| :=
      ht₀ ▸ (by ring_nf : |w.im| = |t₀ + (w.im - t₀)|).trans_le (abs_add_le _ _)
    have hprod : 1 + |w.im| ≤ 2 * T * (1 + |w.im - t₀|) := by nlinarith [abs_nonneg (w.im - t₀)]
    have hpow_le : (1 + |w.im|) ^ (3 / 4 : ℝ) ≤ 4 * T ^ (3 / 4 : ℝ) * (1 + |w.im - t₀|) ^ 2 := by
      refine (Real.rpow_le_rpow (by positivity) hprod (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by linarith)]
      gcongr
      · exact (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by norm_num : (3 / 4 : ℝ) ≤ 2)).trans_eq (by norm_num)
      · exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t₀)])
          (by norm_num : (3 / 4 : ℝ) ≤ 2)).trans_eq (Real.rpow_two _)
    have hsq_exp : (1 + |w.im - t₀|) ^ 2 ≤ 2 * Real.exp ((w.im - t₀) ^ 2) := by
      nlinarith [sq_nonneg (|w.im - t₀| - 1), sq_abs (w.im - t₀),
        Real.add_one_le_exp ((w.im - t₀) ^ 2)]
    have hexp_sq : Real.exp (-((w.im - t₀) ^ 2)) * (1 + |w.im - t₀|) ^ 2 ≤ 2 :=
      (mul_le_mul_of_nonneg_left hsq_exp (Real.exp_pos _).le).trans_eq
        (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    dsimp only [h]; rw [norm_mul]
    refine (mul_le_mul (hgauss hw_lo hw_hi) (hfac.trans (mul_le_mul_of_nonneg_left hpow_le
      (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
    rw [show Real.exp (9 / 4) * Real.exp (-((w.im - t₀) ^ 2)) * (K * (4 * T ^ (3 / 4 : ℝ) *
        (1 + |w.im - t₀|) ^ 2)) = (Real.exp (-((w.im - t₀) ^ 2)) * (1 + |w.im - t₀|) ^ 2) *
        (Real.exp (9 / 4) * 4 * K * T ^ (3 / 4 : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_right hexp_sq (by positivity)).trans_eq (by dsimp only [K_e]; ring)
  have hseg : ∀ x ∈ uIoc σ₁ (3 / 2), ‖taylorMellinIntegrand n Y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
      K_e * Y ^ (3 / 2 : ℝ) * T ^ (-(5 / 4 : ℝ)) := fun x hx ↦ by
    rw [uIoc_of_le (by linarith : σ₁ ≤ 3 / 2)] at hx
    set z : ℂ := (x : ℂ) + (t₀ : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = t₀ := by simp [z]
    have hmax := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by linarith)
      h_diffCont h_growth (fun w hw ↦ h_edge w hw.ge (by linarith) (hL_bd w hw))
      (fun w hw ↦ h_edge w (by linarith) hw.le (hR_bd w hw))
      (z := z) ⟨by rw [hz_re]; exact hx.1.le, by rw [hz_re]; exact hx.2⟩
    have hexp_ge1 : 1 ≤ ‖Complex.exp ((z - (t₀ : ℂ) * I) ^ 2)‖ := by
      rw [show z - (t₀ : ℂ) * I = (x : ℂ) by dsimp only [z]; ring, Complex.norm_exp,
        show ((x : ℂ) ^ 2).re = x ^ 2 by simp [sq]]; exact Real.one_le_exp (sq_nonneg x)
    have hfac_z : ‖taylorCompletedFactor n z‖ ≤ K_e * T ^ (3 / 4 : ℝ) := by
      dsimp only [h] at hmax; rw [norm_mul] at hmax
      exact (le_mul_of_one_le_left (norm_nonneg _) hexp_ge1).trans hmax
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_im] at hz_im; rw [← hz_im, abs_zero] at ht₀; linarith
    have hz1 : z ≠ 1 := fun h1 ↦ by
      rw [h1, one_im] at hz_im; rw [← hz_im, abs_zero] at ht₀; linarith
    have hprod_ge : T ^ 2 ≤ ‖z * (z - 1)‖ := by
      rw [sq, norm_mul]
      exact mul_le_mul (by rw [← ht₀, ← hz_im]; exact Complex.abs_im_le_norm z)
        (by rw [← (by simp [sub_im, hz_im, ht₀] : |(z - 1).im| = T)]
            exact Complex.abs_im_le_norm _) hT0.le (norm_nonneg _)
    have hmul_bd : T ^ 2 * ‖taylorMellinIntegrand n Y z‖ ≤
        K_e * T ^ (3 / 4 : ℝ) * Y ^ (3 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)).trans ?_
      rw [← norm_mul, show z * (z - 1) * taylorMellinIntegrand n Y z =
          taylorCompletedFactor n z * (Y : ℂ) ^ z by
        dsimp only [taylorMellinIntegrand]; rw [taylorCompletedFactor_eq_of_ne n hz0 hz1]; ring,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y), hz_re]
      exact mul_le_mul hfac_z (Real.rpow_le_rpow_of_exponent_le hY hx.2)
        (Real.rpow_nonneg (by linarith) _) (by dsimp only [K_e]; positivity)
    refine ((le_div_iff₀' (sq_pos_of_pos hT0)).mpr hmul_bd).trans_eq ?_
    rw [show K_e * T ^ (3 / 4 : ℝ) * Y ^ (3 / 2 : ℝ) / T ^ 2 = K_e * Y ^ (3 / 2 : ℝ) *
        (T ^ (3 / 4 : ℝ) / T ^ (2 : ℝ)) by rw [Real.rpow_two]; ring, ← Real.rpow_sub hT0]; norm_num
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hseg
  rw [abs_of_nonneg (by linarith : 0 ≤ (3 / 2 : ℝ) - σ₁)] at hle; exact hle.trans_eq (by ring)

private lemma rectInt_taylorMellinIntegrand_eq {n : ℕ} (hn : 1 ≤ n) {Y T : ℝ}
    (hY : 0 < Y) (hT : 0 < T) :
    RiemannZeta.rectInt (taylorMellinIntegrand n Y) (taylorLeftAbscissa n) (3 / 2) (-T) T =
      2 * (Real.pi : ℂ) * I * (((Real.pi / ((n : ℝ) + 3 / 2) * Y : ℝ) : ℂ) - 1) := by
  set σ₁ : ℝ := taylorLeftAbscissa n
  obtain ⟨hσ₁_lo, hσ₁_hi⟩ := taylorLeftAbscissa_bounds n
  let G : ℂ → ℂ := fun s ↦ taylorCompletedFactor n s * (Y : ℂ) ^ s
  have hGd : DifferentiableOn ℂ G {s : ℂ | -1 < s.re} := fun s hs ↦
    ((differentiableAt_taylorCompletedFactor n hs).mul (by
      rw [funext fun z : ℂ ↦ show (Y : ℂ) ^ z = Complex.exp ((Real.log Y : ℂ) * z) by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
          ← Complex.ofReal_log hY.le]]
      exact ((differentiableAt_const _).mul differentiableAt_id).cexp)).differentiableWithinAt
  have hd1 := (Complex.differentiableOn_dslope ((isOpen_lt continuous_const
    Complex.continuous_re).mem_nhds (by simp : (1 : ℂ) ∈ _))).mpr hGd
  have hd0 := (Complex.differentiableOn_dslope ((isOpen_lt continuous_const
    Complex.continuous_re).mem_nhds (by simp : (0 : ℂ) ∈ _))).mpr hGd
  let F_reg : ℂ → ℂ := fun s ↦ dslope G 1 s - dslope G 0 s
  have hrect0 : RiemannZeta.rectInt F_reg σ₁ (3 / 2) (-T) T = 0 :=
    RiemannZeta.rectInt_eq_zero_of_diff (by linarith) (by linarith)
      ((hd1.sub hd0).mono fun z hz ↦ show -1 < z.re by linarith [hz.1.1])
  let S : Set ℂ := Set.uIcc σ₁ (3 / 2) ×ℂ {-T, T} ∪ {σ₁, 3 / 2} ×ℂ Set.uIcc (-T) T
  have hS_ne : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1 ∧ -1 < z.re := fun z hz ↦ by
    simp only [S, mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff,
      uIcc_of_le (by linarith : σ₁ ≤ 3 / 2), uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hz
    rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, _⟩ <;>
      refine ⟨fun h ↦ by simp [h] at *; linarith, fun h ↦ by simp [h] at *; linarith, ?_⟩ <;>
      first | linarith [hre.1] | linarith
  let P : ℂ → ℂ := fun s ↦ (-G 1) * (s - 1)⁻¹ + G 0 * (s - 0)⁻¹
  have hpt : ∀ z ∈ S, F_reg z = taylorMellinIntegrand n Y z + P z := fun z hz ↦ by
    obtain ⟨hz0, hz1, _⟩ := hS_ne z hz; dsimp only [F_reg, P, G]
    rw [dslope_of_ne _ hz1, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      show taylorCompletedFactor n z * (Y : ℂ) ^ z = z * (z - 1) * taylorMellinIntegrand n Y z by
        dsimp only [taylorMellinIntegrand]; rw [taylorCompletedFactor_eq_of_ne n hz0 hz1]; ring]
    field_simp [sub_ne_zero.mpr hz1, sub_ne_zero.mpr hz0, hz0]; ring
  have hC : ∀ a : ℝ, σ₁ < a → a < 3 / 2 → ContinuousOn (fun z : ℂ ↦ (z - (a : ℂ))⁻¹) S :=
    fun a ha0 ha1 ↦ RiemannZeta.continuousOn_rectEdges_inv_sub
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hC1 : ContinuousOn (fun z ↦ (z - 1)⁻¹) S := by simpa using hC 1 (by linarith) (by norm_num)
  have hC0 : ContinuousOn (fun z ↦ (z - 0)⁻¹) S := by simpa using hC 0 (by linarith) (by norm_num)
  have hP_c : ContinuousOn P S := (hC1.const_mul (-G 1)).add (hC0.const_mul (G 0))
  have hI_c : ContinuousOn (taylorMellinIntegrand n Y) S :=
    (((hd1.sub hd0).continuousOn.mono fun z hz ↦ (hS_ne z hz).2.2).sub hP_c).congr fun z hz ↦ by
      change taylorMellinIntegrand n Y z = F_reg z - P z; rw [hpt z hz, add_sub_cancel_right]
  have hrect_s : RiemannZeta.rectInt (fun z ↦ taylorMellinIntegrand n Y z + P z)
      σ₁ (3 / 2) (-T) T = 0 := hrect0 ▸ RiemannZeta.rectInt_congr
    (fun _ hx ↦ (hpt _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)).symm)
    (fun _ hx ↦ (hpt _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)).symm)
    (fun _ hy ↦ (hpt _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)).symm)
    (fun _ hy ↦ (hpt _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)).symm)
  have hrect_P : RiemannZeta.rectInt P σ₁ (3 / 2) (-T) T =
      2 * (Real.pi : ℂ) * I * (-G 1 + G 0) := by
    dsimp only [P]
    rw [RiemannZeta.rectInt_add_continuous (hC1.const_mul (-G 1)) (hC0.const_mul (G 0)),
      RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_const_mul,
      RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp; norm_num) (by simp; linarith)
        (by simp; linarith),
      RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp) (by simp; linarith)
        (by simp; linarith)]; ring
  have hGne : Complex.Gamma ((n : ℂ) + 3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re, div_ofNat_re, re_ofNat]; positivity)
  have hG0 : G 0 = 1 := by
    dsimp only [G, taylorCompletedFactor]
    rw [Function.update_of_ne (by norm_num : (0 : ℂ) ≠ 1), circleZeta_zero]; simp [div_self hGne]
  have hG1 : G 1 = ((Real.pi / ((n : ℝ) + 3 / 2) * Y : ℝ) : ℂ) := by
    dsimp only [G, taylorCompletedFactor]
    have hne : (n : ℂ) + 3 / 2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Function.update_self, Complex.Gamma_add_one (1 : ℂ) one_ne_zero, Complex.Gamma_one,
      mul_one, one_mul, show (1 : ℂ) + (n : ℂ) + 3 / 2 = ((n : ℂ) + 3 / 2) + 1 by ring,
      Complex.Gamma_add_one ((n : ℂ) + 3 / 2) hne, Complex.cpow_one, div_mul_cancel_right₀ hGne]
    push_cast; ring
  have _ := hn; rw [RiemannZeta.rectInt_add_continuous hI_c hP_c, hrect_P, hG0, hG1] at hrect_s
  linear_combination hrect_s

private lemma taylorCircleError_eq_contour_integral {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 1 ≤ Y) :
    (taylorCircleError n Y : ℂ) =
      ((halfChoose n * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) * Y : ℝ) : ℂ) *
        ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ t : ℝ, taylorMellinIntegrand n Y ((taylorLeftAbscissa n : ℂ) + (t : ℂ) * I) * I) := by
  have hY0 : 0 < Y := by linarith
  set w : ℝ := (n : ℝ) + 1 / 2
  have hw0 : 0 < w := by dsimp only [w]; positivity
  have htm (t : ℝ) : circleZeta (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        mellin (circleWeightKernel w) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (Y : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      taylorMellinIntegrand n Y ((3 / 2 : ℂ) + (t : ℂ) * I) := by
    dsimp only [taylorMellinIntegrand]
    rw [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num,
      mellin_circleWeightKernel (by linarith) (by simp), add_assoc _ (w : ℂ) 1,
      show (w : ℂ) + 1 = (n : ℂ) + 3 / 2 by dsimp only [w]; push_cast; ring, ← add_assoc]
  have hsum_eq : ((∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ w : ℝ) : ℂ) = 1 + (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, taylorMellinIntegrand n Y ((3 / 2 : ℂ) + (t : ℂ) * I) := by
    push_cast; rw [tsum_sumTwoSquares_mul_circleWeightKernel_eq_sum hY0,
      tsum_sumTwoSquares_mul_circleWeightKernel_eq_integral hw0
        (by norm_num : (1 : ℝ) < 3 / 2) hY0]
    congr 2; exact integral_congr_ae (Eventually.of_forall htm)
  have hint_R : Integrable fun t : ℝ ↦
      taylorMellinIntegrand n Y ((3 / 2 : ℂ) + (t : ℂ) * I) * I :=
    ((integrable_circleZeta_mul_mellin_circleWeightKernel hw0
      (by norm_num : (1 : ℝ) < 3 / 2) hY0).mul_const I).congr
      (Eventually.of_forall fun t ↦ congrArg (· * I) (htm t))
  have hint_L := integrable_taylorMellinIntegrand_left hn hY0
  have hbot' : Tendsto (fun T : ℝ ↦ ∫ x in (taylorLeftAbscissa n)..(3 / 2 : ℝ),
      taylorMellinIntegrand n Y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    (tendsto_horiz_taylorMellin_zero hn hY (-1) (by simp)).congr fun T ↦ by simp
  have htop' : Tendsto (fun T : ℝ ↦ ∫ x in (taylorLeftAbscissa n)..(3 / 2 : ℝ),
      taylorMellinIntegrand n Y ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) :=
    (tendsto_horiz_taylorMellin_zero hn hY 1 (by simp)).congr fun T ↦ by simp
  have hright : Tendsto (fun T : ℝ ↦ I * ∫ t in (-T)..T, taylorMellinIntegrand n Y
      (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, taylorMellinIntegrand n Y ((3 / 2 : ℂ) + (t : ℂ) * I) * I)) :=
    (intervalIntegral_tendsto_integral hint_R tendsto_neg_atTop_atBot tendsto_id).congr fun T ↦ by
      simp only [id_eq, show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num]
      rw [intervalIntegral.integral_mul_const, mul_comm]
  have hleft : Tendsto (fun T : ℝ ↦ I * ∫ t in (-T)..T, taylorMellinIntegrand n Y
      ((taylorLeftAbscissa n : ℂ) + (t : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, taylorMellinIntegrand n Y ((taylorLeftAbscissa n : ℂ) + (t : ℂ) * I) * I)) :=
    (intervalIntegral_tendsto_integral hint_L tendsto_neg_atTop_atBot tendsto_id).congr fun T ↦ by
      simp only [id_eq]; rw [intervalIntegral.integral_mul_const, mul_comm]
  have hident := tendsto_nhds_unique (((hbot'.sub htop').add hright).sub hleft :
      Tendsto (fun T : ℝ ↦ RiemannZeta.rectInt (taylorMellinIntegrand n Y)
        (taylorLeftAbscissa n) (3 / 2) (-T) T) atTop (𝓝 _))
    (tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦
      (rectInt_taylorMellinIntegrand_eq hn hY0 hT).symm))
  rw [sub_zero, zero_add] at hident
  have hpi_ne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hdiv := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * z) hident
  rw [← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul, mul_sub] at hdiv
  have hR_rew : (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t : ℝ, taylorMellinIntegrand n Y
      ((3 / 2 : ℂ) + (t : ℂ) * I) * I = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        taylorMellinIntegrand n Y ((3 / 2 : ℂ) + (t : ℂ) * I) := by
    rw [integral_mul_const, mul_comm (∫ t : ℝ, _), ← mul_assoc]; congr 1
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hR_rew] at hdiv
  rw [show (taylorCircleError n Y : ℂ) =
      ((halfChoose n * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) * Y : ℝ) : ℂ) *
        (((∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ w : ℝ) : ℂ) -
          ((Real.pi / ((n : ℝ) + 3 / 2) * Y : ℝ) : ℂ)) by
      rw [taylorCircleError_def, taylorCircleSum_eq_mul_sum_one_sub hY0,
        taylorCircleCoeff_eq_mul_pi_div n]; push_cast; ring, hsum_eq]
  congr 1; linear_combination hdiv

/-! ### 3. Bessel–Hankel Bound ($n = 1$), Uniform Gamma Ratio ($n \ge 2$), and Lemma 2 -/

private lemma mul_rpow_neg_half_eq_sqrt {Y : ℝ} (hY : 0 < Y) :
    Y * Y ^ (-(1 / 2 : ℝ)) = Real.sqrt Y := by
  nth_rw 1 [← Real.rpow_one Y]; rw [← Real.rpow_add hY, Real.sqrt_eq_rpow]; norm_num

private lemma abs_taylorCircleError_one_large_Y :
    ∃ C > 0, ∀ {Y : ℝ}, 1 ≤ Y → |taylorCircleError 1 Y| ≤ C * (1 / 2 : ℝ) ^ 1 * Real.sqrt Y := by
  obtain ⟨C_H, hC_H, hHankel⟩ :=
    Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (by norm_num : (-1 / 2 : ℝ) < 5 / 2)
  let c₀ : ℝ := 3 / (4 * Real.sqrt Real.pi)
  let P : ℝ := (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  let B : ℝ := ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  let K : ℝ := c₀ * C_H * P * B
  refine ⟨Real.sqrt 2 * K + 1, by positivity, fun {Y} hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  let σ : ℝ := -(1 / 8 : ℝ)
  have hs_nint : ∀ t : ℝ, ∀ k : ℤ, (σ : ℂ) + (t : ℂ) * I ≠ (k : ℂ) := fun t k hk ↦
    taylorLeftAbscissa_not_int 1 k (by
      have := congrArg Complex.re hk
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, intCast_re] at this
      dsimp only [σ] at this; simpa [taylorLeftAbscissa] using this)
  have hG52 : Complex.Gamma (5 / 2 : ℂ) = ((3 * Real.sqrt Real.pi / 4 : ℝ) : ℂ) := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; congr 1; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint_t : ∀ t : ℝ, taylorMellinIntegrand 1 Y ((σ : ℂ) + (t : ℂ) * I) = (c₀ : ℂ) *
      ∑' m : ℕ, ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
        besselMellinKernel (5 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y)
          ((σ : ℂ) + (t : ℂ) * I) := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hpi_pow : (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (5 / 2 : ℂ) =
        (c₀ : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) ^ s := by
      have hsq : ((Real.pi ^ 2 : ℝ) : ℂ) ^ s = (Real.pi : ℂ) ^ (2 * s) := by
        rw [show ((Real.pi ^ 2 : ℝ) : ℂ) = (Real.pi : ℂ) * (Real.pi : ℂ) by push_cast; ring,
          Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le Real.pi_pos.le,
          ← Complex.cpow_add _ _ hpi_ne, two_mul]
      have hc0 : ((3 * Real.sqrt Real.pi / 4 : ℝ) : ℂ) / (Real.pi : ℂ) = (c₀ : ℂ) := by
        rw [← Complex.ofReal_div]; congr 1; dsimp only [c₀]
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
        linarith [Real.mul_self_sqrt Real.pi_pos.le]
      rw [hG52, sub_eq_add_neg, Complex.cpow_add _ _ hpi_ne, Complex.cpow_neg_one,
        ← div_eq_mul_inv, ← hsq, ← hc0]; ring
    have hrew : taylorMellinIntegrand 1 Y s = (c₀ : ℂ) *
        (circleZeta (1 - s) * (Complex.Gamma (1 - s) / Complex.Gamma (s + 5 / 2) *
          (((Real.pi ^ 2 : ℝ) : ℂ) ^ s * (Y : ℂ) ^ s))) := by
      dsimp only [taylorMellinIntegrand]; simp only [Nat.cast_one]
      rw [add_assoc s 1 (3 / 2), show (1 : ℂ) + 3 / 2 = 5 / 2 by norm_num,
        show circleZeta s * (Complex.Gamma s * Complex.Gamma (5 / 2 : ℂ) /
            Complex.Gamma (s + 5 / 2)) * (Y : ℂ) ^ s = (Complex.Gamma s * circleZeta s) *
          Complex.Gamma (5 / 2 : ℂ) / Complex.Gamma (s + 5 / 2) * (Y : ℂ) ^ s by ring,
        gamma_mul_circleZeta_of_not_int (hs_nint t),
        show (Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (1 - s) * circleZeta (1 - s) *
          Complex.Gamma (5 / 2 : ℂ) / Complex.Gamma (s + 5 / 2) * (Y : ℂ) ^ s =
          ((Real.pi : ℂ) ^ (2 * s - 1) * Complex.Gamma (5 / 2 : ℂ)) * (circleZeta (1 - s) *
            (Complex.Gamma (1 - s) / Complex.Gamma (s + 5 / 2) * (Y : ℂ) ^ s)) by ring,
        hpi_pow]; ring
    rw [hrew, circleZeta_eq_LSeries (s := 1 - s) (by simp [s, σ]), ← tsum_mul_right]
    congr 1; refine tsum_congr fun m ↦ ?_
    have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [besselMellinKernel_def, show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by norm_num,
      show ((m + 1 : ℕ) : ℂ) ^ (-(1 - s)) = ((m + 1 : ℕ) : ℂ) ^ s / ((m + 1 : ℕ) : ℂ) by
        rw [show -(1 - s) = s + (-1 : ℂ) by ring, Complex.cpow_add _ _
          (Nat.cast_ne_zero.mpr (by omega)), Complex.cpow_neg_one, div_eq_mul_inv],
      ← show ((Real.pi ^ 2 : ℝ) : ℂ) ^ s * ((m + 1 : ℕ) : ℂ) ^ s * (Y : ℂ) ^ s =
          ((Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y : ℝ) : ℂ) ^ s by
        rw [← Complex.ofReal_natCast (m + 1),
          ← Complex.mul_cpow_ofReal_nonneg (sq_nonneg Real.pi) hm0.le, ← Complex.ofReal_mul,
          ← Complex.mul_cpow_ofReal_nonneg (by positivity) hY0.le, ← Complex.ofReal_mul]]; ring
  let F : ℕ → ℝ → ℂ := fun m t ↦ ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
    (besselMellinKernel (5 / 2) (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y)
      ((σ : ℂ) + (t : ℂ) * I) * I)
  have hF_int : ∀ m : ℕ, Integrable (F m) := fun m ↦
    (besselMellinKernel_verticalIntegrable_of_lt_one (w := 5 / 2)
      (u := Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) (σ := σ) (by norm_num) (by positivity)
      (by dsimp [σ]; norm_num) (by dsimp [σ]; norm_num)).const_mul _
  have hF_sum : Summable fun m : ℕ ↦ ∫ t : ℝ, ‖F m t‖ := by
    have hF_n : ∀ m : ℕ, ∀ t : ℝ, ‖F m t‖ =
        ((sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (9 / 8 : ℝ)) * ((Real.pi ^ 2 * Y) ^ σ *
          ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * I)) /
            Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) + ((5 / 2 : ℝ) : ℂ))‖) := fun m t ↦ by
      have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hu0 : 0 < Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y := by positivity
      dsimp only [F]
      rw [besselMellinKernel_def, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
        norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
        show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp,
        show Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y = (Real.pi ^ 2 * Y) * ((m + 1 : ℕ) : ℝ) by ring,
        Real.mul_rpow (by positivity) hm0.le, show σ = -(1 / 8 : ℝ) from rfl, Real.rpow_neg hm0.le,
        show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hm0, Real.rpow_one]
      field_simp [hm0.ne']
    exact ((summable_sumTwoSquares_div_rpow (by norm_num : (1 : ℝ) < 9 / 8)).mul_right
      ((Real.pi ^ 2 * Y) ^ σ * ∫ t : ℝ, ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) + ((5 / 2 : ℝ) : ℂ))‖)).congr fun m ↦ by
      simp_rw [hF_n m]; rw [integral_const_mul, integral_const_mul]
  let term : ℕ → ℂ := fun m ↦ ((sumTwoSquares (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
    (((Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) ^ (-(1 / 4 : ℝ)) * Real.besselJ (5 / 2)
      (2 * Real.sqrt (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y)) : ℝ) : ℂ)
  have hcontour_eq : (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ t : ℝ, taylorMellinIntegrand 1 Y ((taylorLeftAbscissa 1 : ℂ) + (t : ℂ) * I) * I =
      (c₀ : ℂ) * ∑' m : ℕ, term m := by
    have hrew_int : ∫ t : ℝ, taylorMellinIntegrand 1 Y ((σ : ℂ) + (t : ℂ) * I) * I =
        (c₀ : ℂ) * ∫ t : ℝ, ∑' m : ℕ, F m t := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [hint_t t, mul_assoc]; congr 1
      rw [← tsum_mul_right]; refine tsum_congr fun m ↦ ?_; dsimp only [F]; ring
    rw [show taylorLeftAbscissa 1 = σ by simp [taylorLeftAbscissa, σ], hrew_int,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
      mul_left_comm, ← tsum_mul_left]
    congr 1; refine tsum_congr fun m ↦ ?_; dsimp only [F, term]
    rw [integral_const_mul, mul_left_comm, besselMellin_residue_shift (w := 5 / 2)
      (u := Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) * Y) (σ := σ) (by norm_num) (by positivity)
      (by dsimp [σ]; norm_num) (by dsimp [σ]; norm_num)]; norm_num
  have hterm_le : ∀ m : ℕ, ‖term m‖ ≤ (C_H * P * Y ^ (-(1 / 2 : ℝ))) *
      ((sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := fun m ↦ by
    have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    set u : ℝ := ((m + 1 : ℕ) : ℝ) * Y
    set r : ℝ := (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hY
    have hu0 : 0 < u := by positivity
    have hsqrt_eq : 2 * Real.sqrt (Real.pi ^ 2 * u) = 2 * Real.pi * Real.sqrt u := by
      rw [Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]; ring
    have harg_ge1 : 1 ≤ 2 * Real.sqrt (Real.pi ^ 2 * u) := by
      rw [hsqrt_eq]; have : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu1
      nlinarith [Real.two_le_pi]
    have hJ := hHankel _ harg_ge1
    rw [hsqrt_eq, Real.mul_rpow (by positivity) (Real.sqrt_nonneg u), Real.sqrt_eq_rpow u,
      ← Real.rpow_mul hu0.le] at hJ
    have hpow_u : (Real.pi ^ 2 * u) ^ (-(1 / 4 : ℝ)) * u ^ ((1 / 2 : ℝ) * -(1 / 2 : ℝ)) =
        (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (sq_nonneg Real.pi) hu0.le, mul_assoc, ← Real.rpow_add hu0]; norm_num
    dsimp only [term]
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      mul_assoc (Real.pi ^ 2) ((m + 1 : ℕ) : ℝ) Y]
    change r * ((Real.pi ^ 2 * u) ^ (-(1 / 4 : ℝ)) *
      |Real.besselJ (5 / 2) (2 * Real.sqrt (Real.pi ^ 2 * u))|) ≤ _
    rw [hsqrt_eq, Real.sqrt_eq_rpow u]
    have hJ' : r * ((Real.pi ^ 2 * u) ^ (-(1 / 4 : ℝ)) *
        |Real.besselJ (5 / 2) (2 * Real.pi * u ^ (1 / 2 : ℝ))|) ≤ r * ((Real.pi ^ 2 * u) ^
          (-(1 / 4 : ℝ)) * (C_H * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
            u ^ ((1 / 2 : ℝ) * -(1 / 2 : ℝ))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by positivity)) (by positivity)
    refine hJ'.trans_eq ?_
    rw [show r * ((Real.pi ^ 2 * u) ^ (-(1 / 4 : ℝ)) * (C_H * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        u ^ ((1 / 2 : ℝ) * -(1 / 2 : ℝ))))) = C_H * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ((Real.pi ^ 2 * u) ^ (-(1 / 4 : ℝ)) * u ^ ((1 / 2 : ℝ) * -(1 / 2 : ℝ))) * r by ring, hpow_u]
    dsimp only [r, u, P]
    rw [Real.mul_rpow hm0.le hY0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hm0, Real.rpow_one, Real.rpow_neg hm0.le]; ring
  have hmaj := (summable_sumTwoSquares_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
    (C_H * P * Y ^ (-(1 / 2 : ℝ)))
  have hser := Summable.of_norm_bounded hmaj hterm_le
  have htsum_bd : ‖∑' m : ℕ, term m‖ ≤ C_H * P * B * Y ^ (-(1 / 2 : ℝ)) :=
    (norm_tsum_le_tsum_norm hser.norm).trans ((hser.norm.tsum_le_tsum hterm_le hmaj).trans_eq
      (by rw [tsum_mul_left]; dsimp only [B]; ring))
  rw [← Real.norm_eq_abs, ← Complex.norm_real (taylorCircleError 1 Y),
    taylorCircleError_eq_contour_integral le_rfl hY, hcontour_eq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, two_rpow_half_sub_nat 1, pow_one, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos hY0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_halfChoose_le 1) (by positivity)) hY0.le)
    (mul_le_mul_of_nonneg_left htsum_bd hc₀) (mul_nonneg hc₀ (norm_nonneg _))
    (by positivity)).trans ?_
  rw [show 1 * (Real.sqrt 2 * (1 / 2 : ℝ)) * Y * (c₀ * (C_H * P * B * Y ^ (-(1 / 2 : ℝ)))) =
      (Real.sqrt 2 * K) * (1 / 2 : ℝ) * (Y * Y ^ (-(1 / 2 : ℝ))) by dsimp only [K]; ring,
    mul_rpow_neg_half_eq_sqrt hY0]
  gcongr; linarith

private lemma halfChoose_succ (k : ℕ) :
    halfChoose (k + 1) = halfChoose k * (((k : ℝ) - 1 / 2) / ((k + 1 : ℕ) : ℝ)) := by
  have hsucc : Ring.choose (1 / 2 : ℝ) (k + 1) =
      Ring.choose (1 / 2 : ℝ) k * ((1 / 2 : ℝ) - k) / ((k + 1 : ℕ) : ℝ) := by
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_natCast,
      Polynomial.smeval_X, Nat.factorial_succ, Nat.cast_mul]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp
  rw [halfChoose, halfChoose, pow_succ', hsucc]; ring

private lemma gamma_ratio_le_two {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |halfChoose n| * ‖Complex.Gamma ((n : ℂ) + 3 / 2)‖ /
        ‖Complex.Gamma (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I)‖ ≤
      |halfChoose 2| * ‖Complex.Gamma ((2 : ℂ) + 3 / 2)‖ /
        ‖Complex.Gamma ((3 : ℂ) + (t : ℂ) * I)‖ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkne : ((k : ℂ) + 3 / 2) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1ne : (((k + 1 : ℕ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hG_num : ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) + 3 / 2)‖ =
        ((k : ℝ) + 3 / 2) * ‖Complex.Gamma ((k : ℂ) + 3 / 2)‖ := by
      rw [show ((k + 1 : ℕ) : ℂ) + 3 / 2 = ((k : ℂ) + 3 / 2) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hkne, norm_mul, show (k : ℂ) + 3 / 2 =
          (((k : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hG_den : ‖Complex.Gamma (((k + 2 : ℕ) : ℂ) + (t : ℂ) * I)‖ =
        ‖((k + 1 : ℕ) : ℂ) + (t : ℂ) * I‖ * ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) + (t : ℂ) * I)‖ := by
      rw [show ((k + 2 : ℕ) : ℂ) + (t : ℂ) * I = (((k + 1 : ℕ) : ℂ) + (t : ℂ) * I) + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hk1ne, norm_mul]
    have hch : |halfChoose (k + 1)| = |halfChoose k| * (((k : ℝ) - 1 / 2) / ((k + 1 : ℕ) : ℝ)) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hnn : 0 ≤ ((k : ℝ) - 1 / 2) / ((k + 1 : ℕ) : ℝ) :=
        div_nonneg (by linarith) (by positivity)
      rw [halfChoose_succ, abs_mul, abs_of_nonneg hnn]
    have hnorm_ge : ((k + 1 : ℕ) : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ) + (t : ℂ) * I‖ :=
      (le_abs_self _).trans
        (by simpa using Complex.abs_re_le_norm (((k + 1 : ℕ) : ℂ) + (t : ℂ) * I))
    have hstep_le : (((k : ℝ) - 1 / 2) * ((k : ℝ) + 3 / 2)) /
        (((k + 1 : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℂ) + (t : ℂ) * I‖) ≤ 1 := by
      have hk10 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_one (by positivity)]
      exact (show ((k : ℝ) - 1 / 2) * ((k : ℝ) + 3 / 2) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
        by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]).trans
        (mul_le_mul_of_nonneg_left hnorm_ge hk10.le)
    rw [show |halfChoose (k + 1)| * ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) + 3 / 2)‖ /
          ‖Complex.Gamma (((k + 2 : ℕ) : ℂ) + (t : ℂ) * I)‖ =
        (|halfChoose k| * ‖Complex.Gamma ((k : ℂ) + 3 / 2)‖ /
          ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) + (t : ℂ) * I)‖) *
        ((((k : ℝ) - 1 / 2) * ((k : ℝ) + 3 / 2)) / (((k + 1 : ℕ) : ℝ) *
          ‖((k + 1 : ℕ) : ℂ) + (t : ℂ) * I‖)) by rw [hch, hG_num, hG_den]; ring]
    exact ((mul_le_mul_of_nonneg_left hstep_le (by positivity)).trans_eq (mul_one _)).trans ih

private lemma integrable_gamma_three_halves_div_three :
    Integrable fun t : ℝ ↦
      ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * I) / Complex.Gamma ((3 : ℂ) + (t : ℂ) * I)‖ := by
  refine (besselMellinKernel_verticalIntegrable_of_lt_one (w := 7 / 2) (u := 1)
    (σ := -(1 / 2 : ℝ)) (by norm_num) one_pos (by norm_num) (by norm_num)).norm.congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [besselMellinKernel_def, norm_mul, Complex.norm_I, mul_one, Complex.ofReal_one,
    Complex.one_cpow, mul_one, norm_div, norm_div]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [show (1 : ℂ) - (-(1 / 2 : ℂ) + (t : ℂ) * I) = ((3 / 2 : ℝ) : ℂ) - (t : ℂ) * I by
      push_cast; ring, Complex.norm_Gamma_sub_mul_I,
    show (-(1 / 2 : ℂ) + (t : ℂ) * I) + (7 / 2 : ℂ) = (3 : ℂ) + (t : ℂ) * I by ring]
  norm_num

private lemma abs_taylorCircleError_ge_two_large_Y :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {Y : ℝ}, 1 ≤ Y →
      |taylorCircleError n Y| ≤ C * (1 / 2 : ℝ) ^ n * Real.sqrt Y := by
  let B : ℝ := ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  let I_G : ℝ := ∫ t : ℝ,
    ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * I) / Complex.Gamma ((3 : ℂ) + (t : ℂ) * I)‖
  have hIG : 0 ≤ I_G := integral_nonneg fun _ ↦ norm_nonneg _
  let M₀ : ℝ := Real.pi ^ (-2 : ℝ) * B * (|halfChoose 2| * ‖Complex.Gamma ((2 : ℂ) + 3 / 2)‖)
  let C₂ : ℝ := Real.sqrt 2 * (2 * Real.pi)⁻¹ * (M₀ * I_G) + 1
  refine ⟨C₂, by dsimp only [C₂, M₀]; positivity, fun {n} hn {Y} hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  have hn1 : 1 ≤ n := by omega
  have hsig : taylorLeftAbscissa n = -(1 / 2 : ℝ) := by
    simp [taylorLeftAbscissa, show n ≠ 1 by omega]
  let g : ℝ → ℂ := fun t ↦
    (halfChoose n : ℂ) * (taylorMellinIntegrand n Y ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) * I)
  have hpt : ∀ t : ℝ, ‖g t‖ ≤ (M₀ * Y ^ (-(1 / 2 : ℝ))) * ‖Complex.Gamma ((3 / 2 : ℂ) +
      (t : ℂ) * I) / Complex.Gamma ((3 : ℂ) + (t : ℂ) * I)‖ := fun t ↦ by
    set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s]
    have hs_nint : ∀ k : ℤ, s ≠ (k : ℂ) := fun k hk ↦ taylorLeftAbscissa_not_int n k (by
      rw [hsig]; have := congrArg Complex.re hk; simp only [hs_re, intCast_re] at this; exact this)
    have hZ : ‖circleZeta (1 - s)‖ ≤ B :=
      norm_circleZeta_le_tsum (by norm_num) (by simp [hs_re]; norm_num)
    have hpi_norm : ‖(Real.pi : ℂ) ^ (2 * s - 1)‖ = Real.pi ^ (-2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; simp [hs_re]; norm_num
    have hY_norm : ‖(Y : ℂ) ^ s‖ = Y ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, hs_re]
    have hG1s : ‖Complex.Gamma (1 - s)‖ = ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * I)‖ := by
      rw [show 1 - s = ((3 / 2 : ℝ) : ℂ) - (t : ℂ) * I by dsimp only [s]; push_cast; ring,
        Complex.norm_Gamma_sub_mul_I]; norm_num
    have hGs_eq : s + (n : ℂ) + 3 / 2 = ((n + 1 : ℕ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    have hrew : g t = (halfChoose n : ℂ) * ((Real.pi : ℂ) ^ (2 * s - 1) * circleZeta (1 - s) *
        (Complex.Gamma (1 - s) * (Complex.Gamma ((n : ℂ) + 3 / 2) /
          Complex.Gamma (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I))) * (Y : ℂ) ^ s) * I := by
      dsimp only [g, taylorMellinIntegrand]
      rw [← hGs_eq, show circleZeta s * (Complex.Gamma s * Complex.Gamma ((n : ℂ) + 3 / 2) /
            Complex.Gamma (s + (n : ℂ) + 3 / 2)) * (Y : ℂ) ^ s = (Complex.Gamma s * circleZeta s) *
          (Complex.Gamma ((n : ℂ) + 3 / 2) / Complex.Gamma (s + (n : ℂ) + 3 / 2)) *
            (Y : ℂ) ^ s by ring, gamma_mul_circleZeta_of_not_int hs_nint]; ring
    rw [hrew, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_mul, hpi_norm, hY_norm, norm_mul, norm_div, hG1s]
    have hrat := gamma_ratio_le_two hn t
    rw [show |halfChoose n| * (Real.pi ^ (-2 : ℝ) * ‖circleZeta (1 - s)‖ *
          (‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * I)‖ * (‖Complex.Gamma ((n : ℂ) + 3 / 2)‖ /
            ‖Complex.Gamma (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I)‖)) * Y ^ (-(1 / 2 : ℝ))) =
        Real.pi ^ (-2 : ℝ) * ‖circleZeta (1 - s)‖ * (|halfChoose n| *
          ‖Complex.Gamma ((n : ℂ) + 3 / 2)‖ / ‖Complex.Gamma (((n + 1 : ℕ) : ℂ) + (t : ℂ) * I)‖) *
          ‖Complex.Gamma ((3 / 2 : ℂ) + (t : ℂ) * I)‖ * Y ^ (-(1 / 2 : ℝ)) by ring]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hZ (by positivity)) hrat (by positivity) (by positivity))
      (norm_nonneg _)) (by positivity)).trans_eq ?_
    rw [norm_div]; dsimp only [M₀]; ring
  have hint_le : ‖∫ t : ℝ, g t‖ ≤ (M₀ * I_G) * Y ^ (-(1 / 2 : ℝ)) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_gamma_three_halves_div_three.const_mul (M₀ * Y ^ (-(1 / 2 : ℝ))))
      (Eventually.of_forall hpt)).trans_eq (by rw [integral_const_mul]; dsimp only [I_G]; ring))
  have hfac : (taylorCircleError n Y : ℂ) =
      (((2 : ℝ) ^ ((1 / 2 : ℝ) - n) * Y : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t : ℝ, g t) := by
    rw [taylorCircleError_eq_contour_integral hn1 hY, hsig]; dsimp only [g]
    rw [integral_const_mul]; push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real (taylorCircleError n Y), hfac, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, two_rpow_half_sub_nat,
    abs_of_nonneg (by positivity), abs_of_pos hY0, norm_inv, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity))
    (by positivity)).trans ?_
  rw [show Real.sqrt 2 * (1 / 2 : ℝ) ^ n * Y * ((2 * Real.pi)⁻¹ * (M₀ * I_G * Y ^ (-(1 / 2 : ℝ)))) =
      (Real.sqrt 2 * (2 * Real.pi)⁻¹ * (M₀ * I_G)) * (1 / 2 : ℝ) ^ n * (Y * Y ^ (-(1 / 2 : ℝ))) by
    ring, mul_rpow_neg_half_eq_sqrt hY0]; gcongr; dsimp only [C₂]; linarith

/-- **Lemma 2** (`main.tex`, ``, lines 626–636): uniform bound
$|R_n(Y)| \le C \cdot 2^{-n} \sqrt{Y}$ for all integers $n \ge 1$ and $Y > 0$. -/
theorem exists_abs_taylorCircleError_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {Y : ℝ}, 0 < Y →
      |taylorCircleError n Y| ≤ C * (1 / 2 : ℝ) ^ n * Real.sqrt Y := by
  obtain ⟨C₁, _, h1⟩ := abs_taylorCircleError_one_large_Y
  obtain ⟨C₂, _, h2⟩ := abs_taylorCircleError_ge_two_large_Y
  let C : ℝ := max ((1 + Real.pi) * Real.sqrt 2) (max C₁ C₂) + 1
  refine ⟨C, by positivity, fun {n} hn {Y} hY ↦ ?_⟩
  rcases lt_or_ge Y 1 with hY1 | hY1
  · exact (abs_taylorCircleError_small_Y hn hY hY1).trans
      (by gcongr; exact (le_max_left _ _).trans (by dsimp only [C]; linarith))
  · rcases eq_or_ne n 1 with rfl | hn1
    · refine (h1 hY1).trans ?_; gcongr
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C]; linarith)
    · refine (h2 (by omega) hY1).trans ?_; gcongr
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C]; linarith)

/-! ### 4. Sawtooth Bound, Proposition 1 (``), and Logarithmic Upper Bound -/

private lemma rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

/-- Uniform trivial bound (`main.tex`, line 1603): $|x^{-2} T(x^2)| \le C$ for all $x \ge 1$. -/
theorem abs_inv_sq_mul_sawtoothCircleSum_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| ≤ C := by
  refine ⟨9 / 2, by norm_num, fun x hx ↦ ?_⟩; have hx0 : 0 < x := by linarith
  have hT_le : |sawtoothCircleSum (x ^ 2)| ≤ (9 / 2) * x ^ 2 := by
    rw [sawtoothCircleSum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun m ↦ (sumTwoSquares m : ℝ) * (1 / 2 : ℝ)) fun m _ ↦ ?_).trans
        ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_sawtoothPsi_le_half _) (Nat.cast_nonneg _)
    · rw [← Finset.sum_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (sum_sumTwoSquares_le (by nlinarith))
        (by norm_num)).trans_eq (by ring)
  rw [abs_mul, rpow_neg_two hx0.le, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
  exact (mul_le_mul_of_nonneg_left hT_le (by positivity)).trans_eq (by field_simp [hx0.ne'])

private lemma normalizedCyganError_eq_circleWeightedError_add {x : ℝ} (hx : 1 ≤ x) :
    normalizedCyganError x = 2 * Real.sqrt 2 * circleWeightedError (x ^ 2) -
      2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2) +
      2 * x ^ (-2 : ℝ) * ∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx; have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have hS_sum := summable_taylorCircleSum hx0
  have hc_sum := summable_taylorCircleCoeff.mul_right (x ^ 4)
  have hE_sum : Summable fun n : ℕ ↦ taylorCircleError n (x ^ 2) :=
    (hS_sum.sub hc_sum).congr fun n ↦ by rw [taylorCircleError_def, hx4]
  have htsum_eq : (∑' n : ℕ, taylorCircleSum n (x ^ 2)) - (∑' n : ℕ, taylorCircleCoeff n) * x ^ 4 =
      taylorCircleError 0 (x ^ 2) + ∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2) := by
    rw [← tsum_mul_right, ← hS_sum.tsum_sub hc_sum, ← hE_sum.tsum_eq_zero_add]
    exact tsum_congr fun n ↦ by rw [taylorCircleError_def, hx4]
  rw [normalizedCyganError_def, cyganKoranyiError_def, show 2 * 1 + 2 = 4 by norm_num,
    volume_real_cyganKoranyiUnitBall_one, ← two_mul_tsum_taylorCircleCoeff,
    cyganKoranyiCount_one_eq hx0, show 2 * (∑' n : ℕ, taylorCircleSum n (x ^ 2)) -
        2 * sawtoothCircleSum (x ^ 2) - 2 * (∑' n : ℕ, taylorCircleCoeff n) * x ^ 4 =
      2 * ((∑' n : ℕ, taylorCircleSum n (x ^ 2)) - (∑' n : ℕ, taylorCircleCoeff n) * x ^ 4) -
        2 * sawtoothCircleSum (x ^ 2) by ring, htsum_eq, taylorCircleError_zero (sq_pos_of_pos hx0),
    rpow_neg_two hx0.le]
  field_simp [hx0.ne']; ring

private lemma exists_abs_tail_taylorCircleError_le :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x →
      |2 * x ^ (-2 : ℝ) * ∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2)| ≤ C * x⁻¹ := by
  obtain ⟨C, _, hR⟩ := exists_abs_taylorCircleError_le
  refine ⟨2 * C, by positivity, fun {x} hx ↦ ?_⟩; have hx0 : 0 < x := by linarith
  have hmaj : Summable fun n : ℕ ↦ (C * x / 2) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hpt : ∀ n : ℕ, ‖taylorCircleError (n + 1) (x ^ 2)‖ ≤ (C * x / 2) * (1 / 2 : ℝ) ^ n := by
    intro n; rw [Real.norm_eq_abs]
    exact (hR (Nat.succ_pos n) (sq_pos_of_pos hx0)).trans_eq
      (by rw [Real.sqrt_sq hx0.le, pow_succ']; ring)
  have hser := Summable.of_norm_bounded hmaj hpt
  have htsum_bd : |∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2)| ≤ C * x := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hser.norm).trans ((hser.norm.tsum_le_tsum hpt hmaj).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring))
  rw [abs_mul, abs_mul, abs_of_pos two_pos, rpow_neg_two hx0.le,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
  exact (mul_le_mul_of_nonneg_left htsum_bd (by positivity)).trans_eq (by field_simp [hx0.ne'])

/-- **Proposition 1** (`main.tex`, ``, lines 306–323, 708–753): truncated Voronoi
cosine expansion for the normalized error term $\widehat{\mathcal{E}}_1(x) = \mathcal{E}_1(x)/x^2$
on the dyadic interval $X \le x \le 2X$. -/
theorem exists_normalizedCyganError_voronoi_expansion {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {X x : ℝ}, 1 ≤ X → X ≤ x → x ≤ 2 * X →
      |normalizedCyganError x -
          (-(Real.sqrt 2 / Real.pi) *
              ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
                (sumTwoSquares m : ℝ) / (m : ℝ) *
                  Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x) -
            2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))| ≤
        C * X ^ (-1 + ε) := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨C_v, hC_v, hvor⟩ := exists_circleWeightedError_voronoi_approx
    hδ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  obtain ⟨C_t, hC_t, htail⟩ := exists_abs_tail_taylorCircleError_le
  refine ⟨2 * Real.sqrt 2 * C_v + C_t, by positivity, fun {X x} hX hXx hxX ↦ ?_⟩
  have hx1 : 1 ≤ x := hX.trans hXx
  have hX0 : 0 < X := zero_lt_one.trans_le hX; have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hv := hvor (by nlinarith : 1 ≤ x ^ 2) (by nlinarith : (1 / 4 : ℝ) * x ^ 2 ≤ X ^ 2)
    (by nlinarith : X ^ 2 ≤ 1 * x ^ 2)
  let S : ℝ := ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)
  rw [show ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (sumTwoSquares m : ℝ) / (m : ℝ) *
        Real.cos (2 * Real.pi * Real.sqrt ((m : ℝ) * x ^ 2)) = S from
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hx0.le, mul_assoc (2 * Real.pi)]] at hv
  have hdiff_eq :
      normalizedCyganError x -
          (-(Real.sqrt 2 / Real.pi) * S - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)) =
        2 * Real.sqrt 2 * (circleWeightedError (x ^ 2) + (1 / (2 * Real.pi)) * S) +
          2 * x ^ (-2 : ℝ) * ∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2) := by
    rw [normalizedCyganError_eq_circleWeightedError_add hx1]; field_simp [Real.pi_ne_zero]; ring
  have hYpow_le : (x ^ 2) ^ (-(1 / 2 : ℝ) + δ) ≤ X ^ (-1 + ε) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
      (by dsimp only [δ]; linarith [min_le_right (ε / 2) (1 / 4)])).trans
      ((by rw [← Real.rpow_two X, ← Real.rpow_mul hX0.le] :
        (X ^ 2) ^ (-(1 / 2 : ℝ) + δ) = X ^ (2 * (-(1 / 2 : ℝ) + δ))).trans_le
        (Real.rpow_le_rpow_of_exponent_le hX
          (by dsimp only [δ]; linarith [min_le_left (ε / 2) (1 / 4)])))
  have hxinv_le : x⁻¹ ≤ X ^ (-1 + ε) := ((inv_le_inv₀ hx0 hX0).mpr hXx).trans
    ((Real.rpow_neg_one X).symm ▸ Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  change |normalizedCyganError x -
      (-(Real.sqrt 2 / Real.pi) * S - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))| ≤ _
  rw [hdiff_eq]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) (htail hx1)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYpow_le hC_v.le)
    (by positivity)) (mul_le_mul_of_nonneg_left hxinv_le hC_t.le)).trans_eq (by ring)

/-- Logarithmic upper bound (`main.tex`, Section 2.2 / Case 3 of Proposition 4):
$|\widehat{\mathcal{E}}_1(x)| \le C (1 + \log x)$ for all $x \ge 1$. -/
theorem exists_abs_normalizedCyganError_le_log :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |normalizedCyganError x| ≤ C * (1 + Real.log x) := by
  obtain ⟨C_R, hC_R, hR⟩ := exists_abs_circleWeightedError_le_log
  obtain ⟨C_T, _, hT⟩ := abs_inv_sq_mul_sawtoothCircleSum_le
  obtain ⟨C_t, hC_t, ht⟩ := exists_abs_tail_taylorCircleError_le
  refine ⟨4 * Real.sqrt 2 * C_R + 2 * C_T + C_t, by positivity, fun x hx ↦ ?_⟩
  have h1log : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have hR_x2 : |circleWeightedError (x ^ 2)| ≤ 2 * C_R * (1 + Real.log x) :=
    (hR (x ^ 2) (by nlinarith)).trans ((mul_le_mul_of_nonneg_left
      (by rw [Real.log_pow]; push_cast; linarith [Real.log_nonneg hx] :
        1 + Real.log (x ^ 2) ≤ 2 * (1 + Real.log x)) hC_R.le).trans_eq (by ring))
  have ht_x : |2 * x ^ (-2 : ℝ) * ∑' n : ℕ, taylorCircleError (n + 1) (x ^ 2)| ≤
      C_t * (1 + Real.log x) := (ht hx).trans (mul_le_mul_of_nonneg_left
    (((one_div x) ▸ div_le_one_of_le₀ hx (by linarith)).trans h1log) hC_t.le)
  have hT_x : |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| ≤ 2 * C_T * (1 + Real.log x) := by
    rw [mul_assoc, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (hT x hx) two_pos.le).trans
      ((le_mul_of_one_le_right (by positivity) h1log).trans_eq (by ring))
  rw [normalizedCyganError_eq_circleWeightedError_add hx]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hR_x2 (by positivity)) hT_x)
    ht_x).trans_eq (by ring)

end Papers.arxiv_2110_10796
