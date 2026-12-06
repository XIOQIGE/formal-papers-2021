module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2103_13619.MoebiusPNT
public import Papers.arxiv_2103_13619.ZetaTotient

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues

/-!
# Cesàro Totient Contour-Shift Asymptotics

This module establishes the unconditional contour-shift asymptotic formulas for the Cesàro Euler
totient sum `Papers.arxiv_2103_13619.totientCesaroSum` and the balanced-word counting sum
`Papers.arxiv_2103_13619.totientTriangleSum`:

* `Papers.arxiv_2103_13619.exists_totientCesaroSum_sub_le`
* `Papers.arxiv_2103_13619.exists_totientCesaroSum_sub_isBigO`
* `Papers.arxiv_2103_13619.exists_totientTriangleSum_sub_isBigO`

The equivalence with `RiemannHypothesis` (Corollary 4, `BalancedWords4.tex:179-187`) lives in
`Papers.arxiv_2103_13619.ZetaTotientRH`.

## Main declarations

* `Papers.arxiv_2103_13619.exists_totientCesaroSum_sub_le`
* `Papers.arxiv_2103_13619.exists_totientCesaroSum_sub_isBigO`
* `Papers.arxiv_2103_13619.exists_totientTriangleSum_sub_isBigO`

## Source correspondence

* `BalancedWords4.tex`, Section 3 (Lemma 6, `BalancedWords4.tex:309-363`,
  and Eq. (7), `BalancedWords4.tex:365-387`).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Finset Set MeasureTheory Metric Asymptotics
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Convexity and Functional-Equation Bounds for `riemannZeta` -/

private lemma ofReal_add_mul_I_re (v t : ℝ) : ((v : ℂ) + (t : ℂ) * I).re = v := by simp
private lemma ofReal_add_mul_I_im (v t : ℝ) : ((v : ℂ) + (t : ℂ) * I).im = t := by simp
private lemma exp_one_lt_three_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (exp_one_lt_three_lt.le.trans hx))

private lemma norm_riemannZeta_le_of_half_le_re_convex {w : ℂ}
    (hre : (1 / 2 : ℝ) ≤ w.re) (him : 2 ≤ |w.im|) :
    ‖riemannZeta w‖ ≤
      8 * (|w.im| + 2) ^ (max (0 : ℝ) (1 - w.re)) * (1 + Real.log (|w.im| + 2)) := by
  have him_pos : 0 < |w.im| := by linarith
  have hlog_nn : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith)
  have hpow_ge1 : 1 ≤ (|w.im| + 2) ^ (max (0 : ℝ) (1 - w.re)) :=
    Real.one_le_rpow (by linarith) (le_max_left _ _)
  rcases le_or_gt (2 : ℝ) w.re with hw2 | hw2
  · have hbd1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
    have hinv1 : 1 / (w.re - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact (hbd1.trans (by linarith : 1 + 1 / (w.re - 1) ≤ 2)).trans (by nlinarith)
  · set N : ℕ := ⌊|w.im|⌋₊
    have hN2 : 2 ≤ N := (Nat.le_floor_iff him_pos.le).mpr him
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN_le : (N : ℝ) ≤ |w.im| := Nat.floor_le him_pos.le
    have hN_lt : |w.im| < (N : ℝ) + 1 := Nat.lt_floor_add_one |w.im|
    have hem := RiemannZeta.norm_riemannZeta_sub_sum_le (by omega : 1 ≤ N)
      (by linarith : 0 < w.re) (abs_pos.mp him_pos)
    have htri := norm_le_norm_sub_add (riemannZeta w) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w))
    set e : ℝ := max (0 : ℝ) (1 - w.re)
    have hN_pow_le : (N : ℝ) ^ e ≤ (|w.im| + 2) ^ e :=
      Real.rpow_le_rpow hN_pos.le (by linarith) (le_max_left _ _)
    have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)‖ ≤
        (|w.im| + 2) ^ e * (1 + Real.log (|w.im| + 2)) := by
      have hh2 : (harmonic N : ℝ) ≤ 1 + Real.log (|w.im| + 2) :=
        (harmonic_le_one_add_log N).trans (by gcongr; linarith)
      have hhar_nn : (0 : ℝ) ≤ (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; positivity
      calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-w)‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-w.re) := Finset.sum_congr rfl fun n hn ↦ by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) ^ e * (1 / (n : ℝ)) := Finset.sum_le_sum fun n hn ↦ by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
            have hn_pos : (0 : ℝ) < n := by linarith
            rw [show (n : ℝ) ^ (-w.re) = (n : ℝ) ^ (1 - w.re) * (1 / (n : ℝ)) by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring]
            exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hn1
              (le_max_right _ _)).trans (Real.rpow_le_rpow hn_pos.le hnN (le_max_left _ _)))
              (div_nonneg zero_le_one hn_pos.le)
        _ = (N : ℝ) ^ e * (harmonic N : ℝ) := by
            rw [← Finset.mul_sum]; congr 1; simp [harmonic_eq_sum_Icc, one_div]
        _ ≤ _ := mul_le_mul hN_pow_le hh2 hhar_nn (by positivity)
    have herr1 : (N : ℝ) ^ (1 - w.re) / |w.im| ≤ (|w.im| + 2) ^ e :=
      (div_le_self (Real.rpow_nonneg hN_pos.le _) (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)).trans hN_pow_le)
    have herr2 : ‖w‖ / w.re * (N : ℝ) ^ (-w.re) ≤ 6 * (|w.im| + 2) ^ e := by
      have hre_abs : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, hw2.le⟩
      have hwn : ‖w‖ ≤ 3 * (N : ℝ) := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
      have hw_div : ‖w‖ / w.re ≤ 6 * (N : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hpow_eq : (N : ℝ) * (N : ℝ) ^ (-w.re) = (N : ℝ) ^ (1 - w.re) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; ring_nf
      exact ((mul_le_mul_of_nonneg_right hw_div (Real.rpow_nonneg hN_pos.le _)).trans_eq
        (by rw [mul_assoc, hpow_eq])).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)).trans hN_pow_le)
        (by norm_num))
    have h7 : 7 * (|w.im| + 2) ^ e ≤ 7 * ((|w.im| + 2) ^ e * (1 + Real.log (|w.im| + 2))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith)) (by norm_num)
    linarith [hem, herr1, herr2, hsum_le, htri, h7]

/-- Convexity bound for `riemannZeta` on the vertical strip `Re z ≥ -1/2`, `|Im z| ≥ 2`. -/
lemma exists_norm_riemannZeta_le_convex :
    ∃ Cζ : ℝ, 0 < Cζ ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ Cζ * (|z.im| + 2) ^ (1 / 2 + max (0 : ℝ) (-z.re)) *
        (1 + Real.log (|z.im| + 2)) := by
  obtain ⟨Cχ, hCχ, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 3 / 2) (by norm_num)
  refine ⟨max 8 (8 * Cχ), by positivity, fun z hz_re hz_im ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith)
  rcases le_or_gt (1 / 2 : ℝ) z.re with hz_half | hz_half
  · have hexp : max (0 : ℝ) (1 - z.re) ≤ 1 / 2 + max (0 : ℝ) (-z.re) :=
      (max_le (by norm_num) (by linarith) : max (0 : ℝ) (1 - z.re) ≤ 1 / 2).trans
        (by linarith [le_max_left (0 : ℝ) (-z.re)])
    exact (norm_riemannZeta_le_of_half_le_re_convex hz_half hz_im).trans (mul_le_mul
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
        (by positivity) (by positivity)) le_rfl (by positivity) (by positivity))
  · set w : ℂ := 1 - z
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_im : |w.im| = |z.im| := by simp [w]
    have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have him0 : w.im = 0 := by simpa [w] using congrArg Complex.im h
      rw [him0, abs_zero] at hw_im; linarith
    have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one; rw [show 1 - w = z by simp [w]] at hfe
    have hχ_bd : ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ ≤
        Cχ * (|z.im| + 2) ^ (1 / 2 - z.re) := by
      have h0 := hχ w hw_lo (by simp [w]; linarith)
      rw [hw_im, show w.re - 1 / 2 = 1 / 2 - z.re by simp only [w, sub_re, one_re]; ring] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith : 1 + |z.im| ≤ |z.im| + 2) (by linarith)) hCχ.le)
    have hζw := norm_riemannZeta_le_of_half_le_re_convex hw_lo (by rwa [hw_im])
    rw [hw_im, show 1 - w.re = z.re by simp [w]] at hζw
    have hexp_eq : (1 / 2 - z.re) + max (0 : ℝ) z.re = 1 / 2 + max (0 : ℝ) (-z.re) := by
      rcases le_total 0 z.re with hz0 | hz0
      · rw [max_eq_right hz0, max_eq_left (neg_nonpos.mpr hz0)]; ring
      · rw [max_eq_left hz0, max_eq_right (neg_nonneg.mpr hz0)]; ring
    rw [hfe, norm_mul]
    calc _ ≤ (Cχ * (|z.im| + 2) ^ (1 / 2 - z.re)) *
            (8 * (|z.im| + 2) ^ (max (0 : ℝ) z.re) * (1 + Real.log (|z.im| + 2))) :=
          mul_le_mul hχ_bd hζw (norm_nonneg _) (by positivity)
      _ = (8 * Cχ) * ((|z.im| + 2) ^ (1 / 2 - z.re) * (|z.im| + 2) ^ (max (0 : ℝ) z.re)) *
            (1 + Real.log (|z.im| + 2)) := by ring
      _ = (8 * Cχ) * (|z.im| + 2) ^ (1 / 2 + max (0 : ℝ) (-z.re)) *
            (1 + Real.log (|z.im| + 2)) := by rw [← Real.rpow_add (by linarith), hexp_eq]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### Section 2: Unconditional Cesàro and Balanced-Word Asymptotics -/

/-- Nonnegativity of `totientCesaroSum x` for `0 ≤ x`. -/
lemma totientCesaroSum_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ totientCesaroSum x := by
  rw [totientCesaroSum_def]
  exact Finset.sum_nonneg fun m hm ↦ mul_nonneg (sub_nonneg.mpr
    ((Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hx))) (Nat.cast_nonneg _)

/-- Elementary cubic upper bound `totientCesaroSum x ≤ x ^ 3` for `0 ≤ x`. -/
lemma totientCesaroSum_le_cube {x : ℝ} (hx : 0 ≤ x) : totientCesaroSum x ≤ x ^ 3 := by
  rw [totientCesaroSum_def]
  calc _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊x⌋₊, x * x := Finset.sum_le_sum fun m hm ↦ by
        have hm_le : (m : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hx)
        exact mul_le_mul (by linarith) ((Nat.cast_le.mpr (Nat.totient_le m)).trans hm_le)
          (Nat.cast_nonneg _) hx
    _ = (⌊x⌋₊ : ℝ) * (x * x) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
    _ ≤ x * (x * x) := mul_le_mul_of_nonneg_right (Nat.floor_le hx) (by positivity)
    _ = _ := by ring

/-- Monotonicity of `totientCesaroSum`. -/
lemma totientCesaroSum_monotone : Monotone totientCesaroSum := fun x y hxy ↦ by
  rw [totientCesaroSum_def, totientCesaroSum_def]
  refine (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (sub_le_sub_right hxy _)
    (Nat.cast_nonneg _)).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans (Nat.floor_mono hxy)⟩)
    fun m hm _ ↦ by
      rw [Finset.mem_Icc] at hm; have hy_nn : 0 ≤ y := by
        by_contra hy; push Not at hy; rw [Nat.floor_of_nonpos hy.le] at hm; omega
      exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr hm.2).trans (Nat.floor_le hy_nn)))
        (Nat.cast_nonneg _))


/-- Mellin integrand `ζ(s - 1) * x^(s + 1) * invZeta s / (s * (s + 1))` for `totientCesaroSum x`. -/
@[expose, nolint defsWithUnderscore] noncomputable def cesaroIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  riemannZeta (s - 1) * (x : ℂ) ^ (s + 1) * invZeta s / (s * (s + 1))

/-- Definitional unfolding of `Papers.arxiv_2103_13619.cesaroIntegrand`. -/
lemma cesaroIntegrand_def (x : ℝ) (s : ℂ) :
    cesaroIntegrand x s = riemannZeta (s - 1) * (x : ℂ) ^ (s + 1) * invZeta s / (s * (s + 1)) := rfl

private lemma cesaroIntegrand_eq_of_ne_one {x : ℝ} {s : ℂ} (hs : s ≠ 1) :
    cesaroIntegrand x s =
      riemannZeta (s - 1) * (x : ℂ) ^ (s + 1) / (riemannZeta s * s * (s + 1)) := by
  rw [cesaroIntegrand, invZeta_eq_inv_riemannZeta hs]; field_simp

private lemma norm_cesaroIntegrand_neg_im {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    ‖cesaroIntegrand x ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ =
      ‖cesaroIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_conj : (σ : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ s := by apply Complex.ext <;> simp [s]
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) ^ (starRingEnd ℂ s + 1) = starRingEnd ℂ ((x : ℂ) ^ (s + 1)) := by
    rw [show starRingEnd ℂ s + 1 = starRingEnd ℂ (s + 1) by simp, Complex.cpow_def_of_ne_zero hx_ne,
      Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal]
  have hinv : invZeta (starRingEnd ℂ s) = starRingEnd ℂ (invZeta s) := by
    rcases eq_or_ne s 1 with hs1 | hs1
    · rw [hs1]; simp [invZeta_def]
    · have hs1' : starRingEnd ℂ s ≠ 1 := fun h ↦ hs1 (by simpa using congrArg (starRingEnd ℂ) h)
      rw [invZeta_eq_inv_riemannZeta hs1, invZeta_eq_inv_riemannZeta hs1', riemannZeta_conj,
        map_inv₀]
  have hζ : riemannZeta (starRingEnd ℂ s - 1) = starRingEnd ℂ (riemannZeta (s - 1)) := by
    rw [show starRingEnd ℂ s - 1 = starRingEnd ℂ (s - 1) by simp, riemannZeta_conj]
  rw [hs_conj, show cesaroIntegrand x (starRingEnd ℂ s) = starRingEnd ℂ (cesaroIntegrand x s) by
    simp only [cesaroIntegrand, hζ, hpow, hinv, map_div₀, map_mul, map_add, map_one],
    Complex.norm_conj]

private lemma rpow_add_two_mul_log_div_sq_le_of_pos {α δ t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 16 ≤ t) :
    (t + 2) ^ α * (1 + Real.log (t + 2)) / t ^ 2 ≤ 4 * (1 + 2 / δ) * t ^ (α + δ - 2) := by
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t + 2 := by linarith
  have h2_le : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → (t + 2) ^ β ≤ 2 * t ^ β := fun β hβ0 hβ1 ↦
    (Real.rpow_le_rpow ht2_pos.le (by linarith) hβ0).trans ((Real.mul_rpow zero_le_two
      ht_pos.le).le.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      one_le_two hβ1).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg ht_pos.le β)))
  have hlog_le : 1 + Real.log (t + 2) ≤ (1 + 2 / δ) * t ^ δ := by
    have h1 : Real.log ((t + 2) ^ δ) ≤ (t + 2) ^ δ :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht2_pos _)).trans (by linarith)
    rw [Real.log_rpow ht2_pos] at h1
    have hpowδ : (t + 2) ^ δ / δ ≤ (2 / δ) * t ^ δ :=
      (div_le_div_of_nonneg_right (h2_le δ hδ0.le hδ1) hδ0.le).trans_eq (by ring)
    linarith [(le_div_iff₀ hδ0).mpr (by linarith : Real.log (t + 2) * δ ≤ (t + 2) ^ δ),
      Real.one_le_rpow (by linarith : 1 ≤ t) hδ0.le]
  have hlog_nn : 0 ≤ 1 + Real.log (t + 2) := by linarith [Real.log_nonneg (by linarith : 1 ≤ t + 2)]
  have heq : (2 * t ^ α) * ((1 + 2 / δ) * t ^ δ) / t ^ 2 = 2 * (1 + 2 / δ) * t ^ (α + δ - 2) := by
    rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast,
      show (2 * t ^ α) * ((1 + 2 / δ) * t ^ δ) / t ^ (2 : ℝ) =
        2 * (1 + 2 / δ) * (t ^ α * t ^ δ / t ^ (2 : ℝ)) by ring,
      ← Real.rpow_add ht_pos, ← Real.rpow_sub ht_pos]
  have hnn : 0 ≤ (1 + 2 / δ) * t ^ (α + δ - 2) := by positivity
  exact (div_le_div_of_nonneg_right (mul_le_mul (h2_le α hα0 hα1) hlog_le hlog_nn
    (by positivity)) (by positivity)).trans (heq.le.trans (by linarith))

private lemma integrable_of_continuous_tail_rpow {f : ℝ → ℂ} {K p : ℝ}
    (hf : Continuous f) (hp : p < -1) (hbd : ∀ t : ℝ, 16 ≤ |t| → ‖f t‖ ≤ K * |t| ^ p) :
    Integrable f := by
  have hpos : IntegrableOn f (Set.Ioi 16) :=
    ((integrableOn_Ioi_rpow_of_lt hp (by norm_num : (0 : ℝ) < 16)).const_mul K).mono'
      hf.aestronglyMeasurable.restrict (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht16 : (16 : ℝ) < t := ht
        simpa [abs_of_pos (by linarith : 0 < t)] using
          hbd t (by rw [abs_of_pos (by linarith)]; exact ht16.le))
  have hneg : IntegrableOn f (Set.Iic (-16)) := by
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Set.Ioi 16) :=
      ((integrableOn_Ioi_rpow_of_lt hp (by norm_num : (0 : ℝ) < 16)).const_mul K).mono'
        (hf.comp continuous_neg).aestronglyMeasurable.restrict (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht16 : (16 : ℝ) < t := ht
          simpa [abs_of_pos (by linarith : 0 < t)] using
            hbd (-t) (by rw [abs_neg, abs_of_pos (by linarith)]; exact ht16.le))
    have hpre : Neg.neg ⁻¹' Set.Iic (-16 : ℝ) = Set.Ici (16 : ℝ) := by ext t; simp
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Iic (-16 : ℝ))).mp
      (by simpa [hpre] using (integrableOn_Ici_iff_integrableOn_Ioi).mpr hcomp)
  have huniv : (Set.univ : Set ℝ) = (Set.Iic (-16) ∪ Set.Ioc (-16) 16) ∪ Set.Ioi 16 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
    by_cases h1 : t ≤ -16; · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 16; · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  rw [← integrableOn_univ, huniv]
  exact (hneg.union (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).union hpos

private lemma differentiableAt_cesaroIntegrand {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs_re : 0 < s.re) (hs2 : s ≠ 2) (hζ₁ : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ (cesaroIntegrand x) s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; linarith
  have hs1 : s + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  exact (((differentiableAt_riemannZeta (fun h ↦ hs2 (by dsimp at h; linear_combination h))).comp s
    (differentiableAt_id.sub_const 1)).mul ((differentiableAt_id.add_const 1).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))) |>.mul (differentiableAt_invZeta hζ₁)).div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hs0 hs1)

private lemma one_add_sq_le_norm_mul_add_one_half {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
  have h1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  exact le_of_sq_le_sq ((show ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 =
    ((1 / 4 : ℝ) * (1 + t ^ 2)) * ((1 / 4 : ℝ) * (1 + t ^ 2)) from sq _).trans_le
    ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_pow _ _ 2).symm))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integrable_cesaroIntegrand_five_halves {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ cesaroIntegrand x (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ ↦ cesaroIntegrand x (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (differentiableAt_cesaroIntegrand hx (by norm_num)
      (fun h ↦ by have := congrArg Complex.re h; norm_num at this)
      (riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
        (Or.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num))))).continuousAt.comp
      ((by fun_prop : Continuous fun v : ℝ ↦ ((5 / 2 : ℝ) : ℂ) + (v : ℂ) * I).continuousAt)
  refine (integrable_inv_one_add_sq.const_mul (4 * (3 * x ^ (7 / 2 : ℝ) * 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  simp only [cesaroIntegrand, norm_div, norm_mul]
  have hζsub : ‖riemannZeta ((((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1)‖ ≤ 3 :=
    (RiemannZeta.norm_riemannZeta_le_one_add_inv (by norm_num)).trans
      (by rw [show ((((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1).re = 3 / 2 by norm_num]; norm_num)
  have hpow : ‖(x : ℂ) ^ ((((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + 1)‖ = x ^ (7 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show ((((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + 1).re = 7 / 2 by norm_num]
  have hinv : ‖invZeta (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 :=
    (norm_invZeta_le_of_one_lt_re (by norm_num)).trans
      (by rw [show (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re = 5 / 2 by norm_num]; norm_num)
  exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hζsub hpow.le (norm_nonneg _)
    (by positivity)) hinv (norm_nonneg _) (by positivity)) (by positivity)
    (one_add_sq_le_norm_mul_add_one_half (σ := 5 / 2) (by norm_num) t)).trans_eq
    (by rw [div_eq_mul_inv, mul_inv]; ring)

private lemma cesaroIntegrand_shift_with_pole {x σ₁ : ℝ} (hx : 0 < x)
    (hσ₁_pos : 0 < σ₁) (hσ₁_lt : σ₁ < 2)
    (hζ₁ : ∀ u : ℂ, σ₁ ≤ u.re → u.re ≤ 5 / 2 → riemannZeta₁ u ≠ 0)
    (hhoriz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun T : ℝ ↦
        ∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0))
    (hint₁ : Integrable (fun t : ℝ ↦ cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I))) :
    (totientCesaroSum x : ℂ) - (x : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I) := by
  set r : ℂ := (x : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2
  set H : ℂ → ℂ := fun u ↦ riemannZeta₁ (u - 1) * (x : ℂ) ^ (u + 1) * invZeta u / (u * (u + 1))
  have hζ2 : riemannZeta₁ 2 ≠ 0 := by
    have h := riemannZeta_eq_inv_sub_mul (s := (2 : ℂ)) (by norm_num)
    rw [show riemannZeta₁ 2 = riemannZeta 2 by rw [h]; norm_num, riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hH_diff : DifferentiableAt ℂ H 2 :=
    ((((differentiable_riemannZeta₁.comp (differentiable_id.sub_const 1) 2).mul
      ((differentiableAt_id.add_const 1).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).mul (differentiableAt_invZeta hζ2)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (by norm_num))
  have hH_val : H 2 = r := by
    have hinv2 : invZeta 2 = 6 / (Real.pi : ℂ) ^ 2 := by
      rw [invZeta_eq_inv_riemannZeta (by norm_num), riemannZeta_two, inv_div]
    simp only [H, r]; rw [show (2 : ℂ) - 1 = 1 by norm_num, riemannZeta₁_one, one_mul, hinv2,
      show (2 : ℂ) + 1 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have htend_pole : Tendsto (fun u : ℂ ↦ cesaroIntegrand x u - r * (u - 2)⁻¹)
      (𝓝[≠] 2) (𝓝 (deriv H 2)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hH_diff.hasDerivAt).congr fun u ↦ by
      rw [slope_def_field, div_eq_inv_mul]).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hζ_sub : riemannZeta (u - 1) = (u - 2)⁻¹ * riemannZeta₁ (u - 1) := by
      rw [riemannZeta_eq_inv_sub_mul (fun h ↦
        (by simpa using hu : u ≠ 2) (by linear_combination h))]
      ring_nf
    simp only [cesaroIntegrand]; rw [hζ_sub, hH_val]; simp only [H]; ring
  have hrect : ∀ T : ℝ, 1 ≤ T →
      (∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, cesaroIntegrand x (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * r := fun T hT ↦ by
    set z₀ : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I
    set w₀ : ℂ := ((5 / 2 : ℝ) : ℂ) + (T : ℂ) * I
    have hp : (2 : ℂ) ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := by
      dsimp only [z₀, w₀]; rw [mem_reProdIm, ofReal_add_mul_I_re, ofReal_add_mul_I_re,
        ofReal_add_mul_I_im, ofReal_add_mul_I_im]
      simp only [Set.mem_Ioo, re_ofNat, im_ofNat]
      exact ⟨⟨hσ₁_lt, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
    have hdiff : ∀ u ∈ Complex.Rectangle z₀ w₀, u ≠ 2 →
        DifferentiableAt ℂ (cesaroIntegrand x) u := fun u hu hu2 ↦ by
      have hre := hu.1; dsimp only [z₀, w₀] at hre
      rw [ofReal_add_mul_I_re, ofReal_add_mul_I_re, Set.uIcc_of_le (by linarith)] at hre
      exact differentiableAt_cesaroIntegrand hx
        (lt_of_lt_of_le hσ₁_pos hre.1) hu2 (hζ₁ u hre.1 hre.2)
    simpa [z₀, w₀] using
      ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole hp hdiff htend_pole
  have hlim_lhs := (((by simpa using hhoriz (-1) (Or.inr rfl) : Tendsto (fun T : ℝ ↦
      ∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0)).sub
    (by simpa using hhoriz 1 (Or.inl rfl) : Tendsto (fun T : ℝ ↦
      ∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))).add
    ((intervalIntegral_tendsto_integral (integrable_cesaroIntegrand_five_halves hx)
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
    ((intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  simp only [sub_self, zero_add] at hlim_lhs
  have heq := tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT ↦ (hrect T hT).symm))
  set A : ℂ := ∫ t : ℝ, cesaroIntegrand x (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
  set B : ℂ := ∫ t : ℝ, cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)
  have hces : (totientCesaroSum x : ℂ) = (1 / (2 * (Real.pi : ℂ))) * A := by
    rw [totientCesaroSum_eq_vertical_integral hx (by norm_num : (2 : ℝ) < 5 / 2)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    exact (cesaroIntegrand_eq_of_ne_one (fun h ↦ by
      have := congrArg Complex.re h; simp at this; norm_num at this)).symm
  have hAB : A - B = 2 * (Real.pi : ℂ) * r := by
    have hmul := congrArg (fun z : ℂ ↦ -I * z)
      (show I * A - I * B = 2 * (Real.pi : ℂ) * I * r from heq)
    simpa only [mul_sub, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul,
      show -I * (2 * (Real.pi : ℂ) * I * r) = 2 * (Real.pi : ℂ) * r by
        calc _ = -(I * I) * (2 * (Real.pi : ℂ) * r) := by ring
          _ = _ := by simp [I_mul_I]] using hmul
  rw [hces]
  calc _ = (1 / (2 * (Real.pi : ℂ))) * (A - B - 2 * (Real.pi : ℂ) * r) +
        (1 / (2 * (Real.pi : ℂ))) * B := by
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
    _ = _ := by rw [hAB, sub_self, mul_zero, zero_add]


private lemma riemannZeta₁_nonvanishing_strip_compact (T₀ : ℝ) (hT₀ : 0 ≤ T₀) :
    ∃ δ₁ M₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 8 ∧ 0 < M₁ ∧
      (∀ s : ℂ, 1 - δ₁ ≤ s.re → s.re ≤ 3 / 2 → |s.im| ≤ T₀ →
        riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ M₁) := by
  set K₁ : Set ℂ := Set.Icc (1 : ℝ) (3 / 2) ×ℂ Set.Icc (-T₀) T₀
  set K₂ : Set ℂ := Set.Icc (7 / 8 : ℝ) (3 / 2) ×ℂ Set.Icc (-T₀) T₀
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K₁).exists_isMinOn
      ⟨(1 : ℂ), ⟨le_rfl, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      (differentiable_riemannZeta₁.continuous.norm).continuousOn
  have hm_pos : 0 < ‖riemannZeta₁ z₀‖ := norm_pos_iff.mpr
    (riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    (if h1 : z₀ = 1 then Or.inl h1 else Or.inr (riemannZeta_ne_zero_of_one_le_re hz₀_mem.1.1)))
  obtain ⟨η, hη_pos, hη_bd⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.reProdIm isCompact_Icc : IsCompact K₂).uniformContinuousOn_of_continuous
      differentiable_riemannZeta₁.continuous.continuousOn))
    (‖riemannZeta₁ z₀‖ / 2) (half_pos hm_pos)
  set δ₁ : ℝ := min (1 / 8) (η / 2)
  refine ⟨δ₁, (2 + T₀) / (‖riemannZeta₁ z₀‖ / 2), by positivity, min_le_left _ _, by positivity,
    fun s hs_lo hs_hi hs_im ↦ ?_⟩
  have hδ₁_le : δ₁ ≤ 1 / 8 := min_le_left _ _
  set z : ℂ := ((max (1 : ℝ) s.re : ℝ) : ℂ) + (s.im : ℂ) * I
  have hz_K₁ : z ∈ K₁ := by
    have hzre : z.re = max (1 : ℝ) s.re := by simp [z]
    have hzim : z.im = s.im := by simp [z]
    rw [mem_reProdIm, hzre, hzim]
    exact ⟨⟨le_max_left _ _, max_le (by norm_num) hs_hi⟩, abs_le.mp hs_im⟩
  have hdist : dist s z < η := by
    rw [dist_eq_norm, show s - z = ((s.re - max (1 : ℝ) s.re : ℝ) : ℂ) by
        apply Complex.ext
        · simp only [z, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
        · simp only [z, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add, sub_self], Complex.norm_real, Real.norm_eq_abs]
    have h1 : |s.re - max (1 : ℝ) s.re| ≤ δ₁ := by
      rcases le_total 1 s.re with h | h
      · rw [max_eq_right h, sub_self, abs_zero]; positivity
      · rw [max_eq_left h, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    exact h1.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos))
  have htri : ‖riemannZeta₁ z₀‖ / 2 < ‖riemannZeta₁ s‖ := by
    have hdiff_norm : ‖riemannZeta₁ s - riemannZeta₁ z‖ < ‖riemannZeta₁ z₀‖ / 2 := by
      simpa [dist_eq_norm] using hη_bd s ⟨⟨by linarith, hs_hi⟩, abs_le.mp hs_im⟩ z
        ⟨⟨by linarith [hz_K₁.1.1], hz_K₁.1.2⟩, hz_K₁.2⟩ hdist
    have h2 := norm_sub_norm_le (riemannZeta₁ z) (riemannZeta₁ s); rw [norm_sub_rev] at h2
    have hmin : ‖riemannZeta₁ z₀‖ ≤ ‖riemannZeta₁ z‖ := hz₀_min hz_K₁
    linarith
  refine ⟨norm_pos_iff.mp (lt_trans (half_pos hm_pos) htri), ?_⟩
  rw [invZeta_def, norm_div]
  have hnum : ‖s - 1‖ ≤ 2 + T₀ := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans (by
    have : |(s - 1).re| ≤ 2 := by
      simp only [sub_re, one_re]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have : |(s - 1).im| ≤ T₀ := by simpa using hs_im
    linarith)
  exact div_le_div₀ (by positivity) hnum (half_pos hm_pos) htri.le

/-- Pointwise strip bound for `‖cesaroIntegrand x (v + t * I)‖` in terms of `‖invZeta‖`. -/
lemma norm_cesaroIntegrand_strip_rpow_of_pos {Cζ x v t α δ Kinv : ℝ} (hCζ : 0 < Cζ)
    (hζ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ Cζ * (|z.im| + 2) ^ (1 / 2 + max (0 : ℝ) (-z.re)) *
        (1 + Real.log (|z.im| + 2)))
    (hx_pos : 0 < x) (hv_lo : 1 / 2 ≤ v) (hα : 1 / 2 + max (0 : ℝ) (1 - v) ≤ α)
    (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht16 : 16 ≤ |t|) (hKinv : 0 ≤ Kinv)
    (hinv : ‖invZeta ((v : ℂ) + (t : ℂ) * I)‖ ≤ Kinv) :
    ‖cesaroIntegrand x ((v : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (1 + 2 / δ) * Cζ * Kinv * x ^ (v + 1) * |t| ^ (α + δ - 2) := by
  have ht_pos : 0 < |t| := by linarith
  have hζsub := hζ_bd (((v : ℂ) + (t : ℂ) * I) - 1) (by simp; linarith) (by simp; linarith)
  rw [show (((v : ℂ) + (t : ℂ) * I) - 1).re = v - 1 by simp,
    show |(((v : ℂ) + (t : ℂ) * I) - 1).im| = |t| by simp, show -(v - 1) = 1 - v by ring] at hζsub
  have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ 1 / 2 + max 0 (1 - v)).trans hα
  have hζsub' : ‖riemannZeta ((v : ℂ) + (t : ℂ) * I - 1)‖ ≤
      Cζ * (|t| + 2) ^ α * (1 + Real.log (|t| + 2)) :=
    hζsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [ht16]) hα) hCζ.le)
      (by linarith only [Real.log_nonneg (by linarith : 1 ≤ |t| + 2)]))
  have hpow : ‖(x : ℂ) ^ (((v : ℂ) + (t : ℂ) * I) + 1)‖ = x ^ (v + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      show (((v : ℂ) + (t : ℂ) * I) + 1).re = v + 1 by simp]
  have hden : |t| ^ 2 ≤ ‖(v : ℂ) + (t : ℂ) * I‖ * ‖(v : ℂ) + (t : ℂ) * I + 1‖ := by
    rw [sq]; exact mul_le_mul (by simpa using Complex.abs_im_le_norm ((v : ℂ) + (t : ℂ) * I))
      (by simpa using Complex.abs_im_le_norm ((v : ℂ) + (t : ℂ) * I + 1))
      (abs_nonneg t) (norm_nonneg _)
  have hbase : ‖cesaroIntegrand x ((v : ℂ) + (t : ℂ) * I)‖ ≤
      Cζ * (|t| + 2) ^ α * (1 + Real.log (|t| + 2)) * x ^ (v + 1) * Kinv / |t| ^ 2 := by
    simp only [cesaroIntegrand, norm_div, norm_mul]
    have hx_nn : 0 ≤ x ^ (v + 1) := Real.rpow_nonneg hx_pos.le _
    have hlog_nn : 0 ≤ 1 + Real.log (|t| + 2) := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ |t| + 2)]
    exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hζsub' hpow.le (norm_nonneg _)
      (by positivity)) hinv (norm_nonneg _) (by positivity)) (sq_pos_of_pos ht_pos) hden
  have htail := rpow_add_two_mul_log_div_sq_le_of_pos hα0 hα1 hδ0 hδ1 ht16
  calc _ ≤ Cζ * x ^ (v + 1) * Kinv * ((|t| + 2) ^ α * (1 + Real.log (|t| + 2)) / |t| ^ 2) :=
        hbase.trans_eq (by ring)
    _ ≤ Cζ * x ^ (v + 1) * Kinv * (4 * (1 + 2 / δ) * |t| ^ (α + δ - 2)) := by gcongr
    _ = _ := by ring

/-- Contour shift from `Re s = 5/2` to `Re s = σ₁` plus vertical-tail truncation bound. -/
lemma cesaroIntegrand_shift_and_tail_le {x σ₁ T₀ K p : ℝ} (hx1 : 1 ≤ x)
    (hσ₁_pos : 0 < σ₁) (hσ₁_lt : σ₁ < 2) (hT₀ : 16 ≤ T₀) (hK : 0 ≤ K) (hp : p < -1)
    (hζ₁ : ∀ u : ℂ, σ₁ ≤ u.re → u.re ≤ 5 / 2 → riemannZeta₁ u ≠ 0)
    (hpt : ∀ v t : ℝ, σ₁ ≤ v → v ≤ 5 / 2 → 16 ≤ |t| →
      ‖cesaroIntegrand x ((v : ℂ) + (t : ℂ) * I)‖ ≤ K * x ^ (v + 1) * |t| ^ p) :
    |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤
      ‖∫ t in (-T₀)..T₀, cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ +
        2 * K * x ^ (σ₁ + 1) * (T₀ ^ (p + 1) / (-(p + 1))) := by
  have hx_pos : 0 < x := by linarith
  have hint₁ : Integrable (fun t : ℝ ↦ cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) :=
    integrable_of_continuous_tail_rpow (continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_cesaroIntegrand hx_pos (by simp; linarith)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
        (hζ₁ _ (by simp) (by simp; linarith))).continuousAt.comp
        ((by fun_prop : Continuous fun v : ℝ ↦ (σ₁ : ℂ) + (v : ℂ) * I).continuousAt))
      hp (fun t ht ↦ hpt σ₁ t le_rfl (by linarith) ht)
  have hhoriz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun T : ℝ ↦
        ∫ v in σ₁..(5 / 2 : ℝ), cesaroIntegrand x ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    set Kh : ℝ := (5 / 2) * K * x ^ (7 / 2 : ℝ)
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ Kh * T ^ p) ?_
      (by simpa [neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -p)).const_mul Kh)
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with T hT
    have hT_abs : |sgn * T| = T := by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
    have hpt_v : ∀ v ∈ Set.uIoc σ₁ (5 / 2 : ℝ),
        ‖cesaroIntegrand x ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ K * x ^ (7 / 2 : ℝ) * T ^ p :=
      fun v hv ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hv
        have h1 := hpt v (sgn * T) hv.1.le hv.2 (by rwa [hT_abs]); rw [hT_abs] at h1
        have hpx : x ^ (v + 1) ≤ x ^ (7 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hv.2] : v + 1 ≤ 7 / 2)
        exact h1.trans (by gcongr)
    have hlen : |5 / 2 - σ₁| ≤ 5 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt_v).trans
      ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by dsimp only [Kh]; ring))
  have hshift := cesaroIntegrand_shift_with_pole hx_pos hσ₁_pos hσ₁_lt hζ₁ hhoriz hint₁
  have htail_pos : ∫ t in Set.Ioi T₀, ‖cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      K * x ^ (σ₁ + 1) * (T₀ ^ (p + 1) / (-(p + 1))) := by
    calc _ ≤ ∫ t in Set.Ioi T₀, K * x ^ (σ₁ + 1) * t ^ p := setIntegral_mono_on
          hint₁.norm.integrableOn ((integrableOn_Ioi_rpow_of_lt hp (by linarith)).const_mul _)
          measurableSet_Ioi fun t ht ↦ by
            have ht_gt : T₀ < t := ht; have ht_pos : 0 < t := by linarith
            simpa [abs_of_pos ht_pos] using
              hpt σ₁ t le_rfl (by linarith) (by rw [abs_of_pos ht_pos]; linarith)
      _ = K * x ^ (σ₁ + 1) * ∫ t in Set.Ioi T₀, t ^ p := integral_const_mul _ _
      _ = K * x ^ (σ₁ + 1) * (-(T₀ ^ (p + 1)) / (p + 1)) := by
          rw [integral_Ioi_rpow_of_lt hp (by linarith)]
      _ = _ := by rw [neg_div, ← div_neg]
  have htail_neg : ∫ t in Set.Iic (-T₀), ‖cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ =
      ∫ t in Set.Ioi T₀, ‖cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ := by
    have hpre : Neg.neg ⁻¹' Set.Iic (-T₀) = Set.Ici T₀ := by ext t; simp
    have h1 := ((Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ‖cesaroIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖) (Set.Iic (-T₀))).symm
    rw [hpre, integral_Ici_eq_integral_Ioi] at h1
    rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun t _ ↦ norm_cesaroIntegrand_neg_im hx_pos σ₁ t
  have h2pi_inv : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hnorm_eq : |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| =
      ‖(totientCesaroSum x : ℂ) - (x : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2‖ := by
    rw [← show ((totientCesaroSum x - x ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) =
      (totientCesaroSum x : ℂ) - (x : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hsplit := norm_integral_le_Icc_add_tails hint₁ (by linarith : 0 ≤ T₀)
  rw [htail_neg] at hsplit; rw [hnorm_eq, hshift, norm_mul]
  exact (mul_le_mul_of_nonneg_right h2pi_inv (norm_nonneg _)).trans (by rw [one_mul]; linarith)

private lemma eventually_log_exp_domination (c₀' A₀ δ₁ T_comp : ℝ)
    (hc₀' : 0 < c₀') (hδ₁ : 0 < δ₁) :
    ∃ U₀ : ℝ, 24 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u →
      let E := u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))
      24 ≤ u ∧ (1 : ℝ) ≤ Real.log u ∧ (T_comp + 3) ≤ Real.exp E ∧
      c₀' / (Real.log (Real.exp E + 3)) ^ (2 / 3 : ℝ) ≤ δ₁ ∧ 2 * E ≤ u ∧
      1 + u ≤ Real.exp ((1 / 8 : ℝ) * E) ∧
      (2 * E) ^ (⌈A₀⌉₊ + 1) ≤ Real.exp (((c₀' / 4) / 2) * E) := by
  have hev_pow_exp : ∀ (a : ℝ) (N : ℕ), 0 < a →
      ∀ᶠ E : ℝ in atTop, (2 * E) ^ N ≤ Real.exp (a * E) := fun a N ha ↦ by
    have hlim : Tendsto (fun E : ℝ ↦ (2 * E) ^ N / Real.exp (a * E)) atTop (𝓝 0) :=
      (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
        (tendsto_id.const_mul_atTop ha)).const_mul ((2 / a) ^ N) :
        Tendsto (fun E : ℝ ↦ (2 / a) ^ N * ((a * E) ^ N * Real.exp (-(a * E)))) atTop (𝓝 0)).congr'
        (eventually_ne_atTop 0 |>.mono fun E _ ↦ by
          rw [Real.exp_neg, mul_pow, div_pow, ← div_eq_mul_inv]
          field_simp [pow_ne_zero N ha.ne']; ring)
    filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with E hle
    exact (div_le_one (Real.exp_pos _)).mp hle
  have hsqrt_le : ∀ᶠ u : ℝ in atTop, u ^ (1 / 2 : ℝ) ≤
      u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).eventually
        (ge_mem_nhds one_pos)] with u hu hlog1 hrat
    have hlog_pos : 0 < Real.log u := by linarith
    have hu_pos : 0 < u := by linarith
    have h15_le : (Real.log u) ^ (1 / 5 : ℝ) ≤ u ^ (1 / 10 : ℝ) :=
      (Real.rpow_le_rpow hlog_pos.le ((div_le_one (by positivity)).mp hrat) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul hu_pos.le]; norm_num)
    rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    calc _ ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 10 : ℝ) := by gcongr
      _ = u ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
  have hE_top : Tendsto (fun u : ℝ ↦ u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) atTop atTop :=
    tendsto_atTop_mono' atTop hsqrt_le (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h1 := eventually_ge_atTop (24 : ℝ)
  have h2 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have h3 := (Real.tendsto_exp_atTop.comp hE_top).eventually_ge_atTop (T_comp + 3)
  have h4 := ((tendsto_const_nhds (x := c₀')).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp (Real.tendsto_log_atTop.comp
      ((Real.tendsto_exp_atTop.comp hE_top).atTop_add
        (tendsto_const_nhds (x := (3 : ℝ))))))).eventually
    (ge_mem_nhds hδ₁)
  have h5 : ∀ᶠ u : ℝ in atTop, 2 * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) ≤ u := by
    have hrat : Tendsto (fun u : ℝ ↦ 2 * u ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul 2
    filter_upwards [eventually_ge_atTop (1 : ℝ), h2, hrat.eventually (ge_mem_nhds one_pos)]
      with u hu1 hlog1 hle
    have hlog_neg : (Real.log u) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog1 (by norm_num))
    have hmul : 2 * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) ≤ 2 * u ^ (3 / 5 : ℝ) := by
      gcongr; exact mul_le_of_le_one_right (by positivity) hlog_neg
    have h35 : u ^ (3 / 5 : ℝ) = u * u ^ (-(2 / 5 : ℝ)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
    rw [h35] at hmul; nlinarith
  have h6 : ∀ᶠ u : ℝ in atTop,
      1 + u ≤ Real.exp ((1 / 8 : ℝ) * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)))) := by
    filter_upwards [h1, hsqrt_le, hE_top.eventually_ge_atTop 1,
      hE_top.eventually (hev_pow_exp (1 / 8 : ℝ) 3 (by norm_num))] with u hu24 hsq hE1 hpow3
    set E := u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))
    have hu_le : u ≤ E ^ 2 := by
      have h1 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      nlinarith [sq_nonneg (E - u ^ (1 / 2 : ℝ)),
        Real.rpow_nonneg (by linarith : 0 ≤ u) (1 / 2 : ℝ)]
    have : E ^ 2 ≤ E ^ 3 := by nlinarith
    exact (by nlinarith : 1 + u ≤ (2 * E) ^ 3).trans hpow3
  have h7 := hE_top.eventually (hev_pow_exp ((c₀' / 4) / 2) (⌈A₀⌉₊ + 1) (by positivity))
  rcases eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))) with ⟨U, hU⟩
  exact ⟨max U 24, le_max_right _ _, fun u hu ↦ hU u (le_trans (le_max_left _ _) hu)⟩

private lemma cesaroIntegrand_a0_shift_and_trunc {Cζ x u : ℝ} (T : ℝ) (hCζ : 0 < Cζ)
    (hζ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ Cζ * (|z.im| + 2) ^ (1 / 2 + max (0 : ℝ) (-z.re)) *
        (1 + Real.log (|z.im| + 2)))
    (hx_pos : 0 < x) (hu24 : 24 ≤ u) (hu_eq : u = Real.log x) (hT16 : 16 ≤ T) :
    |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤
      ‖∫ t in (-T)..T, cesaroIntegrand x (((1 + 1 / u : ℝ) : ℂ) + (t : ℂ) * I)‖ +
        (864 * Cζ) * x ^ 2 * (1 + u) * T ^ (-(1 / 4 : ℝ)) := by
  set a₀ : ℝ := 1 + 1 / u
  have hu_pos : 0 < u := by linarith
  have ha₀_gt1 : 1 < a₀ := by dsimp only [a₀]; linarith [div_pos one_pos hu_pos]
  have ha₀_lt2 : a₀ < 2 := by
    have : 1 / u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [a₀]; linarith
  have hx1 : 1 ≤ x := by rw [← Real.exp_log hx_pos, ← hu_eq]; exact Real.one_le_exp hu_pos.le
  have hx_a0 : x ^ (a₀ + 1) = Real.exp 1 * x ^ 2 := by
    rw [show a₀ + 1 = (2 : ℝ) + 1 / u by dsimp only [a₀]; ring, Real.rpow_add hx_pos, Real.rpow_two,
      Real.rpow_def_of_pos hx_pos, ← hu_eq,
      show u * (1 / u) = 1 by field_simp [hu_pos.ne'], mul_comm]
  have hpt : ∀ v t : ℝ, a₀ ≤ v → v ≤ 5 / 2 → 16 ≤ |t| →
      ‖cesaroIntegrand x ((v : ℂ) + (t : ℂ) * I)‖ ≤
        (36 * Cζ * (1 + u)) * x ^ (v + 1) * |t| ^ (-(5 / 4 : ℝ)) := fun v t hv1 hv2 ht16 ↦ by
    have h1v : 1 / (v - 1) ≤ u := (one_div_le (by linarith) hu_pos).mpr
      (by linarith [show 1 / u = a₀ - 1 by dsimp only [a₀]; ring])
    have hinv : ‖invZeta ((v : ℂ) + (t : ℂ) * I)‖ ≤ 1 + u := by
      have h0 := norm_invZeta_le_of_one_lt_re (s := (v : ℂ) + (t : ℂ) * I) (by simp; linarith)
      rw [ofReal_add_mul_I_re] at h0; linarith
    have h := norm_cesaroIntegrand_strip_rpow_of_pos (α := 1 / 2) (δ := 1 / 4) hCζ hζ_bd hx_pos
      (by linarith) (by rw [max_eq_left (by linarith), add_zero]) (by norm_num) (by norm_num)
      (by norm_num) ht16 (by positivity) hinv
    rw [show (1 / 2 : ℝ) + 1 / 4 - 2 = -(5 / 4 : ℝ) by norm_num,
      show 4 * (1 + 2 / (1 / 4 : ℝ)) = 36 by norm_num] at h; exact h.trans_eq (by ring)
  have hshift := cesaroIntegrand_shift_and_tail_le hx1 (by positivity : 0 < a₀) ha₀_lt2 hT16
    (by positivity) (by norm_num : -(5 / 4 : ℝ) < -1)
    (fun w hw _ ↦ riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
      (Or.inr (riemannZeta_ne_zero_of_one_le_re (by linarith)))) hpt
  have hTnn : 0 ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have htail_bd : 2 * (36 * Cζ * (1 + u)) * x ^ (a₀ + 1) *
      (T ^ (-(5 / 4 : ℝ) + 1) / (-(-(5 / 4 : ℝ) + 1))) ≤
      (864 * Cζ) * x ^ 2 * (1 + u) * T ^ (-(1 / 4 : ℝ)) := by
    rw [hx_a0, show -(5 / 4 : ℝ) + 1 = -(1 / 4 : ℝ) by norm_num,
      show -(-(1 / 4 : ℝ)) = 1 / 4 by norm_num]
    calc _ = (288 * Cζ * Real.exp 1) * x ^ 2 * (1 + u) * T ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ (288 * Cζ * 3) * x ^ 2 * (1 + u) * T ^ (-(1 / 4 : ℝ)) := by
            have := exp_one_lt_three_lt.le; gcongr
      _ = _ := by ring
  exact hshift.trans (add_le_add le_rfl htail_bd)

private lemma cesaroIntegrand_left_horiz_rect {Cζ C₀ A₀ T_comp Mζ' M₁ x u T L δ a₀ : ℝ}
    (hCζ : 0 < Cζ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hTcomp : 16 ≤ T_comp)
    (hMζ' : 1 ≤ Mζ') (hM₁ : 0 < M₁) (hx_pos : 0 < x) (hu_eq : u = Real.log x)
    (hT_ge : T_comp + 3 ≤ T) (hL_ge3 : 3 ≤ L) (hδ0 : 0 < δ) (hδ18 : δ ≤ 1 / 8)
    (ha₀_eq : a₀ = 1 + 1 / u) (ha₀_le : a₀ ≤ 17 / 16) (hu_pos : 0 < u)
    (hζ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ Cζ * (|z.im| + 2) ^ (1 / 2 + max (0 : ℝ) (-z.re)) *
        (1 + Real.log (|z.im| + 2)))
    (hcomp_inv : ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 3 / 2 → |s.im| ≤ T_comp →
      riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ M₁)
    (hcomp_zeta : ∀ z : ℂ, -(1 / 8 : ℝ) ≤ z.re → z.re ≤ 1 / 2 → |z.im| ≤ T_comp →
      ‖riemannZeta z‖ ≤ Mζ')
    (hkv_rect : ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 3 / 2 → T_comp ≤ |s.im| → |s.im| ≤ T →
      riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C₀ * L ^ A₀) :
    ‖∫ t in (-T)..T, cesaroIntegrand x ((a₀ : ℂ) + (t : ℂ) * I)‖ ≤
      (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) * L ^ A₀ * (x ^ 2 * Real.exp (-δ * u)) +
        (216 * Cζ * C₀) * x ^ 2 * L ^ A₀ * T ^ (-(1 : ℝ)) := by
  have hT_pos : 0 < T := by linarith only [hTcomp, hT_ge]
  have hTcomp_lt_T : T_comp ≤ T := by linarith only [hT_ge]
  have ha₀_gt1 : 1 < a₀ := by rw [ha₀_eq]; linarith only [div_pos one_pos hu_pos]
  have hx1 : 1 ≤ x := by rw [← Real.exp_log hx_pos, ← hu_eq]; exact Real.one_le_exp hu_pos.le
  have hx_a0 : x ^ (a₀ + 1) = Real.exp 1 * x ^ 2 := by
    rw [show a₀ + 1 = (2 : ℝ) + 1 / u by rw [ha₀_eq]; ring, Real.rpow_add hx_pos, Real.rpow_two,
      Real.rpow_def_of_pos hx_pos, ← hu_eq,
      show u * (1 / u) = 1 by field_simp [hu_pos.ne'], mul_comm]
  have hx_delta : x ^ (2 - δ) = x ^ 2 * Real.exp (-δ * u) := by
    rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_two, Real.rpow_def_of_pos hx_pos, ← hu_eq,
      mul_comm u (-δ), neg_mul]
  have hL_nn : 0 ≤ L ^ A₀ := Real.rpow_nonneg (by linarith only [hL_ge3]) _
  have hL_ge1 : 1 ≤ L ^ A₀ := Real.one_le_rpow (by linarith only [hL_ge3]) hA₀.le
  have h1d_le_a0 : 1 - δ ≤ a₀ := by linarith only [hδ0, ha₀_gt1]
  have hleft_contOn : ContinuousOn
      (fun t : ℝ ↦ cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) :=
    fun t ht ↦ by
      have hζ₁ : riemannZeta₁ (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
        by_cases htc : |t| ≤ T_comp
        · exact (hcomp_inv _ (by simp) (by simp; linarith only [hδ0]) (by simpa using htc)).1
        · exact (hkv_rect _ (by simp) (by simp; linarith only [hδ0])
            (by simpa using (le_of_not_ge htc)) (by simpa using abs_le.mpr ht)).1
      have hs2 : ((1 - δ : ℝ) : ℂ) + (t : ℂ) * I ≠ 2 := fun h ↦ by
        have hre := congrArg Complex.re h
        rw [ofReal_add_mul_I_re] at hre; norm_num at hre; linarith only [hδ0, hre]
      exact ((differentiableAt_cesaroIntegrand hx_pos (by simp; linarith only [hδ18]) hs2
        hζ₁).continuousAt.comp_of_eq (by fun_prop : Continuous fun v : ℝ ↦
        ((1 - δ : ℝ) : ℂ) + (v : ℂ) * I).continuousAt rfl).continuousWithinAt
  have hleft_mid :
      ∫ t in (-T_comp)..T_comp, ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        8 * T_comp * Mζ' * M₁ * L ^ A₀ * x ^ (2 - δ) := by
    have hpt : ∀ t ∈ Set.uIoc (-T_comp) T_comp,
        ‖‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖‖ ≤
          4 * Mζ' * M₁ * L ^ A₀ * x ^ (2 - δ) := fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith only [hTcomp])] at ht
      have him_le : |t| ≤ T_comp := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hre_sub : (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I - 1).re = -δ := by simp
      have hζsub' := hcomp_zeta _ (by rw [hre_sub]; linarith only [hδ18])
        (by rw [hre_sub]; linarith only [hδ0]) (by simpa using him_le)
      have hinv := (hcomp_inv (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)
        (by simp) (by simp; linarith only [hδ0]) (by simpa using him_le)).2
      have hpow : ‖(x : ℂ) ^ ((((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) + 1)‖ = x ^ (2 - δ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          show ((((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) + 1).re = 2 - δ by simp; ring]
      have hden : (1 / 4 : ℝ) ≤ ‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I‖ *
          ‖((1 - δ : ℝ) : ℂ) + (t : ℂ) * I + 1‖ := by
        nlinarith [one_add_sq_le_norm_mul_add_one_half (σ := 1 - δ)
          (by linarith only [hδ18]) t, sq_nonneg t]
      rw [Real.norm_of_nonneg (norm_nonneg _)]; simp only [cesaroIntegrand, norm_div, norm_mul]
      calc _ ≤ Mζ' * x ^ (2 - δ) * M₁ / (1 / 4) := div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul hζsub' hpow.le (norm_nonneg _) (by positivity)) hinv
              (norm_nonneg _) (by positivity)) (by norm_num) hden
        _ = 4 * Mζ' * M₁ * 1 * x ^ (2 - δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_ge1 (by positivity))
            (Real.rpow_nonneg hx_pos.le _)
    exact ((Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith only [hTcomp])
      (fun _ _ ↦ norm_nonneg _))).symm.le.trans (intervalIntegral.norm_integral_le_of_norm_le_const
      hpt)).trans_eq (by rw [abs_of_nonneg (by linarith only [hTcomp])]; ring)
  have hleft_tail : ∫ t in T_comp..T, ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      288 * Cζ * C₀ * L ^ A₀ * x ^ (2 - δ) := by
    have hpt : ∀ t ∈ Set.Ioc T_comp T,
        ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          36 * Cζ * C₀ * L ^ A₀ * x ^ (2 - δ) * t ^ (-(9 / 8 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith only [hTcomp, ht.1]
      have hinv := (hkv_rect (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)
        (by simp) (by simp; linarith only [hδ0])
        (by rw [ofReal_add_mul_I_im, abs_of_pos ht_pos]; exact ht.1.le)
        (by rw [ofReal_add_mul_I_im, abs_of_pos ht_pos]; exact ht.2)).2
      have hst := norm_cesaroIntegrand_strip_rpow_of_pos (α := 5 / 8) (δ := 1 / 4) hCζ hζ_bd hx_pos
        (by linarith only [hδ18])
        (by rw [show 1 - (1 - δ) = δ by ring, max_eq_right hδ0.le]; linarith only [hδ18])
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_pos ht_pos]; linarith only [hTcomp, ht.1]) (by positivity) hinv
      rw [abs_of_pos ht_pos, show (1 - δ) + 1 = 2 - δ by ring,
        show (5 / 8 : ℝ) + 1 / 4 - 2 = -(9 / 8 : ℝ) by norm_num,
        show 4 * (1 + 2 / (1 / 4 : ℝ)) = 36 by norm_num] at hst; exact hst.trans_eq (by ring)
    have hint_rpow_int : ∫ t in Set.Ioc T_comp T, t ^ (-(9 / 8 : ℝ)) ≤ 8 := by
      have hle_ioi := setIntegral_mono_set
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(9 / 8 : ℝ) < -1) (by linarith only [hTcomp]))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          Real.rpow_nonneg (by linarith only [hTcomp, Set.mem_Ioi.mp ht]) _)
        (ae_of_all _ fun _ (ht : _ ∈ Set.Ioc T_comp T) ↦ ht.1)
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith only [hTcomp]),
        show -(9 / 8 : ℝ) + 1 = -(1 / 8 : ℝ) by norm_num] at hle_ioi
      have h18_le : T_comp ^ (-(1 / 8 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith only [hTcomp])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hTcomp]) (by norm_num))
      linarith only [hle_ioi, h18_le]
    rw [intervalIntegral.integral_of_le hTcomp_lt_T]
    have hm1 := setIntegral_mono_on (((hleft_contOn.norm.mono (Set.Icc_subset_Icc
      (by linarith only [hT_pos, hTcomp]) le_rfl)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      (((integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith only [hTcomp])).mono_set
        Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc hpt
    rw [integral_const_mul] at hm1
    exact hm1.trans ((mul_le_mul_of_nonneg_left hint_rpow_int (by positivity)).trans_eq (by ring))
  have hleft_tail_neg :
      ∫ t in (-T)..(-T_comp), ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        288 * Cζ * C₀ * L ^ A₀ * x ^ (2 - δ) := by
    rw [show ∫ t in (-T)..(-T_comp), ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ =
        ∫ t in T_comp..T, ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)‖ from
      (intervalIntegral.integral_comp_neg _).symm,
      intervalIntegral.integral_congr fun t _ ↦ norm_cesaroIntegrand_neg_im hx_pos (1 - δ) t]
    exact hleft_tail
  have hleft_bd : ‖∫ t in (-T)..T, cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) * L ^ A₀ * (x ^ 2 * Real.exp (-δ * u)) := by
    have hi : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T → IntervalIntegrable
        (fun t : ℝ ↦ ‖cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖) volume a b :=
      fun a b ha hab hb ↦ (hleft_contOn.norm.mono
        (Set.uIcc_subset_Icc ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)).intervalIntegrable
    have hi1 := hi (-T) (-T_comp) le_rfl
      (by linarith only [hTcomp_lt_T]) (by linarith only [hT_pos, hTcomp])
    have hi2 := hi (-T_comp) T_comp
      (by linarith only [hTcomp_lt_T]) (by linarith only [hTcomp]) hTcomp_lt_T
    have hi3 := hi T_comp T (by linarith only [hT_pos, hTcomp]) hTcomp_lt_T le_rfl
    refine (intervalIntegral.norm_integral_le_integral_norm
      (by linarith only [hT_pos] : -T ≤ T)).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← hx_delta]
    exact (add_le_add (add_le_add hleft_tail_neg hleft_mid) hleft_tail).trans_eq (by ring)
  have ha0_trunc_eq :
      ∫ t in (-T)..T, cesaroIntegrand x ((a₀ : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) +
          I * ((∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + (T : ℂ) * I))) := by
    set z₀ : ℂ := ((1 - δ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
    set w₀ : ℂ := (a₀ : ℂ) + (T : ℂ) * I
    have hdiff2 : DifferentiableOn ℂ (cesaroIntegrand x)
        (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := fun s hs ↦ by
      have hre := hs.1; dsimp only [z₀, w₀] at hre
      rw [ofReal_add_mul_I_re, ofReal_add_mul_I_re, Set.uIcc_of_le h1d_le_a0] at hre
      have him_le : |s.im| ≤ T := by
        have him := hs.2; dsimp only [z₀, w₀] at him
        rw [ofReal_add_mul_I_im, ofReal_add_mul_I_im,
          Set.uIcc_of_le (by linarith only [hT_pos])] at him
        exact abs_le.mpr him
      have hs2 : s ≠ 2 := fun h ↦ by simp [h] at hre; linarith only [hre.2, ha₀_le]
      have hζ₁ : riemannZeta₁ s ≠ 0 := by
        by_cases him_c : |s.im| ≤ T_comp
        · exact (hcomp_inv s hre.1 (by linarith only [hre.2, ha₀_le]) him_c).1
        · exact (hkv_rect s hre.1 (by linarith only [hre.2, ha₀_le]) (le_of_not_ge him_c) him_le).1
      exact (differentiableAt_cesaroIntegrand hx_pos (by linarith only [hre.1, hδ18])
        hs2 hζ₁).differentiableWithinAt
    have h0' : (∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, cesaroIntegrand x ((a₀ : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
      simpa only [z₀, w₀, ofReal_add_mul_I_re, ofReal_add_mul_I_im, smul_eq_mul] using
        Complex.integral_boundary_rect_eq_zero_of_differentiableOn (cesaroIntegrand x) z₀ w₀ hdiff2
    have hm := congrArg (fun z : ℂ ↦ -I * z) h0'
    simp only [mul_zero, mul_sub, mul_add, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at hm
    linear_combination hm
  have hhoriz_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        (108 * Cζ * C₀) * x ^ 2 * L ^ A₀ * T ^ (-(1 : ℝ)) := fun sgn hsgn ↦ by
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hT_abs : |sgn * T| = T := by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hT_pos]
    have hpt_v : ∀ v ∈ Set.uIoc (1 - δ) a₀,
        ‖cesaroIntegrand x ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          108 * Cζ * C₀ * x ^ 2 * L ^ A₀ * T ^ (-(1 : ℝ)) := fun v hv ↦ by
      rw [Set.uIoc_of_le h1d_le_a0] at hv
      have hinv := (hkv_rect ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
        (by simp; linarith only [hv.1]) (by simp; linarith only [hv.2, ha₀_le])
        (by rw [ofReal_add_mul_I_im, hT_abs]; exact hTcomp_lt_T)
        (by rw [ofReal_add_mul_I_im, hT_abs])).2
      have hst := norm_cesaroIntegrand_strip_rpow_of_pos (α := 5 / 8) (δ := 1 / 4) hCζ hζ_bd hx_pos
        (by linarith only [hv.1, hδ18])
        (by have h1 : max (0 : ℝ) (1 - v) ≤ 1 / 8 :=
              max_le (by norm_num) (by linarith only [hv.1, hδ18]); linarith only [h1])
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [hT_abs]; linarith only [hTcomp, hT_ge]) (by positivity) hinv
      rw [hT_abs, show (5 / 8 : ℝ) + 1 / 4 - 2 = -(9 / 8 : ℝ) by norm_num,
        show 4 * (1 + 2 / (1 / 4 : ℝ)) = 36 by norm_num] at hst
      have hpow_x : x ^ (v + 1) ≤ 3 * x ^ 2 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hv.2] : v + 1 ≤ a₀ + 1)
        rw [hx_a0] at h1; have he3 := exp_one_lt_three_lt.le; nlinarith [sq_nonneg x]
      have hT_rpow : T ^ (-(9 / 8 : ℝ)) ≤ T ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hTcomp, hT_ge]) (by norm_num)
      calc _ ≤ 36 * Cζ * (C₀ * L ^ A₀) * x ^ (v + 1) * T ^ (-(9 / 8 : ℝ)) := hst
        _ ≤ 36 * Cζ * (C₀ * L ^ A₀) * (3 * x ^ 2) * T ^ (-(1 : ℝ)) := by gcongr
        _ = _ := by ring
    have hlen : |a₀ - (1 - δ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith only [h1d_le_a0])]; linarith only [ha₀_le, hδ18]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt_v).trans
      ((mul_le_of_le_one_right (by positivity) hlen).trans_eq (by ring))
  have hb_neg := hhoriz_bd (-1) (Or.inr rfl); rw [neg_one_mul] at hb_neg
  have hb_pos := hhoriz_bd 1 (Or.inl rfl); rw [one_mul] at hb_pos
  rw [ha0_trunc_eq]
  calc _ ≤ ‖∫ t in (-T)..T, cesaroIntegrand x (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ +
          ‖(∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ v in (1 - δ)..a₀, cesaroIntegrand x ((v : ℂ) + (T : ℂ) * I))‖ := by
        refine (norm_add_le _ _).trans_eq ?_; rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := (add_le_add hleft_bd ((norm_sub_le _ _).trans (add_le_add hb_neg hb_pos))).trans_eq
        (by ring)

private lemma kv_delta_mul_log_ge {c₀' u L LL : ℝ} (hc₀' : 0 < c₀') (hu : 0 < u)
    (hlog_pos : 0 < Real.log u) (hLL : 0 < LL) (hLL_le : LL ≤ Real.log u)
    (hL_le : L ≤ 2 * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)))) (hL : 0 < L) :
    (c₀' / 4) * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) ≤
      (c₀' / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) * u := by
  have hlog_nn : 0 ≤ Real.log u := hlog_pos.le
  have hE_pos : 0 < u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)) := by positivity
  have hL23 : L ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) *
      (u ^ (2 / 5 : ℝ) * (Real.log u) ^ (-(2 / 15 : ℝ))) :=
    (Real.rpow_le_rpow hL.le hL_le (by norm_num)).trans
      ((Real.mul_rpow zero_le_two hE_pos.le).le.trans_eq
      (by rw [Real.mul_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hlog_nn _),
        ← Real.rpow_mul hu.le, ← Real.rpow_mul hlog_nn]; norm_num))
  have h223 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have hprod : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤
      2 * u ^ (2 / 5 : ℝ) * (Real.log u) ^ (1 / 5 : ℝ) := by
    have h2u_nn : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (u ^ (2 / 5 : ℝ) * (Real.log u) ^ (-(2 / 15 : ℝ))) :=
      (Real.rpow_nonneg hL.le _).trans hL23
    have hmul := mul_le_mul hL23 (Real.rpow_le_rpow hLL.le hLL_le (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (Real.rpow_nonneg hLL.le _) h2u_nn
    have hadd : (Real.log u) ^ (-(2 / 15 : ℝ)) * (Real.log u) ^ (1 / 3 : ℝ) =
        (Real.log u) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
    rw [show (2 : ℝ) ^ (2 / 3 : ℝ) * (u ^ (2 / 5 : ℝ) * (Real.log u) ^ (-(2 / 15 : ℝ))) *
        (Real.log u) ^ (1 / 3 : ℝ) =
        (2 : ℝ) ^ (2 / 3 : ℝ) * u ^ (2 / 5 : ℝ) * (Real.log u) ^ (1 / 5 : ℝ) by
      rw [← hadd]; ring] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h223 (by positivity))
      (Real.rpow_nonneg hlog_nn _))
  have hdiv' : c₀' / (2 * u ^ (2 / 5 : ℝ) * (Real.log u) ^ (1 / 5 : ℝ)) ≤
      c₀' / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) :=
    div_le_div_of_nonneg_left hc₀'.le
      (mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hLL _)) hprod
  have hhalf : (c₀' / 4) * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) ≤
      (c₀' / 2) * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hc₀']) hE_pos.le
  have heq : (c₀' / 2) * (u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) =
      (c₀' / (2 * u ^ (2 / 5 : ℝ) * (Real.log u) ^ (1 / 5 : ℝ))) * u := by
    have h1 : u ^ (2 / 5 : ℝ) * u ^ (3 / 5 : ℝ) = u := by rw [← Real.rpow_add hu]; norm_num
    rw [Real.rpow_neg hlog_nn]; conv_rhs => arg 2; rw [← h1]
    field_simp [hu.ne', (Real.rpow_pos_of_pos hu (2 / 5 : ℝ)).ne',
      (Real.rpow_pos_of_pos hu (3 / 5 : ℝ)).ne', (Real.rpow_pos_of_pos hlog_pos (1 / 5 : ℝ)).ne']
  exact hhalf.trans (heq.symm ▸ mul_le_mul_of_nonneg_right hdiv' hu.le)

private lemma totientCesaroSum_sub_small_bd {X₀ c_out x : ℝ} (hc_out : 0 < c_out)
    (hx3 : 3 ≤ x) (hx_small : x < X₀) :
    let E_small_max : ℝ := (Real.log X₀) ^ (3 / 5 : ℝ) * (Real.log (Real.log 3)) ^ (-(1 / 5 : ℝ))
    let C_small : ℝ := (X₀ ^ 3 + X₀ ^ 3 / Real.pi ^ 2) / (9 * Real.exp (-c_out * E_small_max))
    |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤ C_small * x ^ 2 *
      Real.exp (-c_out * (Real.log x) ^ (3 / 5 : ℝ) *
        (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ))) := by
  intro E_small_max C_small
  have hx_pos : 0 < x := by linarith
  have hX0_pos : 0 < X₀ := by linarith
  have hces_le : totientCesaroSum x ≤ X₀ ^ 3 :=
    (totientCesaroSum_le_cube hx_pos.le).trans (by gcongr)
  have hsmall_bd : |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤ X₀ ^ 3 + X₀ ^ 3 / Real.pi ^ 2 :=
    (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (totientCesaroSum_nonneg hx_pos.le)).trans_le hces_le)
      (by rw [abs_of_nonneg (by positivity)]; gcongr))
  have hlog3_ge1 : 1 ≤ Real.log 3 := one_le_log_of_three_le le_rfl
  have hlog3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos ((Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three_lt))
  have hlog_ge : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
  have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (hlog3_ge1.trans hlog_ge)
  have hlogX0 : 0 ≤ Real.log X₀ := (Real.log_le_log hx_pos hx_small.le).trans' (by linarith)
  have hE_le : (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ)) ≤
      E_small_max := by
    have hpow15 : (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ)) ≤
        (Real.log (Real.log 3)) ^ (-(1 / 5 : ℝ)) := by
      rw [Real.rpow_neg hll_nn, Real.rpow_neg hlog3_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog3_pos _)
        (Real.rpow_le_rpow hlog3_pos.le (Real.log_le_log (by linarith) hlog_ge) (by norm_num))
    exact mul_le_mul (Real.rpow_le_rpow (by linarith) (Real.log_le_log hx_pos hx_small.le)
      (by norm_num : (0 : ℝ) ≤ 3 / 5))
      hpow15 (Real.rpow_nonneg hll_nn _) (Real.rpow_nonneg hlogX0 _)
  have hexp_ge : Real.exp (-c_out * E_small_max) ≤
      Real.exp (-c_out * (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ))) :=
    Real.exp_le_exp.mpr (by have h1 := mul_le_mul_of_nonneg_left hE_le hc_out.le; linarith)
  have hmul_ge : 9 * Real.exp (-c_out * E_small_max) ≤
      x ^ 2 * Real.exp (-c_out * (Real.log x) ^ (3 / 5 : ℝ) *
        (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ))) :=
    mul_le_mul (by nlinarith) hexp_ge (Real.exp_pos _).le (by positivity)
  have hC_small_pos : 0 ≤ C_small := by dsimp only [C_small]; positivity
  have hC_small_eq :
      C_small * (9 * Real.exp (-c_out * E_small_max)) = X₀ ^ 3 + X₀ ^ 3 / Real.pi ^ 2 := by
    dsimp only [C_small]; field_simp [(by positivity : 9 * Real.exp (-c_out * E_small_max) ≠ 0)]
  exact (hsmall_bd.trans_eq hC_small_eq.symm).trans
    ((mul_le_mul_of_nonneg_left hmul_ge hC_small_pos).trans_eq (by ring))

/-- **Lemma 6 (`BalancedWords4.tex:309-315`)**: unconditional quantitative asymptotic for
`totientCesaroSum x`:
`|totientCesaroSum x - x^3 / π^2| ≤ C * x^2 * exp(-c * (log x)^(3/5) * (log log x)^(-1/5))`
for all `x ≥ 3`. -/
theorem exists_totientCesaroSum_sub_le :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : ℝ, 3 ≤ x →
      |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤ C * x ^ 2 *
        Real.exp (-c * (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ))) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, A₀, hA₀, T₀, hT₀, hkv⟩ :=
    exists_korobov_vinogradov_riemannZeta_inv_bound
  obtain ⟨Cζ, hCζ, hζ_bd⟩ := exists_norm_riemannZeta_le_convex
  set T_comp : ℝ := max T₀ 24
  have hTcomp24 : 24 ≤ T_comp := le_max_right _ _
  have hT₀_le : T₀ ≤ T_comp := le_max_left _ _
  obtain ⟨δ₁, M₁, hδ₁_pos, hδ₁_le, hM₁_pos, hcomp_inv⟩ :=
    riemannZeta₁_nonvanishing_strip_compact T_comp (by linarith)
  have hcomp_zeta : IsCompact (Set.Icc (-(1 / 8 : ℝ)) (1 / 2) ×ℂ Set.Icc (-T_comp) T_comp) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Mζ, hMζ⟩ := hcomp_zeta.exists_bound_of_continuousOn fun z hz ↦
    (differentiableAt_riemannZeta (fun h ↦ by
      have := congrArg Complex.re h; simp at this
      linarith [hz.1.2])).continuousAt.continuousWithinAt
  set Mζ' : ℝ := max 1 Mζ
  set c₀' : ℝ := min c₀ (1 / 2)
  have hc₀' : 0 < c₀' := lt_min hc₀ (by norm_num)
  have hkv' : ∀ s : ℂ, T₀ ≤ |s.im| →
      1 - c₀' / ((Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ)) ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C₀ * (Real.log (|s.im| + 3)) ^ A₀ :=
    fun s hm hl hh ↦ by
    refine hkv s hm ?_ hh
    have hlog1 : 1 ≤ Real.log (|s.im| + 3) := one_le_log_of_three_le (by linarith [abs_nonneg s.im])
    have hll_nn : 0 ≤ Real.log (Real.log (|s.im| + 3)) := Real.log_nonneg hlog1
    have hden_nn : 0 ≤ (Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ) := by positivity
    linarith [div_le_div_of_nonneg_right (min_le_left c₀ (1 / 2)) hden_nn]
  set c_kv : ℝ := c₀' / 4
  set c_out : ℝ := min (1 / 8 : ℝ) (c_kv / 2)
  have hc_out : 0 < c_out := by positivity
  obtain ⟨U₀, hU₀_24, hU₀⟩ := eventually_log_exp_domination c₀' A₀ δ₁ T_comp hc₀' hδ₁_pos
  set X₀ : ℝ := Real.exp U₀
  set C_large : ℝ := 864 * Cζ + 216 * Cζ * C₀ + (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) + 1
  set E_small_max : ℝ := (Real.log X₀) ^ (3 / 5 : ℝ) * (Real.log (Real.log 3)) ^ (-(1 / 5 : ℝ))
  set C_small : ℝ := (X₀ ^ 3 + X₀ ^ 3 / Real.pi ^ 2) / (9 * Real.exp (-c_out * E_small_max))
  refine ⟨c_out, hc_out, max C_large C_small, by positivity, fun x hx3 ↦ ?_⟩
  rcases le_or_gt X₀ x with hx_big | hx_small
  · have hx_pos : 0 < x := by linarith
    set u : ℝ := Real.log x
    rcases hU₀ u (by simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_big) with
      ⟨hu24, hlog1, hT_big, hδ_big, h2E_u, h1u_exp, hLpow_exp⟩
    have hu_pos : 0 < u := by linarith
    set E : ℝ := u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))
    have hE_pos : 0 < E := by positivity
    set T : ℝ := Real.exp E
    have hT_pos : 0 < T := by linarith
    set L : ℝ := Real.log (T + 3)
    have hL_ge_E : E ≤ L := (Real.log_exp E).symm.trans_le (Real.log_le_log hT_pos (by linarith))
    have hL_le_2E : L ≤ 2 * E :=
      (Real.log_le_log (by linarith) (by nlinarith : T + 3 ≤ T ^ 2)).trans_eq
      (by rw [Real.log_pow, Real.log_exp]; ring)
    have hE_ge3 : 3 ≤ E := by
      have he3 : Real.exp 3 ≤ 27 := by
        have he1 := exp_one_lt_three_lt
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      exact (Real.log_exp 3).symm.trans_le ((Real.log_le_log (Real.exp_pos 3)
        (he3.trans (by linarith : 27 ≤ T))).trans_eq (Real.log_exp E))
    have hL3 : 3 ≤ L := hE_ge3.trans hL_ge_E
    set LL : ℝ := Real.log L
    have hLL1 : 1 ≤ LL := one_le_log_of_three_le hL3
    have hLL_le : LL ≤ Real.log u := Real.log_le_log (by linarith) (hL_le_2E.trans h2E_u)
    set δ : ℝ := c₀' / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_δ₁ : δ ≤ δ₁ := (div_le_div_of_nonneg_left hc₀'.le (by positivity)
      (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
        (Real.one_le_rpow hLL1 (by norm_num)))).trans hδ_big
    have ha₀_le : 1 + 1 / u ≤ 17 / 16 := by
      have : 1 / u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
    have hkv_rect : ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 3 / 2 → T_comp ≤ |s.im| → |s.im| ≤ T →
        riemannZeta₁ s ≠ 0 ∧ ‖invZeta s‖ ≤ C₀ * L ^ A₀ := fun s hs_lo hs_hi him_lo him_hi ↦ by
      have him_log_pos : 0 < Real.log (|s.im| + 3) := Real.log_pos (by linarith)
      have him_ll_pos : 0 < Real.log (Real.log (|s.im| + 3)) := Real.log_pos
        ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1)
          (by linarith only [exp_one_lt_three_lt, hTcomp24, him_lo])))
      have hlog_le_L : Real.log (|s.im| + 3) ≤ L := Real.log_le_log (by linarith) (by linarith)
      have hdiv_le : δ ≤ c₀' / ((Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ)) :=
        div_le_div_of_nonneg_left hc₀'.le (by positivity) (mul_le_mul
          (Real.rpow_le_rpow him_log_pos.le hlog_le_L (by norm_num))
          (Real.rpow_le_rpow him_ll_pos.le (Real.log_le_log him_log_pos hlog_le_L) (by norm_num))
          (by positivity) (by positivity))
      have hkv_s := hkv' s (hT₀_le.trans him_lo)
        (by linarith only [hs_lo, hdiv_le]) (by linarith only [hs_hi])
      refine ⟨riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (Or.inr hkv_s.1), ?_⟩
      rw [invZeta_eq_inv_riemannZeta (fun h ↦ by rw [h, one_im, abs_zero] at him_lo; linarith)]
      exact hkv_s.2.trans (by gcongr)
    have hshift_bd := cesaroIntegrand_a0_shift_and_trunc T hCζ hζ_bd hx_pos hu24 rfl
      (by linarith only [hTcomp24, hT_big])
    have hrect_bd := cesaroIntegrand_left_horiz_rect (a₀ := 1 + 1 / u) hCζ hC₀ hA₀ (by linarith)
      (le_max_left 1 Mζ) hM₁_pos hx_pos rfl hT_big hL3 hδ_pos (hδ_le_δ₁.trans hδ₁_le) rfl ha₀_le
      hu_pos hζ_bd (fun s hs1 hs2 him ↦ hcomp_inv s (by linarith) hs2 him)
      (fun z hz1 hz2 him ↦ (hMζ z ⟨⟨hz1, hz2⟩, abs_le.mp him⟩).trans (le_max_right 1 Mζ)) hkv_rect
    have hL_pow_bd : L ^ A₀ ≤ Real.exp ((c_kv / 2) * E) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ((Nat.le_ceil A₀).trans
        (by exact_mod_cast Nat.le_succ ⌈A₀⌉₊))).trans ((Real.rpow_natCast L _).le.trans
        ((pow_le_pow_left₀ (by linarith) hL_le_2E _).trans hLpow_exp))
    have hδu_ge : c_kv * E ≤ δ * u := by
      dsimp only [E, c_kv, δ]
      exact kv_delta_mul_log_ge hc₀' hu_pos
        (by linarith) (by linarith) hLL_le hL_le_2E (by linarith)
    have hco1 : c_out ≤ 1 / 8 := min_le_left _ _
    have hco2 : c_out ≤ c_kv / 2 := min_le_right _ _
    have hc_kv_le : c_kv ≤ 1 / 8 := by
      dsimp only [c_kv, c₀']; linarith only [min_le_right c₀ (1 / 2)]
    have hterm1 : (1 + u) * T ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-c_out * E) := by
      rw [show T ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * E) by
        dsimp only [T]; rw [← Real.exp_mul, mul_comm]]
      exact ((mul_le_mul_of_nonneg_right h1u_exp (Real.exp_pos _).le).trans_eq
        (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr (by nlinarith only [hco1, hE_pos]))
    have hterm2 : L ^ A₀ * T ^ (-(1 : ℝ)) ≤ Real.exp (-c_out * E) := by
      rw [show T ^ (-(1 : ℝ)) = Real.exp (-E) by dsimp only [T]; rw [← Real.exp_mul, mul_neg_one]]
      exact ((mul_le_mul_of_nonneg_right hL_pow_bd (Real.exp_pos _).le).trans_eq
        (Real.exp_add _ _).symm).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hc_kv_le, hco1, hE_pos]))
    have hterm3 : L ^ A₀ * Real.exp (-δ * u) ≤ Real.exp (-c_out * E) :=
      ((mul_le_mul_of_nonneg_right hL_pow_bd (Real.exp_pos _).le).trans_eq
        (Real.exp_add _ _).symm).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hδu_ge, hco2, hE_pos]))
    have hrect_bd' : ‖∫ t in (-T)..T, cesaroIntegrand x (((1 + 1 / u : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) * L ^ A₀ * (x ^ 2 * Real.exp (-δ * u)) +
          (216 * Cζ * C₀) * x ^ 2 * L ^ A₀ * T ^ (-(1 : ℝ)) := by simpa only [Mζ', u] using hrect_bd
    have hadd_bd : |totientCesaroSum x - x ^ 3 / Real.pi ^ 2| ≤
        (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) * (x ^ 2 * (L ^ A₀ * Real.exp (-δ * u))) +
          (216 * Cζ * C₀) * x ^ 2 * (L ^ A₀ * T ^ (-(1 : ℝ))) +
          (864 * Cζ) * x ^ 2 * ((1 + u) * T ^ (-(1 / 4 : ℝ))) :=
      (hshift_bd.trans (add_le_add hrect_bd'
        (le_refl ((864 * Cζ) * x ^ 2 * (1 + u) * T ^ (-(1 / 4 : ℝ)))))).trans_eq
        (by ring)
    have hM1_nn : 0 ≤ 8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀ := by
      have : 0 ≤ Mζ' := zero_le_one.trans (le_max_left 1 Mζ); positivity
    have hC_le1 : 864 * Cζ + 216 * Cζ * C₀ + (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) ≤ C_large := by
      dsimp only [C_large]; linarith only []
    have hExp_eq : -c_out * (Real.log x) ^ (3 / 5 : ℝ) * (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ)) =
        -c_out * E := by dsimp only [E, u]; ring
    rw [hExp_eq]
    calc _ ≤ (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀) * (x ^ 2 * Real.exp (-c_out * E)) +
            (216 * Cζ * C₀) * x ^ 2 * Real.exp (-c_out * E) +
            (864 * Cζ) * x ^ 2 * Real.exp (-c_out * E) :=
          hadd_bd.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hterm3 (sq_nonneg x)) hM1_nn)
            (mul_le_mul_of_nonneg_left hterm2 (by positivity)))
          (mul_le_mul_of_nonneg_left hterm1 (by positivity)))
      _ = (864 * Cζ + 216 * Cζ * C₀ + (8 * T_comp * Mζ' * M₁ + 576 * Cζ * C₀)) *
            (x ^ 2 * Real.exp (-c_out * E)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hC_le1.trans (le_max_left _ _))
          (by positivity)).trans_eq (by ring)
  · refine (totientCesaroSum_sub_small_bd hc_out hx3 hx_small).trans ?_
    have hlogx : 0 ≤ Real.log x := (Real.log_pos (by linarith : 1 < x)).le
    have hllx : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (one_le_log_of_three_le hx3)
    have hnn : 0 ≤ x ^ 2 * Real.exp (-c_out * (Real.log x) ^ (3 / 5 : ℝ) *
        (Real.log (Real.log x)) ^ (-(1 / 5 : ℝ))) := by positivity
    rw [mul_assoc C_small, mul_assoc (max C_large C_small)]
    exact mul_le_mul_of_nonneg_right (le_max_right C_large C_small) hnn

/-- **Lemma 6 (`BalancedWords4.tex:309-315`)**: unconditional asymptotic formula for
`totientCesaroSum`:
`totientCesaroSum n - n^3 / π^2 = O(n^2 * exp(-c * (log n)^(3/5) * (log log n)^(-1/5)))`. -/
theorem exists_totientCesaroSum_sub_isBigO :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦ totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 *
          Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
            (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))) := by
  obtain ⟨c, hc, C, _, hbd⟩ := exists_totientCesaroSum_sub_le
  refine ⟨c, hc, IsBigO.of_bound C ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by linarith : (1 : ℝ) < n)).le
  have hlln : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (one_le_log_of_three_le hn3)
  have hrhs_pos : 0 ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
      (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_pos, ← mul_assoc]
  exact hbd (n : ℝ) hn3

/-- Decomposition of `totientTriangleSum n - (n^3 + 3 n^2) / π^2` into `totientCesaroSum` and
Mertens-type remainder terms. -/
lemma totientTriangleSum_sub_totientCesaroSum (n : ℕ) :
    (totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2 =
      (totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) +
        ((∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) + 1) := by
  have htri : (totientTriangleSum n : ℝ) =
      1 + totientCesaroSum (n : ℝ) + ∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) := by
    rw [totientTriangleSum_def, totientCesaroSum_def, Nat.floor_natCast]; push_cast
    have hsum : ∑ j ∈ Finset.Icc 1 n, (((n + 1 - j : ℕ) : ℝ) * (Nat.totient j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n, (((n : ℝ) - (j : ℝ)) * (Nat.totient j : ℝ) + (Nat.totient j : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.cast_sub ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)), Nat.cast_succ]; ring
    rw [hsum, Finset.sum_add_distrib]; ring
  rw [htri]; ring

private lemma abs_sum_totient_Icc_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2| ≤
      (n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2) := by
  have hraw := Nat.abs_sum_totient_Ioc_sub_le
    (Q := n) (u := 0) (v := 1) hn le_rfl zero_le_one le_rfl
  have hIoc : Finset.Ioc ⌊(0 : ℝ) * (n : ℝ)⌋₊ ⌊(1 : ℝ) * (n : ℝ)⌋₊ = Finset.Icc 1 n := by
    simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast]
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc] at hraw
  simpa only [show (3 : ℝ) / Real.pi ^ 2 * (1 ^ 2 - 0 ^ 2) * (n : ℝ) ^ 2 =
    3 * (n : ℝ) ^ 2 / Real.pi ^ 2 by ring] using hraw

private lemma abs_sum_totient_Icc_sub_quarter {n : ℕ} (hn : 3 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2| ≤
      24 * (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h1 := (Real.log_le_sub_one_of_pos h14).trans (sub_le_self _ zero_le_one)
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  calc _ ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2) := abs_sum_totient_Icc_sub_le (by omega)
    _ ≤ 6 * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    _ ≤ 6 * ((n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
    _ = 24 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [hpow]

private lemma abs_sum_totient_Icc_sub_add_one_le {n : ℕ} (hn : 3 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2 + 1| ≤
      28 * (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have habs := abs_add_le
    (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) 1
  rw [abs_one] at habs
  have h1le : 1 ≤ (n : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  linarith [abs_sum_totient_Icc_sub_quarter hn]

/-- **Eq. (7) / Lemma 6 (`BalancedWords4.tex:309-315, 376-379`)**: quantitative asymptotic for
`totientTriangleSum n`:
`totientTriangleSum n - (n^3 + 3 n^2) / π^2 =`
`O(n^2 * exp(-c * (log n)^(3/5) * (log log n)^(-1/5)))`. -/
theorem exists_totientTriangleSum_sub_isBigO :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦
        (totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 *
          Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
            (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))) := by
  obtain ⟨c, hc, hO⟩ := exists_totientCesaroSum_sub_isBigO
  refine ⟨c, hc, (hO.add (IsBigO.of_bound 28 ?_)).congr_left
    fun n ↦ (totientTriangleSum_sub_totientCesaroSum n).symm⟩
  have hrat : Tendsto (fun u : ℝ ↦ c * u ^ (-(2 / 5 : ℝ)) * (Real.log u) ^ (-(1 / 5 : ℝ)) - 1 / 2)
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
    simpa using ((tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num))).mul
      ((tendsto_rpow_neg_atTop (by norm_num)).comp Real.tendsto_log_atTop)).sub_const (1 / 2 : ℝ)
  have hrate : Tendsto (fun u : ℝ ↦ c * u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)) - u / 2)
      atTop atBot :=
    (tendsto_id.atTop_mul_neg (by norm_num : -(1 / 2 : ℝ) < 0) hrat).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun u hu ↦ by
        have hpow : u * u ^ (-(2 / 5 : ℝ)) = u ^ (3 / 5 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one u]
          rw [← Real.rpow_add hu]; congr 1; norm_num
        dsimp only [id_eq]
        calc _ = c * (u * u ^ (-(2 / 5 : ℝ))) * (Real.log u) ^ (-(1 / 5 : ℝ)) - u / 2 := by
              ring
          _ = _ := by rw [hpow])
  filter_upwards [eventually_ge_atTop 3,
    (hrate.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_le_atBot 0]
    with n hn hc_le
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by linarith : (1 : ℝ) < n)).le
  have hlln : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (one_le_log_of_three_le hn3)
  have hexp_ge : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) * (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) := by
    have hle_neg : -(Real.log (n : ℝ)) / 2 ≤
        -c * (Real.log n) ^ (3 / 5 : ℝ) * (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)) := by
      dsimp only [Function.comp_apply] at hc_le; linarith
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) = Real.exp (-(Real.log (n : ℝ)) / 2) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hle_neg
  have hpow54 : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_exponent_le
      (by linarith) (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)).trans_eq ?_
    conv_rhs => arg 1; rw [← Real.rpow_two (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hnn : 0 ≤ (n : ℝ) ^ 2 *
      Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
        (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact (abs_sum_totient_Icc_sub_add_one_le hn).trans
    (mul_le_mul_of_nonneg_left
      (hpow54.trans (mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _))) (by norm_num))


end Papers.arxiv_2103_13619
