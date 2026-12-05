module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Gamma-Ratio and Hermitian Matrix Tools for High-Dimensional Confidence Regions

This module develops auxiliary Gamma-ratio estimates, Hermitian matrix square-root $\ell_p$ bounds,
and weakly-correlated coordinate subset selection needed in the analysis of $s$-sparsely convex
high-dimensional confidence regions, proved under standard Lean axioms:

1. **Gamma ratio bounds**: logarithmic convexity of `Real.Gamma` together with Gauss's digamma
   series gives `Γ(1 / p + 1) / Γ(s / p + 1) ^ (1 / s) ≤ exp (-1 / (6 * p ^ 2))` for `2 ≤ s` and
   `2 ≤ p`, and Stirling's lower bound gives uniform convergence below `1 / M` on compact intervals
   `[2, P₀]` as `s → ∞`.
2. **Ellipsoid $\ell_p$ bound for `CFC.sqrt S`**: for a positive-definite Hermitian matrix `S` with
   eigenvalues in `[c, C]` and diagonal bounded by `M_diag`, at most one coordinate of `S^{1/2} y`
   can exceed `√(M_diag * (1 - c / (2 * C))) * ‖y‖`, yielding a dimension-free $\ell_2 \to \ell_p$
   operator norm bound for `2 ≤ p`.
3. **Greedy weakly-correlated subset**: given a positive-semidefinite Hermitian matrix with
   eigenvalues in `[0, C]`, each row has squared $\ell_2$ norm at most `C ^ 2`, and greedy
   peeling extracts a subset `T ⊆ S` with `|S| ≤ (1 + C ^ 2 / ε ^ 2) * |T|` whose distinct
   entries satisfy `|A i j| ≤ ε`.

## Main declarations

* `Papers.arxiv_2105_09028.gamma_div_gamma_rpow_le_exp_neg`,
  `Papers.arxiv_2105_09028.tendsto_gamma_ratio_uniform`: uniform and exponential Gamma ratio
  bounds for `2 ≤ s` and `2 ≤ p`.
* `Papers.arxiv_2105_09028.rpow_sum_mulVec_sqrt_le`: dimension-free $\ell_2 \to \ell_p$ norm
  bound for the matrix square root `CFC.sqrt S`.
* `Papers.arxiv_2105_09028.sum_sq_submatrix_row_le`,
  `Papers.arxiv_2105_09028.greedy_weakly_correlated_subset`: row sum-of-squares bound and
  greedy extraction of a weakly correlated coordinate subset.

## Source correspondence

Supporting analytic and matrix tools for Theorem 1 (``) in
`HDCR/main_section.tex` (`arXiv:2105.09028`, publication date
`2021-05-19`, manuscript version `August 2020`).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter Set
open scoped MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Gamma ratio bounds for `2 ≤ s` and `2 ≤ p` -/

section GammaRatioBounds

open Real

private lemma gaussTerm_diff_eq {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / (((1 + 2 * u : ℝ) : ℂ) + n)) -
        (1 / ((n : ℂ) + 1) - 1 / (((1 + u : ℝ) : ℂ) + n)) =
      ((u / ((1 + u + n) * (1 + 2 * u + n)) : ℝ) : ℂ) := by
  have hn1 : ((1 + u : ℝ) : ℂ) + n ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2 : ((1 + 2 * u : ℝ) : ℂ) + n ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcancel : (1 / ((n : ℂ) + 1) - 1 / (((1 + 2 * u : ℝ) : ℂ) + n)) -
      (1 / ((n : ℂ) + 1) - 1 / (((1 + u : ℝ) : ℂ) + n)) =
      1 / (((1 + u : ℝ) : ℂ) + n) - 1 / (((1 + 2 * u : ℝ) : ℂ) + n) := by ring
  rw [hcancel, div_sub_div _ _ hn1 hn2]
  push_cast
  congr 1
  ring

private lemma summable_gaussTerm_diff {u : ℝ} (hu : 0 ≤ u) :
    Summable fun n : ℕ ↦ ((u / ((1 + u + n) * (1 + 2 * u + n)) : ℝ) : ℂ) :=
  ((Complex.summable_gaussSeries ((1 + 2 * u : ℝ) : ℂ)).sub
    (Complex.summable_gaussSeries ((1 + u : ℝ) : ℂ))).congr fun n ↦ gaussTerm_diff_eq hu n

private lemma digamma_one_add_two_mul_sub_digamma_one_add {u : ℝ} (hu : 0 ≤ u) :
    digamma (1 + 2 * u) - digamma (1 + u) =
      ∑' n : ℕ, u / ((1 + u + n) * (1 + 2 * u + n)) := by
  have h1 : ∀ m : ℕ, ((1 + u : ℝ) : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : ∀ m : ℕ, ((1 + 2 * u : ℝ) : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs1 := Complex.summable_gaussSeries ((1 + u : ℝ) : ℂ)
  have hs2 := Complex.summable_gaussSeries ((1 + 2 * u : ℝ) : ℂ)
  have hsC := summable_gaussTerm_diff hu
  have hc : Complex.digamma ((1 + 2 * u : ℝ) : ℂ) - Complex.digamma ((1 + u : ℝ) : ℂ) =
      ∑' n : ℕ, ((u / ((1 + u + n) * (1 + 2 * u + n)) : ℝ) : ℂ) := by
    rw [Complex.digamma_eq_gaussSeries h2, Complex.digamma_eq_gaussSeries h1]
    have hsub : (-eulerMascheroniConstant +
          ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 + 2 * u : ℝ) : ℂ) + n))) -
        (-eulerMascheroniConstant +
          ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 + u : ℝ) : ℂ) + n))) =
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 + 2 * u : ℝ) : ℂ) + n))) -
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 + u : ℝ) : ℂ) + n))) := by ring
    rw [hsub, ← hs2.tsum_sub hs1]
    exact tsum_congr fun n ↦ gaussTerm_diff_eq hu n
  have hre := congrArg Complex.re hc
  rw [Complex.digamma_ofReal, Complex.digamma_ofReal,
    ← Complex.ofReal_sub, Complex.ofReal_re] at hre
  have hmap : (∑' n : ℕ, ((u / ((1 + u + n) * (1 + 2 * u + n)) : ℝ) : ℂ)).re =
      ∑' n : ℕ, u / ((1 + u + n) * (1 + 2 * u + n)) := by
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsC]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.reCLM_apply, Complex.ofReal_re]
  exact hre.trans hmap

private lemma div_three_le_digamma_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u / 3 ≤ digamma (1 + 2 * u) - digamma (1 + u) := by
  rw [digamma_one_add_two_mul_sub_digamma_one_add hu0]
  have hs : Summable fun n : ℕ ↦ u / ((1 + u + n) * (1 + 2 * u + n)) :=
    (Complex.reCLM.summable (summable_gaussTerm_diff hu0)).congr fun n ↦ by
      rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hle0 : u / ((1 + u) * (1 + 2 * u)) ≤
      ∑' n : ℕ, u / ((1 + u + n) * (1 + 2 * u + n)) := by
    simpa using hs.le_tsum 0 fun n _ ↦ by positivity
  have hprod : (1 + u) * (1 + 2 * u) ≤ 3 := by nlinarith
  have hdiv : u / 3 ≤ u / ((1 + u) * (1 + 2 * u)) :=
    div_le_div_of_nonneg_left hu0 (by positivity) hprod
  exact hdiv.trans hle0

private lemma sq_div_six_le_half_log_Gamma_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ^ 2 / 6 ≤ (1 / 2) * log (Gamma (1 + 2 * u)) - log (Gamma (1 + u)) := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2) * log (Gamma (1 + 2 * t)) - log (Gamma (1 + t)) - t ^ 2 / 6
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (digamma (1 + 2 * t) - digamma (1 + t) - t / 3) t := by
    intro t ht
    have ht1 : ∀ m : ℕ, 1 + t ≠ -(m : ℝ) := fun m h ↦ by
      linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
    have ht2 : ∀ m : ℕ, 1 + 2 * t ≠ -(m : ℝ) := fun m h ↦ by
      linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
    have hlin2 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).const_add 1
    have hlin1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ log (Gamma (1 + 2 * s))) (digamma (1 + 2 * t) * 2) t := by
      simpa [Function.comp_def] using (hasDerivAt_log_Gamma ht2).comp t hlin2
    have hd2 : HasDerivAt (fun s : ℝ ↦ log (Gamma (1 + s))) (digamma (1 + t)) t := by
      simpa [Function.comp_def] using ((hasDerivAt_log_Gamma ht1).comp t hlin1).congr_deriv
        (mul_one _)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 6) (t / 3) t :=
      ((hasDerivAt_pow 2 t).div_const 6).congr_deriv (by ring)
    exact (((hd1.const_mul (1 / 2)).sub hd2).sub hd3).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hf_deriv t ht').deriv]
    exact sub_nonneg.mpr (div_three_le_digamma_sub ht'.1 ht'.2)
  have hf0 : f 0 = 0 := by simp [f, Gamma_one]
  have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- For `s ≥ 2` and `p ≥ 2`, the Gamma ratio `Γ(1 / p + 1) / Γ(s / p + 1) ^ (1 / s)` is at most
`exp (-1 / (6 * p ^ 2))`. -/
theorem gamma_div_gamma_rpow_le_exp_neg {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : 2 ≤ p) :
    Gamma (1 / p + 1) / Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) ≤ exp (-1 / (6 * p ^ 2)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs_ge2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hp_pos : 0 < p := by linarith
  let u : ℝ := 1 / p
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 2 := by dsimp [u]; exact one_div_le_one_div_of_le (by norm_num) hp
  have hconv := convexOn_log_Gamma.2
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by positivity : 0 < 1 + (s : ℝ) * u))
    (show (0 : ℝ) ≤ 1 - 2 / (s : ℝ) by rw [sub_nonneg, div_le_one hs_pos]; exact hs_ge2)
    (show (0 : ℝ) ≤ 2 / (s : ℝ) by positivity)
    (by ring)
  have hpt : (1 - 2 / (s : ℝ)) • (1 : ℝ) + (2 / (s : ℝ)) • (1 + (s : ℝ) * u) = 1 + 2 * u := by
    simp only [smul_eq_mul]
    field_simp [hs_pos.ne']
    ring
  rw [hpt] at hconv
  simp only [Function.comp_apply, smul_eq_mul, Gamma_one, log_one, mul_zero, zero_add] at hconv
  have hhalf : (1 / 2) * log (Gamma (1 + 2 * u)) ≤
      (1 / (s : ℝ)) * log (Gamma (1 + (s : ℝ) * u)) := by
    have hmul := mul_le_mul_of_nonneg_left hconv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrhs : (1 / 2) * ((2 / (s : ℝ)) * log (Gamma (1 + (s : ℝ) * u))) =
        (1 / (s : ℝ)) * log (Gamma (1 + (s : ℝ) * u)) := by ring
    rwa [hrhs] at hmul
  have hcombo := sq_div_six_le_half_log_Gamma_sub hu0 hu1
  have hg1 : 0 < Gamma (1 / p + 1) := Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Gamma ((s : ℝ) / p + 1) := Gamma_pos_of_pos (by positivity)
  have hlog : log (Gamma (1 / p + 1) / Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) ≤
      -1 / (6 * p ^ 2) := by
    rw [log_div hg1.ne' (rpow_pos_of_pos hg2 _).ne', log_rpow hg2,
      show 1 / p + 1 = 1 + u by dsimp [u]; ring,
      show (s : ℝ) / p + 1 = 1 + (s : ℝ) * u by dsimp [u]; ring,
      show -1 / (6 * p ^ 2) = -(u ^ 2 / 6) by dsimp [u]; ring]
    linarith
  have hexp := exp_le_exp.mpr hlog
  rwa [exp_log (div_pos hg1 (rpow_pos_of_pos hg2 _))] at hexp

/-- For every upper exponent bound `P₀ ≥ 2` and positive multiplier `M > 0`, there exists `s₀ ≥ 2`
such that `Γ(1 / p + 1) / Γ(s / p + 1) ^ (1 / s) * M < 1` uniformly for all `s ≥ s₀` and
`p ∈ [2, P₀]`. -/
theorem tendsto_gamma_ratio_uniform {P₀ M : ℝ} (hP₀ : 2 ≤ P₀) (hM : 0 < M) :
    ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ p ∈ Set.Icc 2 P₀,
      Gamma (1 / p + 1) / Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) * M < 1 := by
  let B : ℝ := max 1 (M ^ P₀)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBM : M ^ P₀ ≤ B := le_max_right _ _
  let s₀ : ℕ := max 2 (Nat.ceil (P₀ * exp 1 * B) + 1)
  refine ⟨s₀, le_max_left _ _, fun s hs p hp ↦ ?_⟩
  have hs0 : P₀ * exp 1 * B + 1 ≤ s := by
    have h1 : Nat.ceil (P₀ * exp 1 * B) + 1 ≤ s := (le_max_right _ _).trans hs
    have h2 : (Nat.ceil (P₀ * exp 1 * B) : ℝ) + 1 ≤ s := by exact_mod_cast h1
    linarith [Nat.le_ceil (P₀ * exp 1 * B)]
  have hs_pos : (0 : ℝ) < s := by
    have h2 : 2 ≤ s := (le_max_left _ _).trans hs
    exact_mod_cast (by omega : 0 < s)
  have hp_pos : 0 < p := by linarith [hp.1]
  have hP₀_pos : 0 < P₀ := by linarith
  have hnum_le_one : Gamma (1 / p + 1) ≤ 1 := by
    have h1p : (0 : ℝ) ≤ 1 / p := by positivity
    have h2 : 1 / p + 1 ≤ 2 := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp.1
      linarith
    have hconv := convexOn_log_Gamma.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (show (0 : ℝ) ≤ 2 - (1 / p + 1) by linarith)
      (show (0 : ℝ) ≤ (1 / p + 1) - 1 by linarith) (by ring)
    have hpt : (2 - (1 / p + 1)) • (1 : ℝ) + ((1 / p + 1) - 1) • (2 : ℝ) = 1 / p + 1 := by
      simp only [smul_eq_mul]; ring
    rw [hpt] at hconv
    simp only [Function.comp_apply, smul_eq_mul, Gamma_one, Gamma_two, log_one, mul_zero,
      add_zero] at hconv
    exact (log_nonpos_iff (Gamma_pos_of_pos (show 0 < 1 / p + 1 by positivity)).le).mp hconv
  let t : ℝ := (s : ℝ) / p + 1
  have ht_ge_div : (s : ℝ) / P₀ ≤ t := by
    dsimp [t]
    have hdiv : (s : ℝ) / P₀ ≤ (s : ℝ) / p := div_le_div_of_nonneg_left hs_pos.le hp_pos hp.2
    linarith
  have hdiv_gt : exp 1 * B < (s : ℝ) / P₀ := by
    rw [lt_div_iff₀ hP₀_pos]
    linarith
  have ht_gt_two : 2 < t := by
    have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hmul : 2 ≤ exp 1 * B := by nlinarith
    linarith
  have ht_pos : 0 < t := by linarith
  have hstir := sqrt_two_pi_mul_rpow_lt_Gamma ht_pos
  have hfac_ge_one : 1 ≤ sqrt (2 * π) * exp (-1) * sqrt t := by
    have hsq : (exp 1) ^ 2 < (sqrt (2 * π) * sqrt t) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), sq_sqrt ht_pos.le]
      have hpi : 3 < π := pi_gt_three
      have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      have he_sq : (exp 1) ^ 2 < 9 := by nlinarith [exp_pos 1]
      nlinarith
    have hgt : exp 1 < sqrt (2 * π) * sqrt t :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [exp_neg]
    have he_pos : 0 < exp 1 := exp_pos 1
    calc (1 : ℝ) = exp 1 * (exp 1)⁻¹ := (mul_inv_cancel₀ he_pos.ne').symm
      _ ≤ (sqrt (2 * π) * sqrt t) * (exp 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hgt.le (inv_nonneg.mpr he_pos.le)
      _ = sqrt (2 * π) * (exp 1)⁻¹ * sqrt t := by ring
  have hgt_pow : (t / exp 1) ^ ((s : ℝ) / p) < Gamma t := by
    have hpow_div : (t / exp 1) ^ ((s : ℝ) / p) =
        t ^ ((s : ℝ) / p) * exp (-((s : ℝ) / p)) := by
      rw [div_rpow ht_pos.le (exp_pos 1).le, exp_one_rpow, div_eq_mul_inv, ← exp_neg]
    have hfac_eq : sqrt (2 * π) * t ^ (t - 1 / 2) * exp (-t) =
        (sqrt (2 * π) * exp (-1) * sqrt t) * (t / exp 1) ^ ((s : ℝ) / p) := by
      rw [show t - 1 / 2 = (1 / 2 : ℝ) + (s : ℝ) / p by dsimp [t]; ring,
        rpow_add ht_pos, ← sqrt_eq_rpow, show -t = -1 + -((s : ℝ) / p) by dsimp [t]; ring,
        exp_add, hpow_div]
      ring
    rw [hfac_eq] at hstir
    have h1 : (t / exp 1) ^ ((s : ℝ) / p) ≤
        (sqrt (2 * π) * exp (-1) * sqrt t) * (t / exp 1) ^ ((s : ℝ) / p) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hfac_ge_one (rpow_nonneg (by positivity) _)
    exact h1.trans_lt hstir
  have hM_lt_denom : M < Gamma t ^ (1 / (s : ℝ)) := by
    have ht_div_gt : B < t / exp 1 := by
      rw [lt_div_iff₀ (exp_pos 1)]
      calc B * exp 1 = exp 1 * B := mul_comm _ _
        _ < (s : ℝ) / P₀ := hdiv_gt
        _ ≤ t := ht_ge_div
    have ht_div_gt1 : 1 < t / exp 1 := hB1.trans_lt ht_div_gt
    have ht_div_gtM : M ^ P₀ < t / exp 1 := hBM.trans_lt ht_div_gt
    have hrpow_M : M < (t / exp 1) ^ (1 / P₀) := by
      have h := rpow_lt_rpow (rpow_pos_of_pos hM P₀).le ht_div_gtM (by positivity : 0 < 1 / P₀)
      rwa [← rpow_mul hM.le, mul_one_div_cancel hP₀_pos.ne', rpow_one] at h
    have hrpow_p : (t / exp 1) ^ (1 / P₀) ≤ (t / exp 1) ^ (1 / p) :=
      rpow_le_rpow_of_exponent_le ht_div_gt1.le (one_div_le_one_div_of_le hp_pos hp.2)
    have hrpow_s : (t / exp 1) ^ (1 / p) < Gamma t ^ (1 / (s : ℝ)) := by
      have h := rpow_lt_rpow (rpow_pos_of_pos (by positivity) _).le hgt_pow
        (by positivity : 0 < 1 / (s : ℝ))
      rwa [← rpow_mul (by positivity),
        show (s : ℝ) / p * (1 / (s : ℝ)) = 1 / p by field_simp [hs_pos.ne']] at h
    exact hrpow_M.trans_le hrpow_p |>.trans hrpow_s
  have hden_pos : 0 < Gamma t ^ (1 / (s : ℝ)) := rpow_pos_of_pos (Gamma_pos_of_pos ht_pos) _
  calc Gamma (1 / p + 1) / Gamma t ^ (1 / (s : ℝ)) * M
      ≤ 1 / Gamma t ^ (1 / (s : ℝ)) * M := by gcongr
    _ = M / Gamma t ^ (1 / (s : ℝ)) := by ring
    _ < 1 := (div_lt_one hden_pos).mpr hM_lt_denom

end GammaRatioBounds

/-! ### 2. Ellipsoid `ℓ_p` norm bound for `CFC.sqrt S` (`p ≥ 2`) -/

section MatrixTools

open Matrix

private lemma rayleigh_bounds_of_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C : ℝ} (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (z : EuclideanSpace ℝ ι) :
    c * ‖z‖ ^ 2 ≤ ⟪z, S.toEuclideanLin z⟫ ∧ ⟪z, S.toEuclideanLin z⟫ ≤ C * ‖z‖ ^ 2 := by
  let b := hS.eigenvectorBasis
  have hz : z = ∑ j, ⟪b j, z⟫ • b j := (b.sum_repr' z).symm
  have hnorm : ‖z‖ ^ 2 = ∑ j, ‖⟪b j, z⟫‖ ^ 2 := (b.sum_sq_norm_inner_right z).symm
  have hquad : ⟪z, S.toEuclideanLin z⟫ = ∑ j, hS.eigenvalues j * ‖⟪b j, z⟫‖ ^ 2 := by
    conv_lhs => rw [hz]
    exact hS.inner_toEuclideanLin_sum_smul_eigenvectorBasis fun j ↦ ⟪b j, z⟫
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j).2 (sq_nonneg _)⟩

private lemma norm_sq_toEuclideanCLM_sqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_psd : S.PosSemidef) (z : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 = ⟪z, S.toEuclideanLin z⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.coe_coe,
    coe_toEuclideanCLM_eq_toEuclideanLin, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hmul : toEuclideanLin (CFC.sqrt S) (toEuclideanLin (CFC.sqrt S) z) =
      toEuclideanLin S z := by
    rw [← LinearMap.comp_apply, toEuclideanLin, ← toLpLin_mul_same,
      CFC.sqrt_mul_sqrt_self S hS_psd.nonneg]
  rw [hmul]

private lemma pair_sq_le_two_mul_diag_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C M_diag : ℝ} (hc : 0 < c)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (hdiag : ∀ j, S j j ≤ M_diag) (hcM : c ≤ M_diag)
    (y : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) :
    (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp i ^ 2 +
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j ^ 2 ≤ (2 * M_diag - c) * ‖y‖ ^ 2 := by
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ hc.le.trans (heig k).1
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let e : ι → EuclideanSpace ℝ ι := fun k ↦ EuclideanSpace.single k 1
  have hA_sym : ∀ w₁ w₂, ⟪w₁, A w₂⟫ = ⟪A w₁, w₂⟫ := fun w₁ w₂ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      show star (CFC.sqrt S) = CFC.sqrt S from
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hcoord (k : ι) : (A y).ofLp k = ⟪A (e k), y⟫ := by
    rw [← hA_sym (e k) y]
    simp [e, EuclideanSpace.inner_single_left]
  have he_S (a b : ι) : ⟪e a, S.toEuclideanLin (e b)⟫ = S a b := by
    simp [e, EuclideanSpace.inner_single_left, toLpLin_apply, mulVec_single]
  let u₁ : ℝ := (A y).ofLp i
  let u₂ : ℝ := (A y).ofLp j
  set s := u₁ ^ 2 + u₂ ^ 2
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u₁) (sq_nonneg u₂) : 0 ≤ s) with hs0 | hs_pos
  · rw [show s = 0 from hs0.symm]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  let z₁ : EuclideanSpace ℝ ι := u₁ • e i + u₂ • e j
  let z₂ : EuclideanSpace ℝ ι := (-u₂) • e i + u₁ • e j
  have hin_z₁ : ⟪A z₁, y⟫ = s := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, ← hcoord]
    dsimp [s, u₁, u₂]; ring
  have hcs : s ^ 2 ≤ ⟪z₁, S.toEuclideanLin z₁⟫ * ‖y‖ ^ 2 := by
    calc s ^ 2 = ⟪A z₁, y⟫ ^ 2 := by rw [hin_z₁]
      _ = |⟪A z₁, y⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖A z₁‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A z₁) y) 2
      _ = ‖A z₁‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ = ⟪z₁, S.toEuclideanLin z₁⟫ * ‖y‖ ^ 2 := by rw [norm_sq_toEuclideanCLM_sqrt_eq hS_psd]
  have he_orth : ⟪e i, e j⟫ = 0 := by
    simp [e, EuclideanSpace.inner_single_left, hij.symm]
  have he_orth' : ⟪e j, e i⟫ = 0 := by rw [real_inner_comm, he_orth]
  have he_one (k : ι) : ⟪e k, e k⟫ = 1 := by simp [e]
  have hz₂_norm : ‖z₂‖ ^ 2 = s := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [z₂]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, he_one, he_orth, he_orth', mul_one, mul_zero, add_zero,
      zero_add]
    dsimp [s]; ring
  have hz₂_lb : c * s ≤ ⟪z₂, S.toEuclideanLin z₂⟫ := by
    simpa only [hz₂_norm] using (rayleigh_bounds_of_eigenvalues_mem_Icc hS heig z₂).1
  have hSji : S j i = S i j := by simpa using (hS.apply j i).symm
  have hsum_quad : ⟪z₁, S.toEuclideanLin z₁⟫ + ⟪z₂, S.toEuclideanLin z₂⟫ =
      s * (S i i + S j j) := by
    dsimp [z₁, z₂]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, he_S, hSji]
    dsimp [s]; ring
  have hz₁_ub : ⟪z₁, S.toEuclideanLin z₁⟫ ≤ s * (2 * M_diag - c) := by
    have hdiag_sum : S i i + S j j ≤ 2 * M_diag := by linarith [hdiag i, hdiag j]
    have h1 : ⟪z₁, S.toEuclideanLin z₁⟫ + c * s ≤ s * (2 * M_diag) := by
      calc ⟪z₁, S.toEuclideanLin z₁⟫ + c * s
          ≤ ⟪z₁, S.toEuclideanLin z₁⟫ + ⟪z₂, S.toEuclideanLin z₂⟫ := by linarith
        _ = s * (S i i + S j j) := hsum_quad
        _ ≤ s * (2 * M_diag) := mul_le_mul_of_nonneg_left hdiag_sum hs_pos.le
    linarith
  have hs_sq_le : s ^ 2 ≤ s * ((2 * M_diag - c) * ‖y‖ ^ 2) :=
    hcs.trans (le_trans (mul_le_mul_of_nonneg_right hz₁_ub (sq_nonneg _)) (by ring_nf; rfl))
  exact (mul_le_mul_iff_right₀ hs_pos).mp (by linarith)

private lemma coord_sq_le_diag_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_psd : S.PosSemidef) (y : EuclideanSpace ℝ ι) (j : ι) :
    (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j ^ 2 ≤ S j j * ‖y‖ ^ 2 := by
  let A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hcoord : (A y).ofLp j = ⟪A e, y⟫ := by
    have he : (A y).ofLp j = ⟪e, A y⟫ := by simp [e, EuclideanSpace.inner_single_left]
    have hadj : A.adjoint = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        show star (CFC.sqrt S) = CFC.sqrt S from
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
    rw [he, ← hadj, ContinuousLinearMap.adjoint_inner_right, hadj]
  calc (A y).ofLp j ^ 2 = ⟪A e, y⟫ ^ 2 := by rw [hcoord]
    _ = |⟪A e, y⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖A e‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖A e‖ ^ 2 * ‖y‖ ^ 2 := by ring
    _ = ⟪e, S.toEuclideanLin e⟫ * ‖y‖ ^ 2 := by rw [norm_sq_toEuclideanCLM_sqrt_eq hS_psd]
    _ = S j j * ‖y‖ ^ 2 := by
        simp [e, EuclideanSpace.inner_single_left, toLpLin_apply, mulVec_single]

private lemma rpow_sum_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (∑ j : ι, |x j| ^ p) ^ (1 / p) ≤ Real.sqrt (∑ j : ι, |x j| ^ 2) := by
  let s₂ : ℝ := ∑ j : ι, |x j| ^ 2
  have hs₂_nonneg : 0 ≤ s₂ := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hs₂_nonneg with hs0 | hs_pos
  · have hx0 : ∀ j, x j = 0 := fun j ↦ by
      have hle : |x j| ^ 2 ≤ s₂ :=
        Finset.single_le_sum (f := fun k ↦ |x k| ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hsq0 : |x j| ^ 2 = 0 := le_antisymm (hle.trans hs0.symm.le) (sq_nonneg _)
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hp_pos : 0 < p := by linarith
    simp [hx0, Real.zero_rpow (inv_ne_zero hp_pos.ne'), Real.zero_rpow hp_pos.ne']
  have hr_pos : 0 < Real.sqrt s₂ := Real.sqrt_pos.mpr hs_pos
  have hterm (j : ι) : (|x j| / Real.sqrt s₂) ^ p ≤ (|x j| / Real.sqrt s₂) ^ 2 := by
    have hle1 : |x j| / Real.sqrt s₂ ≤ 1 := by
      rw [div_le_one hr_pos]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun k ↦ |x k| ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (abs_nonneg _) hr_pos.le) hle1 (by linarith) hp
  have hsum : ∑ j : ι, (|x j| / Real.sqrt s₂) ^ p ≤ 1 := by
    calc ∑ j : ι, (|x j| / Real.sqrt s₂) ^ p
        ≤ ∑ j : ι, (|x j| / Real.sqrt s₂) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : ι, |x j| ^ 2) / s₂ := by
          simp_rw [div_pow, Real.sq_sqrt hs₂_nonneg, ← Finset.sum_div]
      _ = 1 := div_self hs_pos.ne'
  have hsum' : ∑ j : ι, |x j| ^ p ≤ (Real.sqrt s₂) ^ p := by
    have hfac : ∑ j : ι, (|x j| / Real.sqrt s₂) ^ p =
        (∑ j : ι, |x j| ^ p) / (Real.sqrt s₂) ^ p := by
      simp_rw [Real.div_rpow (abs_nonneg _) hr_pos.le, ← Finset.sum_div]
    rw [hfac, div_le_one (Real.rpow_pos_of_pos hr_pos _)] at hsum
    exact hsum
  calc (∑ j : ι, |x j| ^ p) ^ (1 / p)
      ≤ ((Real.sqrt s₂) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum'
          (by positivity)
    _ = Real.sqrt s₂ := by
        rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one]

private lemma rpow_sum_mulVec_sqrt_le_of_norm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C M_diag : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (hdiag : ∀ j, S j j ≤ M_diag) (hcM : c ≤ M_diag)
    {y : EuclideanSpace ℝ ι} (hy : ‖y‖ = 1) {p : ℝ} (hp : 2 ≤ p) :
    (∑ j : ι, |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j| ^ p) ^ (1 / p) ≤
      Real.sqrt M_diag * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  have hM_pos : 0 < M_diag := hc.trans_le hcM
  have hS_psd : S.PosSemidef :=
    hS.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ hc.le.trans (heig k).1
  have h1c : 0 ≤ 1 - c / (2 * C) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hbase : 1 ≤ 1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) := by
    have h1 : 0 ≤ (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg h1c _)
    linarith
  let x : ι → ℝ := (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp
  have hx_l2 : ∑ j : ι, |x j| ^ 2 ≤ C := by
    have hnorm_sq : ∑ j : ι, |x j| ^ 2 = ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y‖ ^ 2 := by
      simp_rw [sq_abs]
      simp [x, PiLp.norm_sq_eq_of_L2]
    rw [hnorm_sq, norm_sq_toEuclideanCLM_sqrt_eq hS_psd]
    simpa [hy] using (rayleigh_bounds_of_eigenvalues_mem_Icc hS heig y).2
  rcases le_or_gt C M_diag with hCM | hMC
  · have hr : Real.sqrt (∑ j : ι, |x j| ^ 2) ≤ Real.sqrt M_diag :=
      Real.sqrt_le_sqrt (hx_l2.trans hCM)
    have hrpow : 1 ≤ (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) :=
      Real.one_le_rpow hbase (by positivity)
    calc (∑ j : ι, |x j| ^ p) ^ (1 / p)
        ≤ Real.sqrt (∑ j : ι, |x j| ^ 2) := rpow_sum_le_sqrt_sum_sq x hp
      _ ≤ Real.sqrt M_diag := hr
      _ ≤ Real.sqrt M_diag * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hrpow
  have hsum_small (s : Finset ι) (hs : ∀ j ∈ s, |x j| ^ 2 ≤ M_diag * (1 - c / (2 * C))) :
      ∑ j ∈ s, |x j| ^ p ≤
        (Real.sqrt M_diag) ^ p * ((C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) := by
    have hterm (j : ι) (hj : j ∈ s) :
        |x j| ^ p ≤ |x j| ^ 2 * (M_diag * (1 - c / (2 * C))) ^ ((p - 2) / 2) := by
      have hp_eq : |x j| ^ p = |x j| ^ (2 : ℝ) * |x j| ^ (p - 2) := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith)]
        congr 1; ring
      have hpow_le : |x j| ^ (p - 2) ≤ (M_diag * (1 - c / (2 * C))) ^ ((p - 2) / 2) := by
        have hsq : |x j| ^ (p - 2) = (|x j| ^ 2) ^ ((p - 2) / 2) := by
          rw [← Real.rpow_natCast |x j| 2, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
        rw [hsq]
        exact Real.rpow_le_rpow (sq_nonneg _) (hs j hj) (by positivity)
      rw [hp_eq, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hsum1 : ∑ j ∈ s, |x j| ^ p ≤
        (∑ j ∈ s, |x j| ^ 2) * (M_diag * (1 - c / (2 * C))) ^ ((p - 2) / 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hs_l2 : ∑ j ∈ s, |x j| ^ 2 ≤ C :=
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _).trans hx_l2
    have hC_le : C ≤ M_diag * (C / c) := by
      have h1 : 1 ≤ M_diag / c := (one_le_div hc).mpr hcM
      calc C = 1 * C := (one_mul C).symm
        _ ≤ (M_diag / c) * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = M_diag * (C / c) := by ring
    have hM_pow : M_diag * M_diag ^ ((p - 2) / 2) = (Real.sqrt M_diag) ^ p := by
      calc M_diag * M_diag ^ ((p - 2) / 2)
          = M_diag ^ (1 : ℝ) * M_diag ^ ((p - 2) / 2) := by rw [Real.rpow_one]
        _ = M_diag ^ (p / 2) := by
            rw [← Real.rpow_add hM_pos]; congr 1; ring
        _ = (Real.sqrt M_diag) ^ p := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; congr 1; ring
    calc ∑ j ∈ s, |x j| ^ p
        ≤ (∑ j ∈ s, |x j| ^ 2) * (M_diag * (1 - c / (2 * C))) ^ ((p - 2) / 2) := hsum1
      _ ≤ (M_diag * (C / c)) * (M_diag ^ ((p - 2) / 2) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) := by
          rw [← Real.mul_rpow hM_pos.le h1c]
          exact mul_le_mul_of_nonneg_right (hs_l2.trans hC_le) (Real.rpow_nonneg (by positivity) _)
      _ = (M_diag * M_diag ^ ((p - 2) / 2)) * ((C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) := by
          ring
      _ = (Real.sqrt M_diag) ^ p * ((C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) := by rw [hM_pow]
  have hsum_all : ∑ j : ι, |x j| ^ p ≤
      (Real.sqrt M_diag) ^ p * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) := by
    by_cases hall : ∀ j : ι, |x j| ^ 2 ≤ M_diag * (1 - c / (2 * C))
    · have h1 := hsum_small Finset.univ fun j _ ↦ hall j
      have h2 : (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) ≤
          1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |x j| ^ p) (Finset.mem_univ i₀)]
      have hi₀_sq : |x i₀| ^ 2 ≤ M_diag := by
        have h := coord_sq_le_diag_mul_norm_sq hS_psd y i₀
        rw [hy, one_pow, mul_one] at h
        simpa only [sq_abs] using h.trans (hdiag i₀)
      have hi₀_p : |x i₀| ^ p ≤ (Real.sqrt M_diag) ^ p := by
        have hsq : |x i₀| ^ p = (|x i₀| ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast |x i₀| 2, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
        have hM_eq : M_diag ^ (p / 2) = (Real.sqrt M_diag) ^ p := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; congr 1; ring
        rw [hsq, ← hM_eq]
        exact Real.rpow_le_rpow (sq_nonneg _) hi₀_sq (by positivity)
      have hother : ∀ j ∈ Finset.univ.erase i₀, |x j| ^ 2 ≤ M_diag * (1 - c / (2 * C)) := by
        intro j hj
        have hij : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hpair := pair_sq_le_two_mul_diag_sub hS hc heig hdiag hcM y hij
        rw [hy, one_pow, mul_one] at hpair
        have hle : |x j| ^ 2 ≤ 2 * M_diag - c - |x i₀| ^ 2 := by
          simp only [x, sq_abs] at hpair ⊢; linarith
        have hMC' : 0 ≤ c * (1 - M_diag / C) :=
          mul_nonneg hc.le (sub_nonneg.mpr ((div_le_one hC_pos).mpr hMC.le))
        have halg : 2 * M_diag - c - M_diag * (1 - c / (2 * C)) =
            M_diag * (1 - c / (2 * C)) - c * (1 - M_diag / C) := by
          field_simp [hC_pos.ne']
          ring
        linarith [hi₀]
      have hrest := hsum_small (Finset.univ.erase i₀) hother
      linarith
  have hp_pos : 0 < p := by linarith
  calc (∑ j : ι, |x j| ^ p) ^ (1 / p)
      ≤ ((Real.sqrt M_diag) ^ p * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2))) ^
          (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_all (by positivity)
    _ = ((Real.sqrt M_diag) ^ p) ^ (1 / p) *
          (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by linarith)
    _ = Real.sqrt M_diag * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) := by
        rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Dimension-free `ℓ₂ → ℓ_p` norm bound for the matrix square root `CFC.sqrt S` (`2 ≤ p`) when `S`
is Hermitian with eigenvalues in `[c, C]` (`0 < c ≤ C`) and diagonal entries bounded by `M_diag`. -/
theorem rpow_sum_mulVec_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c C M_diag : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (hdiag : ∀ j, S j j ≤ M_diag) (hcM : c ≤ M_diag)
    (y : EuclideanSpace ℝ ι) {p : ℝ} (hp : 2 ≤ p) :
    (∑ j : ι, |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j| ^ p) ^ (1 / p) ≤
      Real.sqrt M_diag * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) * ‖y‖ := by
  have hp_pos : 0 < p := by linarith
  by_cases hy0 : y = 0
  · subst hy0
    simp [Real.zero_rpow (inv_ne_zero hp_pos.ne'), Real.zero_rpow hp_pos.ne']
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let u : EuclideanSpace ℝ ι := (‖y‖⁻¹) • y
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hyn.ne']
  have hy_eq : y = ‖y‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hyn.ne']
  have hscale :
      (∑ j : ι, |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j| ^ p) ^ (1 / p) =
        ‖y‖ * (∑ j : ι, |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u).ofLp j| ^ p) ^ (1 / p) := by
    have hcoord (j : ι) :
        |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y).ofLp j| ^ p =
          ‖y‖ ^ p * |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u).ofLp j| ^ p := by
      conv_lhs => rw [hy_eq, map_smul]
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hyn.le]
      exact Real.mul_rpow hyn.le (abs_nonneg _)
    simp_rw [hcoord, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hyn.le _)
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hyn.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hscale]
  have h1 := rpow_sum_mulVec_sqrt_le_of_norm_one hS hc hcC heig hdiag hcM hu hp
  calc ‖y‖ * (∑ j : ι, |(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u).ofLp j| ^ p) ^ (1 / p)
      ≤ ‖y‖ * (Real.sqrt M_diag *
          (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left h1 hyn.le
    _ = Real.sqrt M_diag * (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) * ‖y‖ := by
        ring

/-! ### 3. Greedy weakly-correlated subset selection -/

/-- For a Hermitian matrix `A` with all eigenvalues in `[0, C]`, the sum of squares of entries in
each row restricted to `S` is at most `C ^ 2`. -/
theorem sum_sq_submatrix_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {C : ℝ} (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc 0 C) (i : ι) :
    ∑ j ∈ S, A i j ^ 2 ≤ C ^ 2 := by
  let b := hA.eigenvectorBasis
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he_norm : ‖e‖ ^ 2 = 1 := by simp [e, PiLp.norm_single]
  have hA_norm : ‖A.toEuclideanLin e‖ ^ 2 ≤ C ^ 2 := by
    have he_repr : e = ∑ k, ⟪b k, e⟫ • b k := (b.sum_repr' e).symm
    have hnorm_e : ∑ k, ‖⟪b k, e⟫‖ ^ 2 = 1 := by
      simpa [he_norm] using b.sum_sq_norm_inner_right e
    have hA_repr : A.toEuclideanLin e = ∑ k, (hA.eigenvalues k * ⟪b k, e⟫) • b k := by
      conv_lhs => rw [he_repr, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hA.toEuclideanLin_eigenvectorBasis, smul_smul, RCLike.ofReal_real_eq_id]
      dsimp only [b]
      simp [mul_comm]
    have hnorm_Ae : ‖A.toEuclideanLin e‖ ^ 2 = ∑ k, (hA.eigenvalues k * ⟪b k, e⟫) ^ 2 := by
      rw [hA_repr, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [sq]
    rw [hnorm_Ae]
    calc ∑ k, (hA.eigenvalues k * ⟪b k, e⟫) ^ 2
        = ∑ k, hA.eigenvalues k ^ 2 * ‖⟪b k, e⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]; ring
      _ ≤ ∑ k, C ^ 2 * ‖⟪b k, e⟫‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (heig k).1 (heig k).2 2
      _ = C ^ 2 * ∑ k, ‖⟪b k, e⟫‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = C ^ 2 := by rw [hnorm_e, mul_one]
  have hrow_eq : ∑ j : ι, A i j ^ 2 = ‖A.toEuclideanLin e‖ ^ 2 := by
    have hcoord (j : ι) : (A.toEuclideanLin e).ofLp j = A i j := by
      have hsym : A j i = A i j := by simpa using (hA.apply j i).symm
      simp [e, toLpLin_apply, mulVec_single, hsym]
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord]
  exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _).trans (hrow_eq.le.trans hA_norm)

/-- Greedy extraction of a weakly correlated subset: given `S` and a Hermitian matrix `A` with
eigenvalues in `[0, C]`, there exists `T ⊆ S` with `|S| ≤ (1 + C ^ 2 / ε ^ 2) * |T|` such that
`|A i j| ≤ ε` for all distinct `i, j ∈ T`. -/
theorem greedy_weakly_correlated_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {C ε : ℝ} (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc 0 C) (hε : 0 < ε) :
    ∃ T ⊆ S, (S.card : ℝ) ≤ (1 + C ^ 2 / ε ^ 2) * (T.card : ℝ) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |A i j| ≤ ε := by
  suffices h : ∀ n : ℕ, ∀ S : Finset ι, S.card = n →
      ∃ T ⊆ S, (S.card : ℝ) ≤ (1 + C ^ 2 / ε ^ 2) * (T.card : ℝ) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |A i j| ≤ ε from h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    let B : Finset ι := (S.erase i₀).filter fun j ↦ ε < |A i₀ j|
    let S' : Finset ι := (S.erase i₀) \ B
    have hS'_ss : S' ⊆ S.erase i₀ := Finset.sdiff_subset
    have hS'_lt : S'.card < n := by
      rw [← hcard]
      exact (Finset.card_le_card hS'_ss).trans_lt (Finset.card_erase_lt_of_mem hi₀)
    obtain ⟨T', hT'S', hT'card, hT'pair⟩ := ih S'.card hS'_lt S' rfl
    have hi₀_not_T' : i₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hS'_ss (hT'S' h))).1 rfl
    refine ⟨insert i₀ T', Finset.insert_subset_iff.mpr ⟨hi₀, hT'S'.trans (hS'_ss.trans
      (Finset.erase_subset _ _))⟩, ?_, ?_⟩
    · have hB_card : (B.card : ℝ) ≤ C ^ 2 / ε ^ 2 := by
        have hsum : (B.card : ℝ) * ε ^ 2 ≤ ∑ j ∈ B, A i₀ j ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hlt : ε < |A i₀ j| := (Finset.mem_filter.mp hj).2
          simpa only [sq_abs] using (pow_lt_pow_left₀ hlt hε.le (by decide : 2 ≠ 0)).le
        have hrow : ∑ j ∈ B, A i₀ j ^ 2 ≤ C ^ 2 := sum_sq_submatrix_row_le B hA heig i₀
        exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (hsum.trans hrow)
      have hdecomp : S.card = 1 + B.card + S'.card := by
        have hsub : B ⊆ S.erase i₀ := Finset.filter_subset _ _
        have hcard_le : B.card ≤ (S.erase i₀).card := Finset.card_le_card hsub
        have hsdiff : S'.card = (S.erase i₀).card - B.card := by
          simp [S', Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have hadd : (S.erase i₀).card + 1 = S.card := Finset.card_erase_add_one hi₀
        omega
      have hT_card : (insert i₀ T').card = T'.card + 1 := Finset.card_insert_of_notMem hi₀_not_T'
      have hB_cast : (S.card : ℝ) = 1 + (B.card : ℝ) + (S'.card : ℝ) := by exact_mod_cast hdecomp
      have hT_cast : ((insert i₀ T').card : ℝ) = (T'.card : ℝ) + 1 := by exact_mod_cast hT_card
      rw [hB_cast, hT_cast]
      nlinarith
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hi_eq | hi' <;>
        rcases Finset.mem_insert.mp hj with hj_eq | hj'
      · exact (hij (hi_eq.trans hj_eq.symm)).elim
      · have hj_mem := hT'S' hj'
        have hj_er : j ∈ S.erase i₀ := (Finset.mem_sdiff.mp hj_mem).1
        have hj_notB : j ∉ B := (Finset.mem_sdiff.mp hj_mem).2
        rw [hi_eq]
        by_contra hlt
        exact hj_notB (Finset.mem_filter.mpr ⟨hj_er, lt_of_not_ge hlt⟩)
      · have hi_mem := hT'S' hi'
        have hi_er : i ∈ S.erase i₀ := (Finset.mem_sdiff.mp hi_mem).1
        have hi_notB : i ∉ B := (Finset.mem_sdiff.mp hi_mem).2
        have hsym : A i j = A j i := by simpa using hA.apply j i
        rw [hsym, hj_eq]
        by_contra hlt
        exact hi_notB (Finset.mem_filter.mpr ⟨hi_er, lt_of_not_ge hlt⟩)
      · exact hT'pair i hi' j hj' hij

end MatrixTools

end Papers.arxiv_2105_09028

end
