module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weighted Power-Sum Asymptotics, Cesàro Bounds, and Autocorrelation Decay

Analytic foundations under standard Lean axioms for variance scaling and delay-dependent Hurst
exponent asymptotics of Gaussian processes with stationary increments from Gutjahr, Hale, Keller,
Blum, and Winter (`arXiv:2111.08661v1`). This module establishes:

1. Superlinear divergence and logarithmic growth exponent `β + 2` for the linearly weighted power
   sums `∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β` when `β ≥ -1`, together with a sharp
   `O(n)` upper bound when `β < -1`.
2. Cesàro convergence, `EReal`-valued Stolz–Cesàro `liminf`/`limsup` sandwich bounds, dyadic
   subsequence `liminf`/`limsup` comparisons on `ℝ≥0`, and bounded real-valued `liminf`/`limsup`
   transfer corollaries.
3. Characterization of polynomial autocorrelation decay `|c(τ)| * τ ^ β → 0` for `β > 1 / 2` under
   asymptotic power-law scaling `c(τ) / τ ^ (2 * H - 2) → C ≠ 0`, together with the resulting
   square-summability `∑' k : ℕ, c(k) ^ 2 < ∞` and a boundedness witness for `β < 1 / 2`.

## Main declarations

* `exists_linear_lt_weighted_rpow_sum`: for `β ≥ -1`, `τ₀ : ℕ`, and `C > 0`, eventually
  `C * n < ∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β`.
* `tendsto_log_weighted_rpow_sum_div_log`: for `β ≥ -1` and `τ₀ : ℕ`,
  `log (∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β) / log n → β + 2` as `n → ∞`.
* `not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one`: sharpness of `β ≥ -1`, giving `C > 0`
  such that `∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β ≤ C * n` for `β < -1` and `1 ≤ τ₀ ≤ n`.
* `not_forall_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one`: negation of the arbitrary-slope
  superlinear lower bound when `β < -1` and `1 ≤ τ₀`.
* `tendsto_cesaro_of_tendsto`: Cesàro averages `(1 / n) * ∑ i < n, a i` preserve convergence of
  `a : ℕ → ℝ`.
* `ereal_liminf_le_and_le_limsup_of_tendsto_cesaro`: if the Cesàro averages of `a : ℕ → ℝ`
  converge to `H`, then `liminf a ≤ H ≤ limsup a` in `EReal`.
* `eq_of_tendsto_and_tendsto_cesaro`: uniqueness of the limit of `a` and of its Cesàro averages.
* `ereal_liminf_nnreal_le_dyadic`: `EReal` lower limit along `τ : ℝ≥0` is bounded above by the
  dyadic lower limit along `2 ^ n`.
* `ereal_limsup_dyadic_le_nnreal`: `EReal` dyadic upper limit along `2 ^ n` is bounded above by
  the upper limit along `τ : ℝ≥0`.
* `le_limsup_of_le_ereal_limsup`, `liminf_le_of_ereal_liminf_le`,
  `liminf_le_and_le_limsup_of_ereal`: transfer of `EReal` `liminf`/`limsup` bounds to real-valued
  `Filter.liminf`/`Filter.limsup` under eventual boundedness.
* `exists_gt_half_tendsto_abs_mul_rpow_zero_iff`: under `c(τ) / τ ^ (2 * H - 2) → C ≠ 0`,
  existence of `β > 1 / 2` with `|c(τ)| * τ ^ β → 0` is equivalent to `H < 3 / 4`.
* `summable_sq_natCast_of_exists_gt_half_tendsto_zero`: existence of `β > 1 / 2` with
  `|c(τ)| * τ ^ β → 0` implies `Summable (fun k : ℕ ↦ (c k) ^ 2)`.
* `exists_lt_half_tendsto_abs_mul_rpow_zero_of_bdd`: every bounded function `c : ℝ≥0 → ℝ`
  satisfies `|c(τ)| * τ ^ β → 0` at `β = -1 < 1 / 2`.

## Source correspondence

* `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
  * `\label{lem:1}`, `\label{eq:ineq-lem1}`, `\label{eq:ineq2-lem1}` (Appendix, lines 811--854):
    `exists_linear_lt_weighted_rpow_sum`, `tendsto_log_weighted_rpow_sum_div_log`, together with
    sharpness witnesses `not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one` and
    `not_forall_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one`.
  * `\label{thm:1}` proof (Appendix, lines 1055--1070): `tendsto_cesaro_of_tendsto`,
    `ereal_liminf_le_and_le_limsup_of_tendsto_cesaro`, `eq_of_tendsto_and_tendsto_cesaro`,
    `ereal_liminf_nnreal_le_dyadic`, `ereal_limsup_dyadic_le_nnreal`,
    `le_limsup_of_le_ereal_limsup`, `liminf_le_of_ereal_liminf_le`,
    `liminf_le_and_le_limsup_of_ereal`.
  * `\label{eq:betacond}` (Section 2.4, lines 425--429):
    `exists_gt_half_tendsto_abs_mul_rpow_zero_iff`,
    `summable_sq_natCast_of_exists_gt_half_tendsto_zero`,
    `exists_lt_half_tendsto_abs_mul_rpow_zero_of_bdd`.

## Formalization Notes

* In `arXiv:2111.08661v1`, Section 2.4, equation (7) (`\label{eq:betacond}`, lines 425--429), the
  decay condition for asymptotic normality is printed as `|c(τ)| · τ^β → 0` as `τ → ∞` for some
  `β < 0.5`, followed immediately by the remark that this condition holds under `(A5)` when
  `0 < H < 0.75`. As witnessed by `exists_lt_half_tendsto_abs_mul_rpow_zero_of_bdd` with `β = -1`,
  the literal `< 0.5` inequality holds trivially for every bounded function `c` (regardless of
  `H`). Reversing the inequality to `β > 0.5` yields square-summability of integer
  autocorrelations (`summable_sq_natCast_of_exists_gt_half_tendsto_zero`) required by the cited
  central limit theorem of Arcones (1994) and Sinn and Keller (2011), and matches the stated
  threshold `H < 3 / 4` (`0.75`) under `(A5)` (`exists_gt_half_tendsto_abs_mul_rpow_zero_iff`).
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Papers.arxiv_2111_08661

/-! ### Appendix Lemma 1: Linearly weighted power sums and sharpness -/

private lemma weighted_rpow_term_nonneg (β : ℝ) {n k : ℕ} (hk : k < n) :
    0 ≤ ((n : ℝ) - k) * (k : ℝ) ^ β := by
  have hsub : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk.le)
  exact mul_nonneg hsub (Real.rpow_nonneg (Nat.cast_nonneg k) β)

private lemma rpow_lower_bound_of_mem_dyadic_quarter (β : ℝ) {n k : ℕ} (hn : 8 ≤ n)
    (hk : k ∈ Finset.Ico (n / 4) (n / 2)) :
    min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β ≤ (k : ℝ) ^ β := by
  rw [Finset.mem_Ico] at hk
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hk_ge_n8 : (n : ℝ) / 8 ≤ k := by
    have hnat : n ≤ 8 * k := by omega
    have hcast : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk_le_n : (k : ℝ) ≤ n := by
    have hnat : k ≤ n := by omega
    exact_mod_cast hnat
  rcases le_or_gt 0 β with hβ | hβ
  · calc
      min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β
          ≤ (1 / 8 : ℝ) ^ β * (n : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn_pos.le β)
      _ = ((1 / 8 : ℝ) * n) ^ β := (Real.mul_rpow (by positivity) hn_pos.le).symm
      _ = ((n : ℝ) / 8) ^ β := by ring_nf
      _ ≤ (k : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hk_ge_n8 hβ
  · calc
      min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β
          ≤ 1 * (n : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_pos.le β)
      _ = (n : ℝ) ^ β := one_mul _
      _ ≤ (k : ℝ) ^ β := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_n hβ.le

private lemma weighted_rpow_sum_lower_bound (β : ℝ) (τ₀ : ℕ) {n : ℕ}
    (hn : max (4 * τ₀ + 4) 8 ≤ n) :
    (min 1 ((1 / 8 : ℝ) ^ β) / 16) * (n : ℝ) ^ (β + 2) ≤
      ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β := by
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hnτ : 4 * τ₀ + 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsub_set : Finset.Ico (n / 4) (n / 2) ⊆ Finset.Ico τ₀ n := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  have hc_pos : 0 < min 1 ((1 / 8 : ℝ) ^ β) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) β)
  have hcard : (n : ℝ) / 8 ≤ ((Finset.Ico (n / 4) (n / 2)).card : ℝ) := by
    rw [Nat.card_Ico]
    have hnat : n ≤ 8 * (n / 2 - n / 4) := by omega
    have hcast : (n : ℝ) ≤ 8 * ((n / 2 - n / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm : ∀ k ∈ Finset.Ico (n / 4) (n / 2),
      ((n : ℝ) / 2) * (min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β) ≤
        ((n : ℝ) - k) * (k : ℝ) ^ β := by
    intro k hk
    have hk_lt : k < n / 2 := (Finset.mem_Ico.mp hk).2
    have hnk : (n : ℝ) / 2 ≤ (n : ℝ) - k := by
      have hnat : 2 * k < n := by omega
      have hcast : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hnat
      linarith
    exact mul_le_mul hnk (rpow_lower_bound_of_mem_dyadic_quarter β hn8 hk)
      (mul_nonneg hc_pos.le (Real.rpow_nonneg hn_pos.le β)) (by linarith)
  calc
    (min 1 ((1 / 8 : ℝ) ^ β) / 16) * (n : ℝ) ^ (β + 2)
        = ((n : ℝ) / 8) * (((n : ℝ) / 2) * (min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β)) := by
          rw [Real.rpow_add hn_pos, Real.rpow_two]
          ring
    _ ≤ ((Finset.Ico (n / 4) (n / 2)).card : ℝ) *
          (((n : ℝ) / 2) * (min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β)) := by
          gcongr
    _ = ∑ _k ∈ Finset.Ico (n / 4) (n / 2),
          ((n : ℝ) / 2) * (min 1 ((1 / 8 : ℝ) ^ β) * (n : ℝ) ^ β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico (n / 4) (n / 2), ((n : ℝ) - k) * (k : ℝ) ^ β :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set
            (fun k hk _ ↦ weighted_rpow_term_nonneg β (Finset.mem_Ico.mp hk).2)

private lemma sum_Ico_one_rpow_le_of_gt_neg_one {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ β ≤
      max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 1) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  rcases le_or_gt 0 β with hβ0 | hβ0
  · calc
      ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ β
          ≤ ∑ _k ∈ Finset.Ico 1 n, (n : ℝ) ^ β := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).2.le
            exact Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le hβ0
      _ = ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ β := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ β := by
            gcongr
            exact Nat.cast_le.mpr (Nat.sub_le n 1)
      _ = 1 * (n : ℝ) ^ (β + 1) := by
            rw [Real.rpow_add_one hn_pos.ne', one_mul, mul_comm]
      _ ≤ max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 1) := by
            gcongr
            exact le_max_left _ _
  · let m := Nat.log 2 n
    have hm_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hsub : Finset.Ico 1 n ⊆ Finset.Ico 1 (2 ^ (m + 1)) :=
      Finset.Ico_subset_Ico_right hn_lt.le
    have hantitone : ∀ ⦃a b : ℕ⦄, 0 < a → a ≤ b → (b : ℝ) ^ β ≤ (a : ℝ) ^ β := by
      intro a b ha hab
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab) hβ0.le
    have hr_gt : 1 < (2 : ℝ) ^ (β + 1) :=
      Real.one_lt_rpow one_lt_two (by linarith)
    have hr_sub_pos : 0 < (2 : ℝ) ^ (β + 1) - 1 := sub_pos.mpr hr_gt
    have hcond := Finset.le_sum_condensed' (f := fun k : ℕ ↦ (k : ℝ) ^ β) hantitone (m + 1)
    have hgeom : ∑ j ∈ Finset.range (m + 1), (2 ^ j) • ((2 ^ j : ℕ) : ℝ) ^ β =
        ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (β + 1)) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (β + 1)) j, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    calc
      ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ β
          ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ (m + 1)), (k : ℝ) ^ β :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) β)
      _ ≤ ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (β + 1)) ^ j := by
            rwa [hgeom] at hcond
      _ = (((2 : ℝ) ^ (β + 1)) ^ (m + 1) - 1) / ((2 : ℝ) ^ (β + 1) - 1) :=
            geom_sum_eq hr_gt.ne' (m + 1)
      _ ≤ ((2 : ℝ) ^ (β + 1)) ^ (m + 1) / ((2 : ℝ) ^ (β + 1) - 1) := by
            gcongr
            linarith
      _ = ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (((2 ^ m : ℕ) : ℝ) ^ (β + 1)) := by
            rw [pow_succ', Nat.cast_pow, Nat.cast_ofNat,
              ← Real.rpow_natCast ((2 : ℝ) ^ (β + 1)) m, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm (β + 1) (m : ℝ)]
            ring
      _ ≤ ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 1) := by
            have hdiv_pos : 0 ≤ (2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1) := by positivity
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm_le) (by linarith)) hdiv_pos
      _ ≤ max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 1) := by
            gcongr
            exact le_max_right _ _

private lemma weighted_rpow_sum_upper_bound_of_gt_neg_one {β : ℝ} (hβ : -1 < β) (τ₀ : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β ≤
      (1 + max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1))) * (n : ℝ) ^ (β + 2) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : Finset.Ico τ₀ n ⊆ Finset.Ico 0 n := Finset.Ico_subset_Ico_left (Nat.zero_le τ₀)
  have h0_term : ((n : ℝ) - (0 : ℕ)) * ((0 : ℕ) : ℝ) ^ β ≤ (n : ℝ) ^ (β + 2) := by
    simp only [Nat.cast_zero, sub_zero]
    have h0pow : (0 : ℝ) ^ β ≤ 1 := by
      by_cases h0 : β = 0
      · simp [h0]
      · simp [Real.zero_rpow h0]
    calc
      (n : ℝ) * (0 : ℝ) ^ β ≤ (n : ℝ) * 1 := by gcongr
      _ = (n : ℝ) ^ (1 : ℝ) := by rw [mul_one, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (β + 2) := Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith)
  have h1_sum : ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * (k : ℝ) ^ β ≤
      max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 2) := by
    calc
      ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * (k : ℝ) ^ β
          ≤ ∑ k ∈ Finset.Ico 1 n, (n : ℝ) * (k : ℝ) ^ β := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hle : (n : ℝ) - k ≤ n := sub_le_self _ (Nat.cast_nonneg k)
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg k) β)
      _ = (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ β := (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ) * (max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_one_rpow_le_of_gt_neg_one hβ hn) hn_pos.le
      _ = max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 2) := by
            have hrp : (n : ℝ) ^ (β + 2) = (n : ℝ) ^ (β + 1) * (n : ℝ) := by
              rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add_one hn_pos.ne']
            rw [hrp]
            ring
  calc
    ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β
        ≤ ∑ k ∈ Finset.Ico 0 n, ((n : ℝ) - k) * (k : ℝ) ^ β :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k hk _ ↦ weighted_rpow_term_nonneg β (Finset.mem_Ico.mp hk).2)
    _ = ((n : ℝ) - (0 : ℕ)) * ((0 : ℕ) : ℝ) ^ β +
          ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * (k : ℝ) ^ β := by
          rw [Finset.sum_eq_sum_Ico_succ_bot hn]
    _ ≤ (n : ℝ) ^ (β + 2) +
          max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) * (n : ℝ) ^ (β + 2) :=
          add_le_add h0_term h1_sum
    _ = (1 + max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1))) * (n : ℝ) ^ (β + 2) := by ring

private lemma sum_Ico_inv_eq_harmonic_sub {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (k : ℝ)⁻¹ = (harmonic (n - 1) : ℝ) - (harmonic (m - 1) : ℝ) := by
  have h1 : ∀ d : ℕ, (harmonic d : ℝ) = ∑ k ∈ Finset.Ico 1 (d + 1), (k : ℝ)⁻¹ := by
    intro d
    rw [harmonic_eq_sum_Icc, Finset.Ico_add_one_right_eq_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Rat.cast_inv, Rat.cast_natCast]
  have hm1 : m - 1 + 1 = m := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [h1 (n - 1), h1 (m - 1), hm1, hn1, eq_sub_iff_add_eq',
    Finset.sum_Ico_consecutive _ hm hmn]

private lemma weighted_neg_one_sum_eq (τ₀ : ℕ) {n : ℕ} (hn : max τ₀ 1 ≤ n) :
    ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) =
      (n : ℝ) * ((harmonic (n - 1) : ℝ) - (harmonic (max τ₀ 1 - 1) : ℝ)) -
        ((n - max τ₀ 1 : ℕ) : ℝ) := by
  let m := max τ₀ 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmn : m ≤ n := hn
  have hsplit : ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) =
      ∑ k ∈ Finset.Ico m n, ((n : ℝ) - k) * (k : ℝ)⁻¹ := by
    rcases eq_or_ne τ₀ 0 with rfl | hτ₀
    · have hm_eq : m = 1 := max_eq_right (Nat.zero_le 1)
      rw [hm_eq, Finset.sum_eq_sum_Ico_succ_bot (hm1.trans hmn)]
      simp only [Nat.cast_zero, Real.rpow_neg_one, inv_zero, mul_zero, zero_add]
    · have hm_eq : m = τ₀ := max_eq_left (Nat.one_le_iff_ne_zero.mpr hτ₀)
      rw [hm_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_neg_one]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico m n,
      ((n : ℝ) - k) * (k : ℝ)⁻¹ = (n : ℝ) * (k : ℝ)⁻¹ - 1 := by
    intro k hk
    have hk_pos : (k : ℝ) ≠ 0 := by
      have hk1 : 1 ≤ k := hm1.trans (Finset.mem_Ico.mp hk).1
      positivity
    rw [sub_mul, mul_inv_cancel₀ hk_pos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_Ico_inv_eq_harmonic_sub hm1 hmn, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- For every exponent `β ≥ -1`, starting index `τ₀ : ℕ`, and slope `C > 0`, the linearly
weighted power sum `∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β` strictly exceeds `C * n` for all
sufficiently large `n`. -/
theorem exists_linear_lt_weighted_rpow_sum {β : ℝ} (hβ : -1 ≤ β) (τ₀ : ℕ) {C : ℝ}
    (hC : 0 < C) :
    ∃ τ₁ > τ₀, ∀ n ≥ τ₁,
      C * (n : ℝ) < ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · let m := max τ₀ 1
    have htend : Tendsto
        (fun n : ℕ ↦ C⁻¹ * (Real.log (n : ℝ) - (harmonic (m - 1) : ℝ) - 1)) atTop atTop := by
      refine Tendsto.const_mul_atTop (inv_pos.mpr hC) ?_
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact Tendsto.atTop_add (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop 1).exists_forall_of_atTop
    refine ⟨max (max (τ₀ + 1) m) N, by omega, fun n hn ↦ ?_⟩
    have hnm : m ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn1 : 1 ≤ n := (le_max_right τ₀ 1).trans hnm
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hN_gt : C < Real.log (n : ℝ) - (harmonic (m - 1) : ℝ) - 1 := by
      have h1 := mul_lt_mul_of_pos_left (hN n ((le_max_right _ _).trans hn)) hC
      rwa [mul_one, mul_inv_cancel_left₀ hC.ne'] at h1
    have hlog_le : Real.log (n : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
      have hsub : n - 1 + 1 = n := by omega
      simpa [hsub] using log_add_one_le_harmonic (n - 1)
    have hsub_le : ((n - m : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n m)
    rw [weighted_neg_one_sum_eq τ₀ hnm]
    calc
      C * (n : ℝ)
          < (Real.log (n : ℝ) - (harmonic (m - 1) : ℝ) - 1) * (n : ℝ) :=
            mul_lt_mul_of_pos_right hN_gt hn_pos
      _ = (n : ℝ) * (Real.log (n : ℝ) - (harmonic (m - 1) : ℝ)) - (n : ℝ) := by ring
      _ ≤ (n : ℝ) * ((harmonic (n - 1) : ℝ) - (harmonic (m - 1) : ℝ)) -
            ((n - m : ℕ) : ℝ) := by
            have hmul : (n : ℝ) * (Real.log (n : ℝ) - (harmonic (m - 1) : ℝ)) ≤
                (n : ℝ) * ((harmonic (n - 1) : ℝ) - (harmonic (m - 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hlog_le _) hn_pos.le
            linarith
  · let c := min 1 ((1 / 8 : ℝ) ^ β) / 16
    have hc_pos : 0 < c := by
      dsimp [c]
      have hmin : 0 < min 1 ((1 / 8 : ℝ) ^ β) :=
        lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) β)
      positivity
    have htend : Tendsto (fun n : ℕ ↦ (c / C) * (n : ℝ) ^ (β + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hc_pos hC)
        ((tendsto_rpow_atTop (by linarith : 0 < β + 1)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop 1).exists_forall_of_atTop
    refine ⟨max (max (4 * τ₀ + 4) 8) N, by omega, fun n hn ↦ ?_⟩
    have hn_low : max (4 * τ₀ + 4) 8 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : 0 < (n : ℝ) := by
      have hn8 : 8 ≤ n := (le_max_right _ _).trans hn_low
      positivity
    have hN_gt : C < c * (n : ℝ) ^ (β + 1) := by
      have h1 := mul_lt_mul_of_pos_left (hN n ((le_max_right _ _).trans hn)) hC
      rwa [mul_one, ← mul_assoc, mul_div_cancel₀ _ hC.ne'] at h1
    calc
      C * (n : ℝ) < (c * (n : ℝ) ^ (β + 1)) * (n : ℝ) := mul_lt_mul_of_pos_right hN_gt hn_pos
      _ = c * (n : ℝ) ^ (β + 2) := by
            rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']
            ring_nf
      _ ≤ ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β :=
            weighted_rpow_sum_lower_bound β τ₀ hn_low

private lemma tendsto_const_div_log_natCast :
    ∀ a : ℝ, Tendsto (fun n : ℕ ↦ a / Real.log (n : ℝ)) atTop (𝓝 0) := by
  intro a
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- For every exponent `β ≥ -1` and starting index `τ₀ : ℕ`, the logarithmic growth ratio
`log (∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β) / log n` converges to `β + 2` as `n → ∞`. -/
theorem tendsto_log_weighted_rpow_sum_div_log {β : ℝ} (hβ : -1 ≤ β) (τ₀ : ℕ) :
    Tendsto (fun n : ℕ ↦
      Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) / Real.log (n : ℝ))
      atTop (𝓝 (β + 2)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · obtain ⟨τ₁, hτ₁, hlow⟩ :=
      exists_linear_lt_weighted_rpow_sum (le_refl (-1)) τ₀ zero_lt_one
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hbase.comp hlog_atTop
    have hupper_lim : Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + Real.log 2 / Real.log (n : ℝ) +
          Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 (-1 + 2)) := by
      have h1 : (-1 : ℝ) + 2 = 1 + 0 + 0 := by ring
      rw [h1]
      exact (tendsto_const_nhds.add (tendsto_const_div_log_natCast (Real.log 2))).add hloglog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [Ici_mem_atTop (max τ₁ 3), hlog_atTop.eventually_ge_atTop 1] with n hn hln1
      have hnτ₁ : τ₁ ≤ n := (le_max_left _ _).trans hn
      have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hln_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsum_gt : (n : ℝ) < ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) := by
        simpa only [one_mul] using hlow n hnτ₁
      have hlog_le : Real.log (n : ℝ) ≤
          Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ)) :=
        Real.log_le_log hn_pos hsum_gt.le
      rw [show (-1 : ℝ) + 2 = 1 by ring, le_div_iff₀ hln_pos, one_mul]
      exact hlog_le
    · filter_upwards [Ici_mem_atTop (max τ₁ 3), hlog_atTop.eventually_ge_atTop 1] with n hn hln1
      have hnτ₁ : τ₁ ≤ n := (le_max_left _ _).trans hn
      have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hln_pos : 0 < Real.log (n : ℝ) := by linarith
      have hsum_pos : 0 < ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) := by
        linarith [hlow n hnτ₁]
      have hsum_le : ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) ≤
          (n : ℝ) * (2 * Real.log (n : ℝ)) := by
        have hsub : Finset.Ico τ₀ n ⊆ Finset.Ico 0 n :=
          Finset.Ico_subset_Ico_left (Nat.zero_le τ₀)
        have hn1 : 1 ≤ n := by omega
        calc
          ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ)
              ≤ ∑ k ∈ Finset.Ico 0 n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun k hk _ ↦ weighted_rpow_term_nonneg (-1) (Finset.mem_Ico.mp hk).2)
          _ = ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * (k : ℝ)⁻¹ := by
                rw [Finset.sum_eq_sum_Ico_succ_bot hn1]
                simp only [Nat.cast_zero, Real.rpow_neg_one, inv_zero, mul_zero, zero_add]
          _ ≤ ∑ k ∈ Finset.Ico 1 n, (n : ℝ) * (k : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) (by positivity)
          _ = (n : ℝ) * ((harmonic (n - 1) : ℝ) - (harmonic (1 - 1) : ℝ)) := by
                rw [← Finset.mul_sum, sum_Ico_inv_eq_harmonic_sub (le_refl 1) hn1]
          _ = (n : ℝ) * (harmonic (n - 1) : ℝ) := by simp
          _ ≤ (n : ℝ) * (1 + Real.log ((n - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (n - 1)) hn_pos.le
          _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
                have hnm1_pos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
                have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1)
                exact mul_le_mul_of_nonneg_left
                  (by linarith [Real.log_le_log hnm1_pos hnm1_le]) hn_pos.le
          _ ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      have hlog_le : Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ)) ≤
          Real.log (n : ℝ) + Real.log 2 + Real.log (Real.log (n : ℝ)) := by
        calc
          Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ))
              ≤ Real.log ((n : ℝ) * (2 * Real.log (n : ℝ))) := Real.log_le_log hsum_pos hsum_le
          _ = Real.log (n : ℝ) + Real.log (2 * Real.log (n : ℝ)) :=
                Real.log_mul hn_pos.ne' (by positivity)
          _ = Real.log (n : ℝ) + (Real.log 2 + Real.log (Real.log (n : ℝ))) := by
                rw [Real.log_mul two_ne_zero hln_pos.ne']
          _ = Real.log (n : ℝ) + Real.log 2 + Real.log (Real.log (n : ℝ)) := by ring
      calc
        Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ (-1 : ℝ)) / Real.log (n : ℝ)
            ≤ (Real.log (n : ℝ) + Real.log 2 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hln_pos.le
        _ = 1 + Real.log 2 / Real.log (n : ℝ) +
              Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
              rw [add_div, add_div, div_self hln_pos.ne']
  · let c₁ := min 1 ((1 / 8 : ℝ) ^ β) / 16
    let c₂ := 1 + max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1))
    have hc₁_pos : 0 < c₁ := by
      dsimp [c₁]
      have hmin : 0 < min 1 ((1 / 8 : ℝ) ^ β) :=
        lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) β)
      positivity
    have hc₂_pos : 0 < c₂ := by
      dsimp [c₂]
      have hmax : 1 ≤ max 1 ((2 : ℝ) ^ (β + 1) / ((2 : ℝ) ^ (β + 1) - 1)) := le_max_left _ _
      linarith
    have hlim₁ : Tendsto (fun n : ℕ ↦ (β + 2) + Real.log c₁ / Real.log (n : ℝ))
        atTop (𝓝 (β + 2)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_log_natCast (Real.log c₁))
    have hlim₂ : Tendsto (fun n : ℕ ↦ (β + 2) + Real.log c₂ / Real.log (n : ℝ))
        atTop (𝓝 (β + 2)) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_log_natCast (Real.log c₂))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim₁ hlim₂ ?_ ?_
    · filter_upwards [Ici_mem_atTop (max (4 * τ₀ + 4) 8)] with n hn
      have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hn_gt_one : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
      have hlow : c₁ * (n : ℝ) ^ (β + 2) ≤
          ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β :=
        weighted_rpow_sum_lower_bound β τ₀ hn
      have hlow_pos : 0 < c₁ * (n : ℝ) ^ (β + 2) :=
        mul_pos hc₁_pos (Real.rpow_pos_of_pos hn_pos _)
      have hlog : Real.log c₁ + (β + 2) * Real.log (n : ℝ) ≤
          Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) := by
        calc
          Real.log c₁ + (β + 2) * Real.log (n : ℝ)
              = Real.log (c₁ * (n : ℝ) ^ (β + 2)) := by
                rw [Real.log_mul hc₁_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
                  Real.log_rpow hn_pos]
          _ ≤ Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) :=
                Real.log_le_log hlow_pos hlow
      calc
        (β + 2) + Real.log c₁ / Real.log (n : ℝ)
            = (Real.log c₁ + (β + 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hln_pos.ne', add_comm]
        _ ≤ Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right hlog hln_pos.le
    · filter_upwards [Ici_mem_atTop (max (4 * τ₀ + 4) 8)] with n hn
      have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hn_gt_one : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
      have hsum_pos : 0 < ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β :=
        (mul_pos hc₁_pos (Real.rpow_pos_of_pos hn_pos _)).trans_le
          (weighted_rpow_sum_lower_bound β τ₀ hn)
      have hupp : ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β ≤
          c₂ * (n : ℝ) ^ (β + 2) :=
        weighted_rpow_sum_upper_bound_of_gt_neg_one hβ_gt τ₀ hn1
      have hlog : Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) ≤
          Real.log c₂ + (β + 2) * Real.log (n : ℝ) := by
        calc
          Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β)
              ≤ Real.log (c₂ * (n : ℝ) ^ (β + 2)) := Real.log_le_log hsum_pos hupp
          _ = Real.log c₂ + (β + 2) * Real.log (n : ℝ) := by
                rw [Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
                  Real.log_rpow hn_pos]
      calc
        Real.log (∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β) / Real.log (n : ℝ)
            ≤ (Real.log c₂ + (β + 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right hlog hln_pos.le
        _ = (β + 2) + Real.log c₂ / Real.log (n : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hln_pos.ne', add_comm]

/-- Sharpness of the threshold `β ≥ -1`: for every `β < -1` and `1 ≤ τ₀`, the linearly weighted
power sum `∑ k ∈ Finset.Ico τ₀ n, (n - k) * k ^ β` is bounded above by `C * n` for a positive
constant `C` independent of `n ≥ τ₀`. -/
theorem not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one {β : ℝ} (hβ : β < -1) {τ₀ : ℕ}
    (hτ₀ : 1 ≤ τ₀) :
    ∃ C > 0, ∀ n ≥ τ₀,
      ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β ≤ C * (n : ℝ) := by
  have hsum : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ β) :=
    (Real.summable_nat_rpow.mpr hβ).comp_injective (add_left_injective 1)
  have htsum_nonneg : 0 ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ β :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg _) β
  refine ⟨1 + ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ β, by linarith, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hτ₀.trans hn
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hshift : ∑ k ∈ Finset.Ico τ₀ n, (k : ℝ) ^ β =
      ∑ j ∈ Finset.Ico (τ₀ - 1) (n - 1), ((j + 1 : ℕ) : ℝ) ^ β := by
    have hτ_eq : τ₀ - 1 + 1 = τ₀ := Nat.sub_add_cancel hτ₀
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    have hadd := (Finset.sum_Ico_add (fun k : ℕ ↦ (k : ℝ) ^ β) (τ₀ - 1) (n - 1) 1).symm
    rw [hτ_eq, hn_eq] at hadd
    exact hadd.trans (Finset.sum_congr rfl fun j _ ↦ by rw [add_comm])
  calc
    ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β
        ≤ ∑ k ∈ Finset.Ico τ₀ n, (n : ℝ) * (k : ℝ) ^ β := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k))
            (Real.rpow_nonneg (Nat.cast_nonneg k) β)
    _ = (n : ℝ) * ∑ k ∈ Finset.Ico τ₀ n, (k : ℝ) ^ β := (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ) * ∑ j ∈ Finset.Ico (τ₀ - 1) (n - 1), ((j + 1 : ℕ) : ℝ) ^ β := by rw [hshift]
    _ ≤ (n : ℝ) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) β) hn_nonneg
    _ ≤ (1 + ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ β) * (n : ℝ) := by nlinarith

/-- Corollary of `not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one`: when `β < -1` and
`1 ≤ τ₀`, the arbitrary-slope superlinear lower bound fails. -/
theorem not_forall_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one {β : ℝ} (hβ : β < -1)
    {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) :
    ¬∀ C > 0, ∃ τ₁ > τ₀, ∀ n ≥ τ₁,
      C * (n : ℝ) < ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β := by
  intro hall
  obtain ⟨C, hC_pos, hC_le⟩ := not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one hβ hτ₀
  obtain ⟨τ₁, hτ₁_gt, hτ₁_lt⟩ := hall C hC_pos
  have hlt := hτ₁_lt τ₁ (le_refl τ₁)
  have hle := hC_le τ₁ hτ₁_gt.le
  linarith

/-! ### Cesàro averages, Stolz–Cesàro `EReal` bounds, and dyadic subsequences -/

/-- If `a : ℕ → ℝ` converges to `L`, then its Cesàro averages `(1 / n) * ∑ i ∈ Finset.range n, a i`
also converge to `L`. -/
theorem tendsto_cesaro_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) atTop (𝓝 L) := by
  simpa only [one_div] using ha.cesaro

private lemma ereal_liminf_le_of_tendsto_cesaro {a : ℕ → ℝ} {H : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) atTop (𝓝 H)) :
    Filter.liminf (fun n : ℕ ↦ (a n : EReal)) atTop ≤ (H : EReal) := by
  by_contra! hgt
  have hexM : ∃ M : ℝ, H < M ∧ (M : EReal) < Filter.liminf (fun n : ℕ ↦ (a n : EReal)) atTop := by
    generalize hL : Filter.liminf (fun n : ℕ ↦ (a n : EReal)) atTop = L at hgt
    induction L using EReal.rec with
    | bot => exact absurd hgt (not_lt_bot)
    | coe r =>
      have hHr : H < r := EReal.coe_lt_coe_iff.mp hgt
      exact ⟨(H + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨H + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨M, hHM, hML⟩ := hexM
  have hev : ∀ᶠ n : ℕ in atTop, M < a n := by
    filter_upwards [eventually_lt_of_lt_liminf hML] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  let S₀ : ℝ := ∑ i ∈ Finset.range N, a i
  have hlow_lim : Tendsto (fun n : ℕ ↦ (S₀ - (N : ℝ) * M) * (n : ℝ)⁻¹ + M) atTop (𝓝 M) := by
    have h0 : Tendsto (fun n : ℕ ↦ (S₀ - (N : ℝ) * M) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hle : ∀ᶠ n : ℕ in atTop,
      (S₀ - (N : ℝ) * M) * (n : ℝ)⁻¹ + M ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i := by
    filter_upwards [Ici_mem_atTop (N + 1)] with n hn
    rw [Set.mem_Ici] at hn
    have hNn : N ≤ n := by omega
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_ge : S₀ + ((n - N : ℕ) : ℝ) * M ≤ ∑ i ∈ Finset.range n, a i := by
      rw [← Finset.sum_range_add_sum_Ico a hNn]
      have hIco : ((n - N : ℕ) : ℝ) * M ≤ ∑ i ∈ Finset.Ico N n, a i := by
        calc
          ((n - N : ℕ) : ℝ) * M = ∑ _i ∈ Finset.Ico N n, M := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.Ico N n, a i :=
            Finset.sum_le_sum fun i hi ↦ (hN i (Finset.mem_Ico.mp hi).1).le
      linarith
    have hcast_sub : ((n - N : ℕ) : ℝ) = (n : ℝ) - N := Nat.cast_sub hNn
    rw [hcast_sub] at hsum_ge
    calc
      (S₀ - (N : ℝ) * M) * (n : ℝ)⁻¹ + M
          = (1 / (n : ℝ)) * (S₀ + ((n : ℝ) - N) * M) := by
            field_simp
            ring
      _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hMH : M ≤ H := le_of_tendsto_of_tendsto hlow_lim hc hle
  linarith

/-- Stolz–Cesàro `liminf`/`limsup` sandwich in `EReal`: if the Cesàro averages
`(1 / n) * ∑ i ∈ Finset.range n, a i` converge to `H`, then `liminf a ≤ H ≤ limsup a` in `EReal`. -/
theorem ereal_liminf_le_and_le_limsup_of_tendsto_cesaro {a : ℕ → ℝ} {H : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) atTop (𝓝 H)) :
    Filter.liminf (fun n : ℕ ↦ (a n : EReal)) atTop ≤ (H : EReal) ∧
      (H : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (a n : EReal)) atTop := by
  refine ⟨ereal_liminf_le_of_tendsto_cesaro hc, ?_⟩
  have hc_neg : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, -a i)
      atTop (𝓝 (-H)) := by
    have hcongr : (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, -a i) =
        fun n : ℕ ↦ -((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) := by
      ext n
      rw [Finset.sum_neg_distrib, mul_neg]
    rw [hcongr]
    exact hc.neg
  have hneg := ereal_liminf_le_of_tendsto_cesaro hc_neg
  have hfun : (fun n : ℕ ↦ ((-a n : ℝ) : EReal)) = -(fun n : ℕ ↦ (a n : EReal)) := by
    ext n
    simp only [EReal.coe_neg, Pi.neg_apply]
  rw [hfun, EReal.liminf_neg, EReal.coe_neg, EReal.neg_le_neg_iff] at hneg
  exact hneg

/-- If `a : ℕ → ℝ` converges to `L` and its Cesàro averages converge to `H`, then `L = H`. -/
theorem eq_of_tendsto_and_tendsto_cesaro {a : ℕ → ℝ} {L H : ℝ}
    (ha : Tendsto a atTop (𝓝 L))
    (hc : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) atTop (𝓝 H)) :
    L = H :=
  tendsto_nhds_unique (tendsto_cesaro_of_tendsto ha) hc

/-- For any `f : ℝ≥0 → ℝ`, the `EReal` lower limit along `τ → ∞` is at most the `EReal` lower limit
along the dyadic subsequence `2 ^ n`. -/
theorem ereal_liminf_nnreal_le_dyadic (f : ℝ≥0 → ℝ) :
    Filter.liminf (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop ≤
      Filter.liminf (fun n : ℕ ↦ (f (2 ^ n) : EReal)) atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact hpow.liminf_le_liminf_comp (u := fun τ : ℝ≥0 ↦ (f τ : EReal))

/-- For any `f : ℝ≥0 → ℝ`, the `EReal` upper limit along the dyadic subsequence `2 ^ n` is at most
the `EReal` upper limit along `τ → ∞`. -/
theorem ereal_limsup_dyadic_le_nnreal (f : ℝ≥0 → ℝ) :
    Filter.limsup (fun n : ℕ ↦ (f (2 ^ n) : EReal)) atTop ≤
      Filter.limsup (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact hpow.limsup_comp_le_limsup (u := fun τ : ℝ≥0 ↦ (f τ : EReal))

/-- If `(H : EReal) ≤ limsup f` in `EReal` along `atTop` on `ℝ≥0` and `f` is eventually bounded
above by a real constant, then `H ≤ Filter.limsup f atTop` in `ℝ`. -/
theorem le_limsup_of_le_ereal_limsup {f : ℝ≥0 → ℝ} {H : ℝ}
    (h : (H : EReal) ≤ Filter.limsup (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop)
    (hM : ∃ M : ℝ, ∀ᶠ τ in atTop, f τ ≤ M) :
    H ≤ Filter.limsup f atTop := by
  refine Filter.le_limsup_of_le hM fun b hb ↦ ?_
  have hb_ereal : ∀ᶠ τ : ℝ≥0 in atTop, (f τ : EReal) ≤ (b : EReal) :=
    hb.mono fun τ hτ ↦ EReal.coe_le_coe_iff.mpr hτ
  exact EReal.coe_le_coe_iff.mp (h.trans (Filter.limsup_le_of_le (h := hb_ereal)))

/-- If `liminf f ≤ (H : EReal)` in `EReal` along `atTop` on `ℝ≥0` and `f` is eventually bounded
below by a real constant, then `Filter.liminf f atTop ≤ H` in `ℝ`. -/
theorem liminf_le_of_ereal_liminf_le {f : ℝ≥0 → ℝ} {H : ℝ}
    (h : Filter.liminf (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop ≤ (H : EReal))
    (hm : ∃ m : ℝ, ∀ᶠ τ in atTop, m ≤ f τ) :
    Filter.liminf f atTop ≤ H := by
  refine Filter.liminf_le_of_le hm fun b hb ↦ ?_
  have hb_ereal : ∀ᶠ τ : ℝ≥0 in atTop, (b : EReal) ≤ (f τ : EReal) :=
    hb.mono fun τ hτ ↦ EReal.coe_le_coe_iff.mpr hτ
  exact EReal.coe_le_coe_iff.mp ((Filter.le_liminf_of_le (h := hb_ereal)).trans h)

/-- Combined real-valued `liminf`/`limsup` sandwich transferred from `EReal` when `f : ℝ≥0 → ℝ` is
eventually bounded both below and above. -/
theorem liminf_le_and_le_limsup_of_ereal {f : ℝ≥0 → ℝ} {H : ℝ}
    (h₁ : Filter.liminf (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop ≤ (H : EReal))
    (h₂ : (H : EReal) ≤ Filter.limsup (fun τ : ℝ≥0 ↦ (f τ : EReal)) atTop)
    (hm : ∃ m : ℝ, ∀ᶠ τ in atTop, m ≤ f τ)
    (hM : ∃ M : ℝ, ∀ᶠ τ in atTop, f τ ≤ M) :
    Filter.liminf f atTop ≤ H ∧ H ≤ Filter.limsup f atTop :=
  ⟨liminf_le_of_ereal_liminf_le h₁ hm, le_limsup_of_le_ereal_limsup h₂ hM⟩

/-! ### Polynomial autocorrelation decay and square-summability -/

/-- Under asymptotic power-law scaling `c(τ) / τ ^ (2 * H - 2) → C` with `C ≠ 0`, there exists an
exponent `β > 1 / 2` such that `|c(τ)| * τ ^ β → 0` as `τ → ∞` if and only if `H < 3 / 4`. -/
theorem exists_gt_half_tendsto_abs_mul_rpow_zero_iff {c : ℝ≥0 → ℝ} {H C : ℝ} (hC : C ≠ 0)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ c τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    (∃ β > (1 / 2 : ℝ), Tendsto (fun τ : ℝ≥0 ↦ |c τ| * (τ : ℝ) ^ β) atTop (𝓝 0)) ↔ H < 3 / 4 := by
  have hc_abs : Tendsto (fun τ : ℝ≥0 ↦ |c τ| / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 |C|) := by
    refine hc.abs.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
    have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hτ)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]
  constructor
  · rintro ⟨β, hβ, hcβ⟩
    suffices hexp : 2 * H - 2 + β < 0 by linarith
    by_contra! hexp_nonneg
    have hle : ∀ᶠ τ : ℝ≥0 in atTop,
        |c τ| / (τ : ℝ) ^ (2 * H - 2) ≤ |c τ| * (τ : ℝ) ^ β := by
      filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
      have hτ_ge_one : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have hτ_pos : 0 < (τ : ℝ) := zero_lt_one.trans_le hτ_ge_one
      have hrpow_pos : 0 < (τ : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hτ_pos _
      have hone_le : 1 ≤ (τ : ℝ) ^ (2 * H - 2 + β) :=
        Real.one_le_rpow hτ_ge_one hexp_nonneg
      calc
        |c τ| / (τ : ℝ) ^ (2 * H - 2)
            = (|c τ| / (τ : ℝ) ^ (2 * H - 2)) * 1 := (mul_one _).symm
        _ ≤ (|c τ| / (τ : ℝ) ^ (2 * H - 2)) * (τ : ℝ) ^ (2 * H - 2 + β) :=
              mul_le_mul_of_nonneg_left hone_le (by positivity)
        _ = |c τ| * (τ : ℝ) ^ β := by
              rw [Real.rpow_add hτ_pos, div_mul_eq_mul_div, mul_left_comm,
                mul_div_cancel_left₀ _ hrpow_pos.ne']
    have hC_le : |C| ≤ 0 := le_of_tendsto_of_tendsto hc_abs hcβ hle
    exact absurd hC_le (not_le.mpr (abs_pos.mpr hC))
  · intro hH
    refine ⟨5 / 4 - H, by linarith, ?_⟩
    have hexp_pos : 0 < -(2 * H - 2 + (5 / 4 - H)) := by linarith
    have hrpow_zero :
        Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ (2 * H - 2 + (5 / 4 - H))) atTop (𝓝 0) := by
      have hcoe : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have hbase := (tendsto_rpow_neg_atTop hexp_pos).comp hcoe
      simpa only [Function.comp_def, neg_neg] using hbase
    have hprod : Tendsto
        (fun τ : ℝ≥0 ↦ (|c τ| / (τ : ℝ) ^ (2 * H - 2)) * (τ : ℝ) ^ (2 * H - 2 + (5 / 4 - H)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hc_abs.mul hrpow_zero
    refine hprod.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
    have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hτ)
    have hrpow_pos : 0 < (τ : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hτ_pos _
    rw [Real.rpow_add hτ_pos, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ hrpow_pos.ne']

/-- If `|c(τ)| * τ ^ β → 0` as `τ → ∞` for some `β > 1 / 2`, then the squared integer sequence
`fun k : ℕ ↦ (c k) ^ 2` is summable. -/
theorem summable_sq_natCast_of_exists_gt_half_tendsto_zero {c : ℝ≥0 → ℝ}
    (h : ∃ β > (1 / 2 : ℝ), Tendsto (fun τ : ℝ≥0 ↦ |c τ| * (τ : ℝ) ^ β) atTop (𝓝 0)) :
    Summable (fun k : ℕ ↦ (c (k : ℝ≥0)) ^ 2) := by
  obtain ⟨β, hβ, hcβ⟩ := h
  have hnat : Tendsto (fun k : ℕ ↦ |c (k : ℝ≥0)| * (k : ℝ) ^ β) atTop (𝓝 0) := by
    simpa only [Function.comp_def, NNReal.coe_natCast] using
      hcβ.comp tendsto_natCast_atTop_atTop
  have hdom : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * β)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [hnat.eventually (gt_mem_nhds zero_lt_one), Ici_mem_atTop 1] with k hk_lt hk1
  rw [Set.mem_Ici] at hk1
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hrpow_pos : 0 < (k : ℝ) ^ β := Real.rpow_pos_of_pos hk_pos β
  have habs_le : |c (k : ℝ≥0)| ≤ (k : ℝ) ^ (-β) := by
    rw [Real.rpow_neg hk_pos.le, ← one_div, le_div_iff₀ hrpow_pos]
    exact hk_lt.le
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc
    |c (k : ℝ≥0)| ^ 2 ≤ ((k : ℝ) ^ (-β)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = (k : ℝ) ^ (-2 * β) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-β)) 2, ← Real.rpow_mul hk_pos.le]
      ring_nf

/-- Every uniformly bounded function `c : ℝ≥0 → ℝ` satisfies `|c(τ)| * τ ^ β → 0` as `τ → ∞` for
some `β < 1 / 2` (witnessed by `β = -1`). -/
theorem exists_lt_half_tendsto_abs_mul_rpow_zero_of_bdd {c : ℝ≥0 → ℝ} {M : ℝ}
    (hM : ∀ τ : ℝ≥0, |c τ| ≤ M) :
    ∃ β < (1 / 2 : ℝ), Tendsto (fun τ : ℝ≥0 ↦ |c τ| * (τ : ℝ) ^ β) atTop (𝓝 0) := by
  refine ⟨-1, by norm_num, ?_⟩
  have hcoe : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hrpow_zero : Tendsto (fun τ : ℝ≥0 ↦ M * (τ : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop zero_lt_one).comp hcoe)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_zero (fun τ ↦ ?_)
    (fun τ ↦ ?_)
  · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg τ.coe_nonneg (-1))
  · exact mul_le_mul_of_nonneg_right (hM τ) (Real.rpow_nonneg τ.coe_nonneg (-1))

end Papers.arxiv_2111_08661
