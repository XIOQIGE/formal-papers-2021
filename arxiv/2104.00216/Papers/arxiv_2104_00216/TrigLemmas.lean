module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00216.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric, Polynomial Exponential Sum, and Principal Gauss Sum Lemmas

This module proves Lemmas 1–4 of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`)
together with the truncated polynomial exponential-sum estimates and Jordan-type trigonometric
lower bounds needed downstream.

## Main declarations

- `Papers.arxiv_2104_00216.norm_truncatedPowerExpSum_sub_div_le`,
  `Papers.arxiv_2104_00216.norm_powerExpSum_sub_div_le`,
  `Papers.arxiv_2104_00216.norm_truncatedPowerExpSum_floor_sub_div_le`,
  `Papers.arxiv_2104_00216.norm_truncatedPowerExpSum_le_of_not_dvd`,
  `Papers.arxiv_2104_00216.norm_powerExpSum_le_of_not_dvd`,
  `Papers.arxiv_2104_00216.norm_truncatedAltPowerExpSum_le`,
  `Papers.arxiv_2104_00216.norm_altPowerExpSum_le`: Lemma 1 bounds for `K(n, r)`, `H(n, r)`, and
  their truncated variants.
- `Papers.arxiv_2104_00216.two_mul_min_div_le_abs_sin`,
  `Papers.arxiv_2104_00216.abs_sub_two_mul_div_le_abs_cos`: Jordan-type sine and cosine reciprocal
  lower bounds on `{1, ..., q - 1}` and `{1, ..., q}` (for odd `q`).
- `Papers.arxiv_2104_00216.norm_sum_Icc_stdExp_le`,
  `Papers.arxiv_2104_00216.sum_Icc_one_div_two_min_le`: Lemma 2 sharp linear exponential-sum
  bound and reciprocal `min` sum bound.
- `Papers.arxiv_2104_00216.sum_Icc_norm_coprimeIntervalExpSum_le`,
  `Papers.arxiv_2104_00216.exists_sum_Icc_norm_coprimeIntervalExpSum_le`: Lemma 3
  divisor-harmonic and `O_{x,ε}(q^{1+ε})` estimates on coprime short-interval exponential sums.
- `Papers.arxiv_2104_00216.gaussSum_one_mulShift_eq_ramanujanSum`,
  `Papers.arxiv_2104_00216.gaussSum_one_mulShift_eq_holder`,
  `Papers.arxiv_2104_00216.gaussSum_principal_mulShift_eq_holder`: Lemma 4 evaluation of the
  principal Gauss sum `G(n, χ₀)` via Hölder's formula.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 2 Lemma 1 (lines 95–112): `norm_powerExpSum_sub_div_le`,
  `norm_powerExpSum_le_of_not_dvd`, `norm_altPowerExpSum_le`, and truncated analogues.
- Section 2 Lemma 2 (lines 114–120): `norm_sum_Icc_stdExp_le`,
  `norm_sum_Icc_stdExp_le_Ioo`.
- Section 2 Lemma 3 (lines 122–166): `sum_Icc_norm_coprimeIntervalExpSum_le`,
  `exists_sum_Icc_norm_coprimeIntervalExpSum_le`.
- Section 2 Lemma 4 (lines 168–176): `gaussSum_one_mulShift_eq_holder`,
  `Papers.arxiv_2104_00216.gaussSum_principal_mulShift_eq_holder`.

## Formalization notes

The statement of Lemma 3 is proved faithfully (`exists_sum_Icc_norm_coprimeIntervalExpSum_le`);
the discrepancy in lines 133 and 153 of `main.tex` (where the divisor factor `d` was omitted inside
the exponential argument) is corrected via `coprimeIntervalExpSum_eq_sum_divisors` and witnessed
in `Papers/arxiv_2104_00216/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2104_00216

open Finset ArithmeticFunction
open scoped Moebius

/-! ### Elementary power-sum and Abel partial-summation estimates (Lemma 1) -/

private lemma abel_sum_Icc_natCast_pow_mul_diff {M : ℕ} (hM : 1 ≤ M) (r : ℕ) (U : ℕ → ℂ) :
    ∑ k ∈ Finset.range M, ((k + 1 : ℂ)) ^ r * (U (k + 1) - U k) =
      (M : ℂ) ^ r * U M - U 0 -
        ∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hk]
    push_cast
    ring

private lemma sum_Ico_one_natCast_pow_diff {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    ∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r) = (M : ℝ) ^ r - 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private lemma norm_sum_Icc_natCast_pow_mul_pow_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (M r : ℕ) :
    ‖∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * z ^ a‖ ≤ 2 * (M : ℝ) ^ r / ‖z - 1‖ := by
  rcases eq_or_ne M 0 with rfl | hM0
  · suffices (0 : ℝ) ≤ 2 * ((0 : ℕ) : ℝ) ^ r / ‖z - 1‖ by simpa
    positivity
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hz_norm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1'
  let U : ℕ → ℂ := fun k ↦ z ^ (k + 1) / (z - 1)
  have hreidx : ∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * z ^ a =
      ∑ k ∈ Finset.range M, ((k + 1 : ℂ)) ^ r * (U (k + 1) - U k) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h
      omega
    · intro a ha
      rw [Finset.mem_Icc] at ha
      exact ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have hU : U (k + 1) - U k = z ^ (k + 1) := by
        dsimp [U]
        field_simp [hz1']
        ring
      rw [hU]
      push_cast
      ring
  rw [hreidx, abel_sum_Icc_natCast_pow_mul_diff hM r U]
  have hUnorm : ∀ k : ℕ, ‖U k‖ = 1 / ‖z - 1‖ := fun k ↦ by
    dsimp [U]
    rw [norm_div, norm_pow, hz, one_pow]
  have htail : ‖∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k‖ ≤
      ((M : ℝ) ^ r - 1) / ‖z - 1‖ := by
    calc ‖∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k‖
        ≤ ∑ k ∈ Finset.Ico 1 M, ‖(((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Ico 1 M, ((((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r) / ‖z - 1‖) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcast : (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) =
              (((((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r : ℝ)) : ℂ) := by
            push_cast
            rfl
          have hnonneg : 0 ≤ (((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r) :=
            sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k)
              (by exact_mod_cast Nat.le_succ k) r)
          rw [norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
            hUnorm, mul_one_div]
      _ = ((M : ℝ) ^ r - 1) / ‖z - 1‖ := by
          rw [← Finset.sum_div, sum_Ico_one_natCast_pow_diff hM r]
  calc ‖(M : ℂ) ^ r * U M - U 0 -
          ∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k‖
      ≤ ‖(M : ℂ) ^ r * U M - U 0‖ +
          ‖∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℂ)) ^ r - (k : ℂ) ^ r) * U k‖ := norm_sub_le _ _
    _ ≤ (‖(M : ℂ) ^ r * U M‖ + ‖U 0‖) + ((M : ℝ) ^ r - 1) / ‖z - 1‖ :=
        add_le_add (norm_sub_le _ _) htail
    _ = (M : ℝ) ^ r / ‖z - 1‖ + 1 / ‖z - 1‖ + ((M : ℝ) ^ r - 1) / ‖z - 1‖ := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, hUnorm, hUnorm, mul_one_div]
    _ = 2 * (M : ℝ) ^ r / ‖z - 1‖ := by ring

private lemma norm_stdExp_sub_one (θ : ℝ) :
    ‖CircleMethod.stdExp θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  rw [CircleMethod.stdExp_def,
    show (2 * Real.pi * Complex.I * θ : ℂ) = Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]

private lemma norm_neg_stdExp_sub_one (θ : ℝ) :
    ‖-CircleMethod.stdExp θ - 1‖ = 2 * |Real.cos (Real.pi * θ)| := by
  have hhalf : CircleMethod.stdExp (1 / 2) = -1 := by
    rw [CircleMethod.stdExp_def,
      show (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_pi_mul_I]
  have hneg : -CircleMethod.stdExp θ = CircleMethod.stdExp (θ + 1 / 2) := by
    rw [CircleMethod.stdExp_add, hhalf, mul_neg_one]
  rw [hneg, norm_stdExp_sub_one, mul_add, mul_one_div, Real.sin_add_pi_div_two]

private lemma sin_pi_int_div_ne_zero {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    Real.sin (Real.pi * (n : ℝ) / q) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heqR : (n : ℝ) = ((k * q : ℤ) : ℝ) := by
    push_cast
    have hmul : (k : ℝ) * Real.pi * q = Real.pi * n := by
      calc (k : ℝ) * Real.pi * q = (Real.pi * n / q) * q := by rw [hk]
        _ = Real.pi * n := div_mul_cancel₀ _ hqR
    exact mul_left_cancel₀ hpi (by linarith)
  exact hn ⟨k, mul_comm k q ▸ Int.cast_injective heqR⟩

private lemma cos_pi_int_div_ne_zero_of_odd {q : ℕ} (hodd : Odd q) (n : ℤ) :
    Real.cos (Real.pi * (n : ℝ) / q) ≠ 0 := by
  intro h0
  rw [Real.cos_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hq : 1 ≤ q := hodd.pos
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heqR : ((2 * n : ℤ) : ℝ) = (((2 * k + 1) * q : ℤ) : ℝ) := by
    push_cast
    have hmul : ((2 * (k : ℝ) + 1) * Real.pi / 2) * q = Real.pi * n := by
      calc ((2 * (k : ℝ) + 1) * Real.pi / 2) * q = (Real.pi * n / q) * q := by rw [hk]
        _ = Real.pi * n := div_mul_cancel₀ _ hqR
    exact mul_left_cancel₀ hpi (by linarith)
  have heqZ : 2 * n = (2 * k + 1) * (q : ℤ) := Int.cast_injective heqR
  rcases hodd with ⟨m, rfl⟩
  have hlin : 2 * n = 2 * (2 * k * m + k + m) + 1 := by push_cast at heqZ ⊢; linarith
  omega

/-- Mean-value upper bound `b^{r+1} - a^{r+1} ≤ (r + 1)(b - a) b^r` for `0 ≤ a ≤ b`. -/
theorem pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (r : ℕ) :
    b ^ (r + 1) - a ^ (r + 1) ≤ (r + 1 : ℝ) * (b - a) * b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb : 0 ≤ b := ha.trans hab
    have hpow_le : a ^ (r + 1) ≤ b ^ (r + 1) := pow_le_pow_left₀ ha hab (r + 1)
    have hstep : b ^ (r + 2) - a ^ (r + 2) =
        (b - a) * b ^ (r + 1) + a * (b ^ (r + 1) - a ^ (r + 1)) := by ring
    rw [hstep]
    have h1 : a * (b ^ (r + 1) - a ^ (r + 1)) ≤ b * ((r + 1 : ℝ) * (b - a) * b ^ r) :=
      mul_le_mul hab ih (sub_nonneg.mpr hpow_le) hb
    have h2 : (b - a) * b ^ (r + 1) + b * ((r + 1 : ℝ) * (b - a) * b ^ r) =
        ((r + 1 : ℕ) + 1 : ℝ) * (b - a) * b ^ (r + 1) := by
      push_cast
      ring
    linarith

private lemma mul_pow_le_pow_sub_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (r : ℕ) :
    (r + 1 : ℝ) * (b - a) * a ^ r ≤ b ^ (r + 1) - a ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow_nn : 0 ≤ b ^ (r + 1) - a ^ (r + 1) := sub_nonneg.mpr (pow_le_pow_left₀ ha hab (r + 1))
    have hstep : b ^ (r + 2) - a ^ (r + 2) =
        (b - a) * a ^ (r + 1) + b * (b ^ (r + 1) - a ^ (r + 1)) := by ring
    rw [hstep]
    have h1 : a * ((r + 1 : ℝ) * (b - a) * a ^ r) ≤ b * (b ^ (r + 1) - a ^ (r + 1)) :=
      mul_le_mul hab ih (by positivity) (ha.trans hab)
    have h2 : (b - a) * a ^ (r + 1) + a * ((r + 1 : ℝ) * (b - a) * a ^ r) =
        ((r + 1 : ℕ) + 1 : ℝ) * (b - a) * a ^ (r + 1) := by
      push_cast
      ring
    linarith

/-- Integral-comparison bounds on the discrete power sum `∑_{a=1}^M a^r`:
`M^{r+1} / (r + 1) ≤ ∑_{a=1}^M a^r ≤ M^{r+1} / (r + 1) + M^r`. -/
theorem sum_Icc_natCast_pow_bounds (M r : ℕ) :
    (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) ≤ ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r ∧
      ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r ≤ (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) + (M : ℝ) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hboth : (M : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r ∧
      ((r : ℝ) + 1) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r ≤
        (M : ℝ) ^ (r + 1) + ((r : ℝ) + 1) * (M : ℝ) ^ r := by
    induction M with
    | zero =>
      simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, Finset.Icc_eq_empty_of_lt, zero_lt_one, Finset.sum_empty,
        mul_zero, le_refl, true_and]
      positivity
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), mul_add]
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
      have hlo := pow_sub_pow_le (Nat.cast_nonneg k) hk_le r
      have hhi := mul_pow_le_pow_sub_pow (Nat.cast_nonneg k) hk_le r
      have hdiff1 : ((k + 1 : ℕ) : ℝ) - k = 1 := by push_cast; ring
      rw [hdiff1, mul_one] at hlo hhi
      constructor
      · linarith [ih.1]
      · have hpow_le : (k : ℝ) ^ r ≤ ((k + 1 : ℕ) : ℝ) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le r
        linarith [ih.2, mul_le_mul_of_nonneg_left hpow_le hr_pos.le]
  refine ⟨(div_le_iff₀ hr_pos).mpr (by linarith [hboth.1]), ?_⟩
  calc ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r
      = (((r : ℝ) + 1) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r) / ((r : ℝ) + 1) := by
          field_simp [hr_pos.ne']
    _ ≤ ((M : ℝ) ^ (r + 1) + ((r : ℝ) + 1) * (M : ℝ) ^ r) / ((r : ℝ) + 1) :=
          div_le_div_of_nonneg_right hboth.2 hr_pos.le
    _ = (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) + (M : ℝ) ^ r := by field_simp [hr_pos.ne']

/-- Lemma 1 (divisible truncated case): when `q ≥ 1` and `(q : ℤ) ∣ n`,
`‖K_M(n, r) - M^{r+1} / (r + 1)‖ ≤ M^r`. -/
theorem norm_truncatedPowerExpSum_sub_div_le (M : ℕ) {q : ℕ} (hq : 1 ≤ q) {n : ℤ}
    (hn : (q : ℤ) ∣ n) (r : ℕ) :
    ‖truncatedPowerExpSum M q n r - (M : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ ≤ (M : ℝ) ^ r := by
  have hexp : ∀ a : ℕ, CircleMethod.stdExp ((a : ℝ) * n / q) = 1 := by
    intro a
    rcases hn with ⟨k, rfl⟩
    have hqR : (q : ℝ) ≠ 0 := by positivity
    rw [show (a : ℝ) * ((q * k : ℤ) : ℝ) / q = ((a : ℤ) * k : ℤ) by push_cast; field_simp]
    exact CircleMethod.stdExp_intCast _
  have hsum : truncatedPowerExpSum M q n r = ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r : ℝ) : ℂ) := by
    rw [truncatedPowerExpSum_def]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hexp a, mul_one]
  rw [hsum]
  have hcast : ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r : ℝ) : ℂ) - (M : ℂ) ^ (r + 1) / ((r : ℂ) + 1) =
      ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r - (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hb := sum_Icc_natCast_pow_bounds M r
  have hnn : (0 : ℝ) ≤ (M : ℝ) ^ r := by positivity
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Lemma 1 (divisible full case): when `q ≥ 1` and `(q : ℤ) ∣ n`,
`‖K(n, r) - q^{r+1} / (r + 1)‖ ≤ q^r`. -/
theorem norm_powerExpSum_sub_div_le {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : (q : ℤ) ∣ n) (r : ℕ) :
    ‖powerExpSum q n r - (q : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ ≤ (q : ℝ) ^ r :=
  norm_truncatedPowerExpSum_sub_div_le q hq hn r

/-- Lemma 1 (divisible short-interval floor truncation): for `0 ≤ x ≤ 1`, `q ≥ 1`, and
`(q : ℤ) ∣ n`, `‖K_{⌊xq⌋₊}(n, r) - (x q)^{r+1} / (r + 1)‖ ≤ q^r`. -/
theorem norm_truncatedPowerExpSum_floor_sub_div_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : (q : ℤ) ∣ n) (r : ℕ) :
    ‖truncatedPowerExpSum ⌊x * q⌋₊ q n r -
        ((x * (q : ℝ) : ℝ) : ℂ) ^ (r + 1) / ((r : ℂ) + 1)‖ ≤ (q : ℝ) ^ r := by
  set M := ⌊x * q⌋₊
  have hMq : M ≤ q := Nat.floor_le_of_le (by nlinarith)
  have hMqR : (M : ℝ) ≤ q := by exact_mod_cast hMq
  have hMxq : (M : ℝ) ≤ x * q := Nat.floor_le (by positivity)
  have hxM : x * q - (M : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (x * q)]
  have hexp : ∀ a : ℕ, CircleMethod.stdExp ((a : ℝ) * n / q) = 1 := by
    intro a
    rcases hn with ⟨k, rfl⟩
    have hqR : (q : ℝ) ≠ 0 := by positivity
    rw [show (a : ℝ) * ((q * k : ℤ) : ℝ) / q = ((a : ℤ) * k : ℤ) by push_cast; field_simp]
    exact CircleMethod.stdExp_intCast _
  have hsum : truncatedPowerExpSum M q n r = ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r : ℝ) : ℂ) := by
    rw [truncatedPowerExpSum_def]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hexp a, mul_one]
  rw [hsum]
  have hcast : ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r : ℝ) : ℂ) -
      ((x * (q : ℝ) : ℝ) : ℂ) ^ (r + 1) / ((r : ℂ) + 1) =
      ((∑ a ∈ Finset.Icc 1 M, (a : ℝ) ^ r -
        (x * q) ^ (r + 1) / ((r : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hb := sum_Icc_natCast_pow_bounds M r
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hdiff_pow : (x * q) ^ (r + 1) - (M : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * (q : ℝ) ^ r := by
    have h1 := pow_sub_pow_le (Nat.cast_nonneg M) hMxq r
    have hxq_le_q : x * q ≤ q := by nlinarith
    have h2 : (r + 1 : ℝ) * (x * q - M) * (x * q) ^ r ≤ (r + 1 : ℝ) * 1 * (q : ℝ) ^ r := by
      gcongr
    linarith
  have hdiff_div : (x * q) ^ (r + 1) / ((r : ℝ) + 1) - (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) ≤
      (q : ℝ) ^ r := by
    rw [← sub_div, div_le_iff₀ hr_pos]
    linarith
  have hM_le_xq : (M : ℝ) ^ (r + 1) / ((r : ℝ) + 1) ≤ (x * q) ^ (r + 1) / ((r : ℝ) + 1) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hMxq _) hr_pos.le
  have hMr_le : (M : ℝ) ^ r ≤ (q : ℝ) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg M) hMqR r
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Lemma 1 (non-divisible truncated case): for any `M : ℕ`, `q ≥ 1`, and `¬ (q : ℤ) ∣ n`,
`‖K_M(n, r)‖ ≤ M^r / |sin(π n / q)|`. -/
theorem norm_truncatedPowerExpSum_le_of_not_dvd (M : ℕ) {q : ℕ} (hq : 1 ≤ q) {n : ℤ}
    (hn : ¬ (q : ℤ) ∣ n) (r : ℕ) :
    ‖truncatedPowerExpSum M q n r‖ ≤ (M : ℝ) ^ r / |Real.sin (Real.pi * (n : ℝ) / q)| := by
  let z := CircleMethod.stdExp ((n : ℝ) / q)
  have hrewrite : truncatedPowerExpSum M q n r = ∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * z ^ a := by
    rw [truncatedPowerExpSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    ring
  have hsin_ne : Real.sin (Real.pi * (n : ℝ) / q) ≠ 0 := sin_pi_int_div_ne_zero hq hn
  have hz_norm_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * (n : ℝ) / q)| := by
    dsimp [z]
    rw [norm_stdExp_sub_one, mul_div_assoc]
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz_norm_sub
    have h0 : |Real.sin (Real.pi * (n : ℝ) / q)| = 0 := by linarith
    exact hsin_ne (abs_eq_zero.mp h0)
  rw [hrewrite]
  refine (norm_sum_Icc_natCast_pow_mul_pow_le (CircleMethod.norm_stdExp _) hz1 M r).trans_eq ?_
  rw [hz_norm_sub]
  field_simp [abs_ne_zero.mpr hsin_ne]

/-- Lemma 1 (non-divisible full case): for `q ≥ 1` and `¬ (q : ℤ) ∣ n`,
`‖K(n, r)‖ ≤ q^r / |sin(π n / q)|`. -/
theorem norm_powerExpSum_le_of_not_dvd {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n)
    (r : ℕ) :
    ‖powerExpSum q n r‖ ≤ (q : ℝ) ^ r / |Real.sin (Real.pi * (n : ℝ) / q)| :=
  norm_truncatedPowerExpSum_le_of_not_dvd q hq hn r

/-- Lemma 1 (alternating truncated case): for `Odd q` and any `M : ℕ`, `n : ℤ`, `r : ℕ`,
`‖H_M(n, r)‖ ≤ M^r / |cos(π n / q)|`. -/
theorem norm_truncatedAltPowerExpSum_le (M : ℕ) {q : ℕ} (hodd : Odd q) (n : ℤ) (r : ℕ) :
    ‖truncatedAltPowerExpSum M q n r‖ ≤ (M : ℝ) ^ r / |Real.cos (Real.pi * (n : ℝ) / q)| := by
  let w := -CircleMethod.stdExp ((n : ℝ) / q)
  have hrewrite : truncatedAltPowerExpSum M q n r =
      ∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * w ^ a := by
    rw [truncatedAltPowerExpSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpow : w ^ a = (-1 : ℂ) ^ a * CircleMethod.stdExp ((a : ℝ) * n / q) := by
      dsimp [w]
      rw [neg_eq_neg_one_mul, mul_pow, ← CircleMethod.stdExp_nat_mul]
      congr 2
      ring
    rw [hpow]
    ring
  have hcos_ne : Real.cos (Real.pi * (n : ℝ) / q) ≠ 0 := cos_pi_int_div_ne_zero_of_odd hodd n
  have hw_norm_sub : ‖w - 1‖ = 2 * |Real.cos (Real.pi * (n : ℝ) / q)| := by
    dsimp [w]
    rw [norm_neg_stdExp_sub_one, mul_div_assoc]
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hw_norm_sub
    have h0 : |Real.cos (Real.pi * (n : ℝ) / q)| = 0 := by linarith
    exact hcos_ne (abs_eq_zero.mp h0)
  have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [norm_neg, CircleMethod.norm_stdExp]
  rw [hrewrite]
  refine (norm_sum_Icc_natCast_pow_mul_pow_le hw_norm hw1 M r).trans_eq ?_
  rw [hw_norm_sub]
  field_simp [abs_ne_zero.mpr hcos_ne]

/-- Lemma 1 (alternating full case): for `Odd q`,
`‖H(n, r)‖ ≤ q^r / |cos(π n / q)|`. -/
theorem norm_altPowerExpSum_le {q : ℕ} (hodd : Odd q) (n : ℤ) (r : ℕ) :
    ‖altPowerExpSum q n r‖ ≤ (q : ℝ) ^ r / |Real.cos (Real.pi * (n : ℝ) / q)| :=
  norm_truncatedAltPowerExpSum_le q hodd n r

/-! ### Jordan-type sine and cosine lower bounds -/

/-- Jordan lower bound on `|sin(π m / q)|` for `1 ≤ m < q`:
`2 * min m (q - m) / q ≤ |sin(π m / q)|`. -/
theorem two_mul_min_div_le_abs_sin {q m : ℕ} (hm1 : 1 ≤ m) (hmq : m < q) :
    2 * ((min m (q - m) : ℕ) : ℝ) / q ≤ |Real.sin (Real.pi * (m : ℝ) / q)| := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  by_cases hhalf : 2 * m ≤ q
  · have hmin : min m (q - m) = m := min_eq_left (by omega)
    have hbd : |Real.pi * (m : ℝ) / q| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hq_pos two_pos]
      have hm_le : 2 * (m : ℝ) ≤ q := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hbd
    rw [abs_of_nonneg (by positivity)] at hj
    rw [hmin]
    refine le_trans (le_of_eq ?_) hj
    field_simp [Real.pi_ne_zero]
  · have hmin : min m (q - m) = q - m := min_eq_right (by omega)
    have hsub : Real.pi * (m : ℝ) / q = Real.pi - Real.pi * ((q - m : ℕ) : ℝ) / q := by
      rw [Nat.cast_sub hmq.le]
      field_simp [hq_pos.ne']
      ring
    have hsin : Real.sin (Real.pi * (m : ℝ) / q) =
        Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / q) := by
      rw [hsub, Real.sin_pi_sub]
    have hbd : |Real.pi * ((q - m : ℕ) : ℝ) / q| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hq_pos two_pos]
      have hqm_le : 2 * ((q - m : ℕ) : ℝ) ≤ q := by
        exact_mod_cast (by omega : 2 * (q - m) ≤ q)
      nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hbd
    rw [abs_of_nonneg (by positivity)] at hj
    rw [hmin, hsin]
    refine le_trans (le_of_eq ?_) hj
    field_simp [Real.pi_ne_zero]

/-- Positivity of `|sin(π m / q)|` for `1 ≤ m < q`. -/
theorem abs_sin_pos_of_mem_Ico {q m : ℕ} (hm1 : 1 ≤ m) (hmq : m < q) :
    0 < |Real.sin (Real.pi * (m : ℝ) / q)| := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmin_pos : 0 < min m (q - m) := lt_min hm1 (Nat.sub_pos_of_lt hmq)
  have hpos : (0 : ℝ) < 2 * ((min m (q - m) : ℕ) : ℝ) / q := by positivity
  exact hpos.trans_le (two_mul_min_div_le_abs_sin hm1 hmq)

/-- Jordan lower bound on `|cos(π m / q)|` for `Odd q` and `1 ≤ m ≤ q`:
`|q - 2m| / q ≤ |cos(π m / q)|`. -/
theorem abs_sub_two_mul_div_le_abs_cos {q : ℕ} (hodd : Odd q) {m : ℕ} (hm1 : 1 ≤ m)
    (hmq : m ≤ q) :
    |(q : ℝ) - 2 * m| / q ≤ |Real.cos (Real.pi * (m : ℝ) / q)| := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hodd.pos
  have hcos : Real.cos (Real.pi * (m : ℝ) / q) =
      Real.sin (Real.pi * ((q : ℝ) - 2 * m) / (2 * q)) := by
    rw [← Real.sin_pi_div_two_sub]
    congr 1
    field_simp [hq_pos.ne']
  have harg : |Real.pi * ((q : ℝ) - 2 * m) / (2 * q)| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * q),
      div_le_div_iff₀ (by positivity) two_pos]
    have habs_le : |(q : ℝ) - 2 * m| ≤ q := by
      rw [abs_le]
      have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hmqR : (m : ℝ) ≤ q := by exact_mod_cast hmq
      constructor <;> linarith
    nlinarith [Real.pi_pos]
  have hj := Real.mul_abs_le_abs_sin harg
  rw [hcos]
  refine le_trans (le_of_eq ?_) hj
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * q)]
  field_simp [Real.pi_ne_zero]

/-- Positivity of `|(q : ℝ) - 2 * m|` for `Odd q`. -/
theorem abs_sub_two_mul_pos_of_odd {q : ℕ} (hodd : Odd q) (m : ℕ) :
    0 < |(q : ℝ) - 2 * m| := by
  rw [abs_pos]
  intro h0
  have heq : (q : ℤ) = 2 * (m : ℤ) := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  rcases hodd with ⟨k, rfl⟩
  omega

/-- Positivity of `|cos(π m / q)|` for `Odd q` and `1 ≤ m ≤ q`. -/
theorem abs_cos_pos_of_odd {q : ℕ} (hodd : Odd q) {m : ℕ} (hm1 : 1 ≤ m) (hmq : m ≤ q) :
    0 < |Real.cos (Real.pi * (m : ℝ) / q)| := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hodd.pos
  have hpos : 0 < |(q : ℝ) - 2 * m| / q := div_pos (abs_sub_two_mul_pos_of_odd hodd m) hq_pos
  exact hpos.trans_le (abs_sub_two_mul_div_le_abs_cos hodd hm1 hmq)

/-! ### Lemma 2: Sharp linear exponential-sum bound and reciprocal `min` sum -/

/-- For `0 < α < 1`, `Real.distInt α = min α (1 - α)`. -/
theorem distInt_eq_min_of_mem_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.distInt α = min α (1 - α) := by
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · have hr : round α = 0 := round_eq_zero_iff.mpr ⟨by linarith, hlt⟩
    rw [Real.distInt_def, hr, Int.cast_zero, sub_zero, abs_of_pos h0,
      min_eq_left (by linarith)]
  · norm_num [Real.distInt_def]
  · have hsub_le : -(1 / 2 : ℝ) ≤ α - 1 := by linarith
    have hsub_hi : α - 1 < 1 / 2 := by linarith
    have hr : round (α - 1) = 0 := round_eq_zero_iff.mpr ⟨hsub_le, hsub_hi⟩
    have hr1 : round α = 1 := by
      have h := round_add_intCast α (-1)
      rw [show α + ((-1 : ℤ) : ℝ) = α - 1 by push_cast; ring, hr] at h
      omega
    rw [Real.distInt_def, hr1, Int.cast_one, abs_sub_comm, abs_of_pos (by linarith),
      min_eq_right (by linarith)]

/-- Lemma 2: For any `K : ℕ` and any non-integer `α : ℝ` (`Real.distInt α ≠ 0`),
`‖∑ n ∈ Finset.Icc 1 K, e(α n)‖ ≤ min K (1 / (2 * Real.distInt α))`. -/
theorem norm_sum_Icc_stdExp_le (K : ℕ) {α : ℝ} (hα : Real.distInt α ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n)‖ ≤
      min (K : ℝ) (1 / (2 * Real.distInt α)) := by
  have htriv : ‖∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n)‖ ≤ K := by
    calc ‖∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n)‖
        ≤ ∑ _n ∈ Finset.Icc 1 K, ‖CircleMethod.stdExp (α * _n)‖ := norm_sum_le _ _
      _ = (K : ℝ) := by simp
  have hdist_pos : 0 < Real.distInt α := lt_of_le_of_ne (Real.distInt_nonneg α) (Ne.symm hα)
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one α
  have hne1 : CircleMethod.stdExp α ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h4
    linarith
  have hreidx : ∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n) =
      CircleMethod.stdExp α * ∑ j ∈ Finset.range K, CircleMethod.stdExp α ^ j := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
  have hgeom : ‖∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n)‖ ≤
      1 / (2 * Real.distInt α) := by
    rw [hreidx, geom_sum_eq hne1, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_div]
    have hnum : ‖CircleMethod.stdExp α ^ K - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    calc ‖CircleMethod.stdExp α ^ K - 1‖ / ‖CircleMethod.stdExp α - 1‖
        ≤ 2 / (4 * Real.distInt α) := div_le_div₀ zero_le_two hnum (by positivity) h4
      _ = 1 / (2 * Real.distInt α) := by ring
  exact le_min htriv hgeom

/-- Lemma 2 (exact `main.tex` signature): for `1 ≤ K` and `0 < α < 1`,
`‖∑ n ∈ Finset.Icc 1 K, e(α n)‖ ≤ min K (1 / (2 * min α (1 - α)))`. -/
theorem norm_sum_Icc_stdExp_le_Ioo {K : ℕ} (_hK : 1 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ‖∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp (α * n)‖ ≤
      min (K : ℝ) (1 / (2 * min α (1 - α))) := by
  have hdist : Real.distInt α = min α (1 - α) := distInt_eq_min_of_mem_Ioo h0 h1
  have hne : Real.distInt α ≠ 0 := by
    rw [hdist]
    exact ne_of_gt (lt_min h0 (sub_pos.mpr h1))
  simpa only [hdist] using norm_sum_Icc_stdExp_le K hne

/-- Harmonic upper bound on `∑_{r=1}^{q-1} 1 / (2 * min r (q - r))` for `q ≥ 1`. -/
theorem sum_Icc_one_div_two_min_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min r (q - r) : ℕ) : ℝ)) ≤
      Real.log q + 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  have hsplit : Finset.Icc 1 (q - 1) =
      Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) (q - 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q / 2)) (Finset.Icc (q / 2 + 1) (q - 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Icc] at hr1 hr2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ r ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * ((min r (q - r) : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * (r : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [min_eq_left (by omega)]
  have hright : ∑ r ∈ Finset.Icc (q / 2 + 1) (q - 1),
      (1 : ℝ) / (2 * ((min r (q - r) : ℕ) : ℝ)) ≤
      ∑ u ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * (u : ℝ)) := by
    have hinj : ∑ r ∈ Finset.Icc (q / 2 + 1) (q - 1),
        (1 : ℝ) / (2 * ((min r (q - r) : ℕ) : ℝ)) =
        ∑ u ∈ Finset.Icc 1 (q - (q / 2 + 1)), (1 : ℝ) / (2 * (u : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ q - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_Icc] at hr₁ hr₂
        omega
      · intro u hu
        rw [Finset.mem_Icc] at hu
        exact ⟨q - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [min_eq_right (by omega)]
    rw [hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ by positivity
  have htwo : ∑ r ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * (r : ℝ)) +
      ∑ u ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * (u : ℝ)) =
      ∑ r ∈ Finset.Icc 1 (q / 2), (r : ℝ)⁻¹ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hq2_pos : 1 ≤ q / 2 := by omega
  have hlog_le : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self q 2)
  linarith [add_le_add_left hright (∑ r ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (2 * (r : ℝ))),
    Nat.sum_Icc_inv_le_log_add_one hq2_pos]

/-! ### Lemma 3: Coprime short-interval exponential sum estimate -/

private lemma norm_moebius_le_one (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, norm_zero]
    norm_num

private lemma distInt_natCast_div_eq {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) :
    Real.distInt ((r : ℝ) / q) = ((min r (q - r) : ℕ) : ℝ) / q := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h0 : 0 < (r : ℝ) / q := by positivity
  have h1 : (r : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hrq)
  rw [distInt_eq_min_of_mem_Ioo h0 h1]
  have hsub : 1 - (r : ℝ) / q = ((q - r : ℕ) : ℝ) / q := by
    rw [Nat.cast_sub hrq.le]
    field_simp [hq_pos.ne']
  rw [hsub]
  by_cases hle : r ≤ q - r
  · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hq_pos.le)]
  · have hgt : q - r ≤ r := by omega
    rw [min_eq_right hgt,
      min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hq_pos.le)]

private lemma sum_Icc_mul_mod_eq {d q' : ℕ} (hq' : 1 ≤ q') (n : ℤ) (g : ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 (d * q'), g ((n - (l : ℤ)).natMod q') =
      d * ∑ r ∈ Finset.range q', g r := by
  have hq'Z : (q' : ℤ) ≠ 0 := by positivity
  have hstep : ∑ l ∈ Finset.Icc 1 (d * q'), g ((n - (l : ℤ)).natMod q') =
      ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range q', g ((n - ((b + 1 : ℕ) : ℤ)).natMod q') := by
    have hbij : ∑ l ∈ Finset.Icc 1 (d * q'), g ((n - (l : ℤ)).natMod q') =
        ∑ p ∈ Finset.range d ×ˢ Finset.range q',
          g ((n - ((p.1 * q' + p.2 + 1 : ℕ) : ℤ)).natMod q') := by
      symm
      refine Finset.sum_bij (fun p _ ↦ p.1 * q' + p.2 + 1) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_Icc]
        have hlt : a * q' + b < d * q' := by
          calc a * q' + b < a * q' + q' := by omega
            _ = (a + 1) * q' := by ring
            _ ≤ d * q' := Nat.mul_le_mul_right q' hp.1
        dsimp only
        omega
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at h
        have heq : a₁ * q' + b₁ = a₂ * q' + b₂ := by omega
        have hdiv : a₁ = a₂ := by
          have := congrArg (· / q') heq
          rwa [mul_comm a₁ q', Nat.mul_add_div hq' _, Nat.div_eq_of_lt hp₁.2, add_zero,
            mul_comm a₂ q', Nat.mul_add_div hq' _, Nat.div_eq_of_lt hp₂.2, add_zero] at this
        subst hdiv
        ext <;> omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        refine ⟨((l - 1) / q', (l - 1) % q'), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hq']
          omega
        · rw [Finset.mem_range]
          exact Nat.mod_lt _ hq'
        · have hdm := Nat.div_add_mod (l - 1) q'
          dsimp only
          rw [mul_comm ((l - 1) / q') q']
          omega
      · intro p _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hmod : (n - ((a * q' + b + 1 : ℕ) : ℤ)).natMod q' =
        (n - ((b + 1 : ℕ) : ℤ)).natMod q' := by
      have heq : n - ((a * q' + b + 1 : ℕ) : ℤ) =
          (n - ((b + 1 : ℕ) : ℤ)) + (-a : ℤ) * (q' : ℤ) := by
        push_cast
        ring
      rw [Int.natMod, Int.natMod, heq, Int.add_mul_emod_self_right]
    rw [hmod]
  rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  refine Finset.sum_bij (fun b _ ↦ (n - ((b + 1 : ℕ) : ℤ)).natMod q') ?_ ?_ ?_ ?_
  · intro b _
    rw [Finset.mem_range, Int.natMod]
    have hm : 0 ≤ (n - ((b + 1 : ℕ) : ℤ)) % (q' : ℤ) := Int.emod_nonneg _ hq'Z
    have hlt : (n - ((b + 1 : ℕ) : ℤ)) % (q' : ℤ) < (q' : ℤ) :=
      Int.emod_lt_of_pos _ (by positivity)
    omega
  · intro b₁ hb₁ b₂ hb₂ h
    rw [Finset.mem_range] at hb₁ hb₂
    have hcast : ((n - ((b₁ + 1 : ℕ) : ℤ)).natMod q' : ℤ) =
        ((n - ((b₂ + 1 : ℕ) : ℤ)).natMod q' : ℤ) := congrArg Nat.cast h
    rw [Int.natMod, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hq'Z),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hq'Z)] at hcast
    have hdvd : (q' : ℤ) ∣ ((b₁ : ℤ) - b₂) := by
      have hsub_mod : ((n - ((b₁ + 1 : ℕ) : ℤ)) -
          (n - ((b₂ + 1 : ℕ) : ℤ))) % (q' : ℤ) = 0 := by
        rw [Int.sub_emod, hcast, sub_self, Int.zero_emod]
      have hsub : (n - ((b₁ + 1 : ℕ) : ℤ)) - (n - ((b₂ + 1 : ℕ) : ℤ)) =
          -((b₁ : ℤ) - b₂) := by push_cast; ring
      rw [hsub] at hsub_mod
      exact dvd_neg.mp (Int.dvd_of_emod_eq_zero hsub_mod)
    rcases hdvd with ⟨k, hk⟩
    by_contra hne
    rcases le_or_gt k (-1) with hk_neg | hk_pos
    · have : (q' : ℤ) * k ≤ -(q' : ℤ) := by nlinarith
      omega
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have : (q' : ℤ) ≤ (q' : ℤ) * k := by nlinarith
      omega
  · intro r hr
    rw [Finset.mem_range] at hr
    let b := ((n - 1 - (r : ℤ)) % (q' : ℤ)).toNat
    have hb_nn : 0 ≤ (n - 1 - (r : ℤ)) % (q' : ℤ) := Int.emod_nonneg _ hq'Z
    have hb_lt : b < q' := by
      have hlt := Int.emod_lt_of_pos (n - 1 - (r : ℤ)) (by positivity : (0 : ℤ) < q')
      omega
    refine ⟨b, Finset.mem_range.mpr hb_lt, ?_⟩
    have hbZ : (b : ℤ) = (n - 1 - (r : ℤ)) % (q' : ℤ) := Int.toNat_of_nonneg hb_nn
    have hdiff : n - ((b + 1 : ℕ) : ℤ) = (r : ℤ) + ((n - 1 - (r : ℤ)) / q') * q' := by
      have hdiv := Int.mul_ediv_add_emod (n - 1 - (r : ℤ)) (q' : ℤ)
      push_cast
      linarith
    rw [Int.natMod, hdiff, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
    exact Int.toNat_natCast r
  · intro _ _; rfl

/-- Lemma 3 (explicit bound): for `x ≥ 0`, `q ≥ 1`, and any `n : ℤ`,
`∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤ τ(q) * q * (x + log q + 1)`. -/
theorem sum_Icc_norm_coprimeIntervalExpSum_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (n : ℤ) :
    ∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤
      (q.divisors.card : ℝ) * (q : ℝ) * (x + Real.log q + 1) := by
  have hle_Icc : ∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤
      ∑ l ∈ Finset.Icc 1 q, ‖coprimeIntervalExpSum x q (n - l)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le q 1))
      fun _ _ _ ↦ norm_nonneg _
  have hbound : ∑ l ∈ Finset.Icc 1 q, ‖coprimeIntervalExpSum x q (n - l)‖ ≤
      ∑ d ∈ q.divisors, (q : ℝ) * (x + Real.log q + 1) := by
    calc ∑ l ∈ Finset.Icc 1 q, ‖coprimeIntervalExpSum x q (n - l)‖
        = ∑ l ∈ Finset.Icc 1 q, ‖∑ d ∈ q.divisors, (μ d : ℂ) *
            ∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
              CircleMethod.stdExp ((j : ℝ) * d * ((n - (l : ℤ) : ℤ) : ℝ) / q)‖ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [coprimeIntervalExpSum_eq_sum_divisors x hq]
      _ ≤ ∑ l ∈ Finset.Icc 1 q, ∑ d ∈ q.divisors,
            ‖∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
              CircleMethod.stdExp ((j : ℝ) * d * ((n - (l : ℤ) : ℤ) : ℝ) / q)‖ := by
          refine Finset.sum_le_sum fun l _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one d)
      _ = ∑ d ∈ q.divisors, ∑ l ∈ Finset.Icc 1 q,
            ‖∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
              CircleMethod.stdExp ((j : ℝ) * d * ((n - (l : ℤ) : ℤ) : ℝ) / q)‖ := Finset.sum_comm
      _ ≤ ∑ d ∈ q.divisors, (q : ℝ) * (x + Real.log q + 1) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
          set q' := q / d
          have hq_eq : q = d * q' := (Nat.mul_div_cancel' hd_dvd).symm
          have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq hd_dvd) hd_pos
          have hq'Z : (q' : ℤ) ≠ 0 := by positivity
          have hq'R : (q' : ℝ) ≠ 0 := by positivity
          have hdR : (d : ℝ) ≠ 0 := by positivity
          let g : ℕ → ℝ := fun r ↦ ‖∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
            CircleMethod.stdExp (((r : ℝ) / q') * j)‖
          have hcongr : ∑ l ∈ Finset.Icc 1 q,
              ‖∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
                CircleMethod.stdExp ((j : ℝ) * d * ((n - (l : ℤ) : ℤ) : ℝ) / q)‖ =
              ∑ l ∈ Finset.Icc 1 (d * q'), g ((n - (l : ℤ)).natMod q') := by
            rw [← hq_eq]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            dsimp [g]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hdiv_eq : (n - (l : ℤ)) =
                (((n - (l : ℤ)).natMod q' : ℕ) : ℤ) + ((n - (l : ℤ)) / q') * q' := by
              have hdm := Int.mul_ediv_add_emod (n - (l : ℤ)) (q' : ℤ)
              rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hq'Z)]
              linarith
            have hexp_eq : (j : ℝ) * d * ((n - (l : ℤ) : ℤ) : ℝ) / q =
                (((n - (l : ℤ)).natMod q' : ℕ) : ℝ) / q' * j +
                  ((j : ℤ) * ((n - (l : ℤ)) / q') : ℤ) := by
              conv_lhs => rw [hdiv_eq, hq_eq]
              push_cast
              field_simp [hdR, hq'R]
            rw [hexp_eq, CircleMethod.stdExp_add_intCast]
          rw [hcongr, sum_Icc_mul_mod_eq hq'_pos n g]
          have hsplit_r : ∑ r ∈ Finset.range q', g r =
              g 0 + ∑ r ∈ Finset.Icc 1 (q' - 1), g r := by
            have hsub : Finset.range q' = insert 0 (Finset.Icc 1 (q' - 1)) := by
              ext r
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
              omega
            rw [hsub, Finset.sum_insert (by simp)]
          rw [hsplit_r, mul_add]
          have h0_bound : (d : ℝ) * g 0 ≤ (q : ℝ) * x := by
            have hg0 : g 0 ≤ (⌊x * q⌋₊ / d : ℕ) := by
              dsimp [g]
              calc ‖∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
                    CircleMethod.stdExp (((0 : ℕ) : ℝ) / q' * j)‖
                  ≤ ∑ _j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
                    ‖CircleMethod.stdExp (((0 : ℕ) : ℝ) / q' * _j)‖ := norm_sum_le _ _
                _ = (⌊x * q⌋₊ / d : ℕ) := by simp
            have hdiv_le : ((⌊x * q⌋₊ / d : ℕ) : ℝ) ≤ x * q / d := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
              calc ((⌊x * q⌋₊ / d : ℕ) : ℝ) * d = (((⌊x * q⌋₊ / d * d : ℕ) : ℝ)) := by
                    push_cast; rfl
                _ ≤ (⌊x * q⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x * q⌋₊ d
                _ ≤ x * q := Nat.floor_le (by positivity)
            calc (d : ℝ) * g 0 ≤ (d : ℝ) * (x * q / d) :=
                  mul_le_mul_of_nonneg_left (hg0.trans hdiv_le) (Nat.cast_nonneg d)
              _ = (q : ℝ) * x := by field_simp [hdR]
          have hpos_bound : (d : ℝ) * ∑ r ∈ Finset.Icc 1 (q' - 1), g r ≤
              (q : ℝ) * (Real.log q + 1) := by
            have hterm : ∑ r ∈ Finset.Icc 1 (q' - 1), g r ≤
                ∑ r ∈ Finset.Icc 1 (q' - 1),
                  (q' : ℝ) / (2 * ((min r (q' - r) : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [Finset.mem_Icc] at hr
              have hdist : Real.distInt ((r : ℝ) / q') = ((min r (q' - r) : ℕ) : ℝ) / q' :=
                distInt_natCast_div_eq hr.1 (by omega)
              have hmin_pos : 0 < min r (q' - r) := lt_min hr.1 (by omega)
              have hne : Real.distInt ((r : ℝ) / q') ≠ 0 := by
                rw [hdist]
                exact ne_of_gt (by positivity)
              refine (norm_sum_Icc_stdExp_le (⌊x * q⌋₊ / d) hne).trans ?_
              refine (min_le_right _ _).trans_eq ?_
              rw [hdist]
              field_simp [hq'R]
            have hdiv_sum : ∑ r ∈ Finset.Icc 1 (q' - 1),
                (q' : ℝ) / (2 * ((min r (q' - r) : ℕ) : ℝ)) =
                (q' : ℝ) * ∑ r ∈ Finset.Icc 1 (q' - 1),
                  (1 : ℝ) / (2 * ((min r (q' - r) : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            have hlog_q' : Real.log (q' : ℝ) ≤ Real.log q :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self q d)
            have hmin_sum : ∑ r ∈ Finset.Icc 1 (q' - 1), g r ≤
                (q' : ℝ) * (Real.log q + 1) := by
              calc ∑ r ∈ Finset.Icc 1 (q' - 1), g r
                  ≤ (q' : ℝ) * ∑ r ∈ Finset.Icc 1 (q' - 1),
                      (1 : ℝ) / (2 * ((min r (q' - r) : ℕ) : ℝ)) := hterm.trans_eq hdiv_sum
                _ ≤ (q' : ℝ) * (Real.log q' + 1) :=
                    mul_le_mul_of_nonneg_left (sum_Icc_one_div_two_min_le hq'_pos)
                      (Nat.cast_nonneg q')
                _ ≤ (q' : ℝ) * (Real.log q + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q')
            calc (d : ℝ) * ∑ r ∈ Finset.Icc 1 (q' - 1), g r
                ≤ (d : ℝ) * ((q' : ℝ) * (Real.log q + 1)) :=
                  mul_le_mul_of_nonneg_left hmin_sum (Nat.cast_nonneg d)
              _ = (q : ℝ) * (Real.log q + 1) := by rw [hq_eq]; push_cast; ring
          linarith
  refine hle_Icc.trans (hbound.trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Elementary logarithmic bound `Real.log y ≤ α⁻¹ * y ^ α` for `y ≥ 1` and `α > 0`. -/
theorem log_le_inv_mul_rpow {y α : ℝ} (hy : 1 ≤ y) (hα : 0 < α) :
    Real.log y ≤ α⁻¹ * y ^ α := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hlog : Real.log (y ^ α) ≤ y ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos α)
  rw [Real.log_rpow hy_pos] at hlog
  rw [inv_mul_eq_div, le_div_iff₀' hα]
  linarith

/-- Lemma 3 (uniform `O_ε((x + 1) q^{1+ε})` asymptotic bound): for all `ε > 0`, there is
`C > 0` such that for all `q ≥ 3`, `x ≥ 0`, and `n : ℤ`,
`∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤ C * (x + 1) * q^{1 + ε}`. -/
theorem exists_sum_Icc_norm_coprimeIntervalExpSum_le_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ q : ℕ, 3 ≤ q → ∀ x : ℝ, 0 ≤ x → ∀ n : ℤ,
      ∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤
        C * (x + 1) * (q : ℝ) ^ (1 + ε) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let C₁ := Nat.divisorRpowBoundConst δ
  have hC₁ : 0 < C₁ := Nat.divisorRpowBoundConst_pos hδ
  refine ⟨C₁ * (δ⁻¹ + 1), by positivity, fun q hq x hx n ↦ ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hbase := sum_Icc_norm_coprimeIntervalExpSum_le hx hq1 n
  have htau : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := log_le_inv_mul_rpow hqR hδ
  have hq_rpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ.le
  have hfac : x + Real.log q + 1 ≤ (x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ) := by
    have h1 : x + 1 ≤ (x + 1) * (q : ℝ) ^ δ := le_mul_of_one_le_right (by linarith) hq_rpow_ge
    have h2 : Real.log q ≤ (x + 1) * (δ⁻¹ * (q : ℝ) ^ δ) :=
      hlog.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    nlinarith
  have hmul : (q.divisors.card : ℝ) * (q : ℝ) * (x + Real.log q + 1) ≤
      (C₁ * (q : ℝ) ^ δ) * (q : ℝ) * ((x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ)) := by
    gcongr
  refine hbase.trans (hmul.trans_eq ?_)
  have hrpow : (q : ℝ) ^ δ * (q : ℝ) * (q : ℝ) ^ δ = (q : ℝ) ^ (1 + ε) := by
    rw [mul_comm ((q : ℝ) ^ δ) (q : ℝ), mul_assoc, ← Real.rpow_add hq_pos,
      show δ + δ = ε by dsimp [δ]; ring]
    conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]
  calc C₁ * (q : ℝ) ^ δ * (q : ℝ) * ((x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ))
      = C₁ * (δ⁻¹ + 1) * (x + 1) * ((q : ℝ) ^ δ * (q : ℝ) * (q : ℝ) ^ δ) := by ring
    _ = C₁ * (δ⁻¹ + 1) * (x + 1) * (q : ℝ) ^ (1 + ε) := by rw [hrpow]

/-- Lemma 3 (exact `main.tex` signature): for fixed `ε > 0` and `x > 1 / 2`, there is `C > 0`
such that for all `q ≥ 3` and `n ≥ 1`,
`∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q (n - l)‖ ≤ C * q^{1 + ε}`. -/
theorem exists_sum_Icc_norm_coprimeIntervalExpSum_le {ε x : ℝ} (hε : 0 < ε) (hx : 1 / 2 < x) :
    ∃ C > 0, ∀ q : ℕ, 3 ≤ q → ∀ n : ℕ, 1 ≤ n →
      ∑ l ∈ Finset.Icc 1 (q - 1), ‖coprimeIntervalExpSum x q ((n : ℤ) - l)‖ ≤
        C * (q : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_sum_Icc_norm_coprimeIntervalExpSum_le_uniform hε
  refine ⟨C₀ * (x + 1), by positivity, fun q hq n _ ↦ ?_⟩
  simpa only [mul_assoc] using hbound q hq x (by linarith) n

/-! ### Lemma 4: Principal Dirichlet Gauss sum and Hölder's formula -/

/-- Lemma 4 (Ramanujan form): for `q ≥ 1` and `n : ℤ`, the principal Gauss sum `G(n, χ₀)`
equals `ZMod.ramanujanSum q n`. -/
theorem gaussSum_one_mulShift_eq_ramanujanSum {q : ℕ} [NeZero q] (n : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, (1 : DirichletCharacter ℂ q) a * CircleMethod.stdExp ((n : ℝ) * a / q) =
      ZMod.ramanujanSum q (n : ZMod q) := by
  rw [← gaussSum_mulShift_eq_sum_Icc (1 : DirichletCharacter ℂ q) n, ZMod.ramanujanSum_def]

/-- Lemma 4 (Hölder's formula): for `q ≥ 1` and `n : ℤ`,
`G(n, χ₀) = μ(q / (n, q)) * φ(q) / φ(q / (n, q))`. -/
theorem gaussSum_one_mulShift_eq_holder {q : ℕ} [NeZero q] (n : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, (1 : DirichletCharacter ℂ q) a * CircleMethod.stdExp ((n : ℝ) * a / q) =
      (μ (q / Int.gcd n q) : ℂ) * (q.totient : ℂ) / ((q / Int.gcd n q).totient : ℂ) := by
  rw [gaussSum_one_mulShift_eq_ramanujanSum, ZMod.ramanujanSum_intCast_eq_holder]
  have hdvd_q : Int.gcd n q ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n q)
  have hdiv_dvd : q / Int.gcd n q ∣ q := Nat.div_dvd_of_dvd hdvd_q
  have hphi_dvd : (q / Int.gcd n q).totient ∣ q.totient := Nat.totient_dvd_of_dvd hdiv_dvd
  have hdiv_pos : 0 < q / Int.gcd n q :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdvd_q)
      (Nat.gcd_pos_of_pos_right n.natAbs (NeZero.pos q))
  have hphi_pos : ((q / Int.gcd n q).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hdiv_pos).ne'
  rw [Nat.cast_div hphi_dvd hphi_pos]
  ring

/-- Lemma 4 (Hölder's formula in `gaussSum` form): for `q ≥ 1` and `n : ℤ`,
`gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (n : ZMod q)) =
μ(q / (n, q)) * φ(q) / φ(q / (n, q))`. -/
theorem gaussSum_principal_mulShift_eq_holder {q : ℕ} [NeZero q] (n : ℤ) :
    gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      (μ (q / Int.gcd n q) : ℂ) * (q.totient : ℂ) / ((q / Int.gcd n q).totient : ℂ) := by
  rw [gaussSum_mulShift_eq_sum_Icc, gaussSum_one_mulShift_eq_holder]

end Papers.arxiv_2104_00216
