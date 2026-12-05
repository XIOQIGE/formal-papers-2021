module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.EisensteinReciprocal
public import Mathlib.Data.List.Intervals

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Asymptotic Bounds and Analytic Reciprocal of the Weight-4 Eisenstein Series

Formalization of the Section 3.2 asymptotic theorem `abschaetzung`, Eq (`eq:beta`), Table 1,
Remark $\varepsilon_2 = 1 / 982$, Table 2, and the analytic reciprocal expansion
$1 / E_4(\tau) = \sum_{n=0}^{\infty} \beta_n q^n$ from Heim and Neuhauser (`arXiv:2101.04654`).

## Main declarations

* `kappaB_sigma3_250`, `eisenstein4_abschaetzung`, `eisenstein4_abschaetzung_strict`,
  `eisenstein4_abschaetzung_unconditional`, `eisenstein4_eq_beta`,
  `eisenstein4_remark_982_bounds`, `eisenstein4_remark_982_decimal_bounds`: exponential two-sided
  asymptotic bounds on $(-1)^n \beta_n / 240$.
* `table1_eisenstein4RecipCoeff_div_240`: verification of all ten integer entries $\beta_n / 240$
  ($1 \le n \le 10$) in Table 1.
* `eisenstein4_inv_hasSum`: nonvanishing of $E_4(\tau)$ and absolute convergence of
  $1 / E_4(\tau) = \sum_{n=0}^{\infty} \beta_n q^n$ on
  $\{\tau \in \mathbb{H} : \lVert q(\tau) \rVert < 1 / 232\}$.
* `eisenstein4_remark_762_counterexample`, `eisenstein4_table2_index_counterexample`: concrete
  counterexamples documenting compiled source discrepancies and Table 2 row indexing.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`), Section 3.2:
  * Analytic reciprocal identity $1 / E_4(\tau) = \sum_{n=0}^{\infty} \beta_n q^n$ (L606):
    `eisenstein4_inv_hasSum`.
  * Theorem `abschaetzung` and Eq (`eq:beta`): `kappaB_sigma3_250`, `eisenstein4_abschaetzung`,
    `eisenstein4_abschaetzung_strict`, `eisenstein4_abschaetzung_unconditional`,
    `eisenstein4_eq_beta`.
  * Table 1 (L715--724): `table1_eisenstein4RecipCoeff_div_240`.
  * Table 2 (``, L740--750): `eisenstein4_table2_index_counterexample`.
  * Remark on $\varepsilon_2 = 1 / 982$: `eisenstein4_remark_982_bounds`,
    `eisenstein4_remark_982_decimal_bounds`, `eisenstein4_remark_762_counterexample`.

## Formalization notes

* In the remark for $\varepsilon_2 = 1 / 982$, the printed lower bound $230.7648^{n-1}$ uses
  $231 - 231 / 982$ rather than $231 - 240 / 982$ and fails for sufficiently large $n$; the
  sharpest base from $\varepsilon_2 = 1 / 982$ is $231 - 240 / 982 \ge 230.7556$
  (`eisenstein4_remark_762_counterexample`, `eisenstein4_remark_982_bounds`,
  `eisenstein4_remark_982_decimal_bounds`).
* Table 2 (``) labels rows with indices $0 \dots 9$ while displaying the normalized
  values for $n = 1 \dots 10$ (`eisenstein4_table2_index_counterexample`).
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal MatrixGroups UpperHalfPlane

section AsymptoticEstimates

private lemma sigma3_one : ArithmeticFunction.sigma 3 1 = 1 := by decide
private lemma sigma3_two : ArithmeticFunction.sigma 3 2 = 9 := by decide
private lemma sigma3_three : ArithmeticFunction.sigma 3 3 = 28 := by decide
private lemma sigma3_four : ArithmeticFunction.sigma 3 4 = 73 := by decide
private lemma sigma3_five : ArithmeticFunction.sigma 3 5 = 126 := by decide
private lemma sigma3_six : ArithmeticFunction.sigma 3 6 = 252 := by decide
private lemma sigma3_seven : ArithmeticFunction.sigma 3 7 = 344 := by decide
private lemma sigma3_eight : ArithmeticFunction.sigma 3 8 = 585 := by decide
private lemma sigma3_nine : ArithmeticFunction.sigma 3 9 = 757 := by decide
private lemma sigma3_ten : ArithmeticFunction.sigma 3 10 = 1134 := by decide

private lemma oneSeq_pos (k : ℕ) (hk : 1 ≤ k) : 0 < oneSeq ℝ k := by
  cases k with
  | zero => omega
  | succ m => simp

private lemma oneSeq_mono (k : ℕ) (hk : 1 ≤ k) : oneSeq ℝ k ≤ oneSeq ℝ (k + 1) := by
  cases k with
  | zero => omega
  | succ m => simp

private lemma attachedPoly_sigma3_oneSeq_eval_neg240_C (n : ℕ) :
    (attachedPoly (sigma3Seq ℂ) (fun k ↦ (oneSeq ℝ k : ℂ)) n).eval (-240 : ℂ) =
      (eisenstein4RecipCoeff n : ℂ) := by
  have hone : (fun k ↦ (oneSeq ℝ k : ℂ)) = oneSeq ℂ := by
    ext k
    cases k <;> simp
  rw [hone, ← qPoly_def, ← eisenstein4RecipCoeff_eq_eval_qPoly (K := ℂ)]

private lemma ofReal_lt_gTwoRadius_sigma3 {T : ℝ} (hT₁ : T < 1) :
    ENNReal.ofReal T < gTwoRadius (sigma3Seq ℂ) :=
  lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hT₁) gTwoRadius_sigma3_ge_one

private lemma hasSum_choose_three_mul_pow {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun k : ℕ ↦ ((k + 3).choose 3 : ℝ) * T ^ k) (1 / (1 - T) ^ 4) := by
  have hnorm : ‖T‖ < 1 := by
    rw [Real.norm_of_nonneg hT₀]
    exact hT₁
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3 hnorm

private lemma eisenstein4_abs_pow_bounds {ε T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hT₀ : 0 < T) (hT₁ : T < 1) (hG : gTwoSeries (sigma3Seq ℂ) T ≤ ε)
    (hκ : kappaB (sigma3Seq ℂ) ε T < 240) :
    ∀ k : ℕ,
      240 * (231 - 240 * ε) ^ k ≤ |(eisenstein4RecipCoeff (k + 1) : ℝ)| ∧
        |(eisenstein4RecipCoeff (k + 1) : ℝ)| ≤ 240 * (231 + 240 * ε) ^ k ∧
        (1 ≤ k →
          240 * (231 - 240 * ε) ^ k < |(eisenstein4RecipCoeff (k + 1) : ℝ)| ∧
            |(eisenstein4RecipCoeff (k + 1) : ℝ)| < 240 * (231 + 240 * ε) ^ k) := by
  have h231 : ‖(-240 : ℂ) + 9‖ = 231 := by
    have h : (-240 : ℂ) + 9 = (-231 : ℝ) := by norm_num
    rw [h, Complex.norm_real]
    norm_num
  have hpos_low : 0 < 231 - 240 * ε := by
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
    have hmul : (1 - ε) * kappaB (sigma3Seq ℂ) ε T < (1 - ε) * 240 :=
      mul_lt_mul_of_pos_left hκ h1ε
    rw [kappaB_def, sigma3Seq_two, Complex.norm_ofNat] at hmul
    have hcancel : (1 - ε) * (1 / (1 - ε) * (1 / T + 9)) = 1 / T + 9 := by
      field_simp [h1ε.ne']
    have hinv : 0 < 1 / T := one_div_pos.mpr hT₀
    linarith
  have hpos_high : 0 < 231 + 240 * ε := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (231 - 240 * ε) * |(eisenstein4RecipCoeff m : ℝ)| < |(eisenstein4RecipCoeff (m + 1) : ℝ)| ∧
        |(eisenstein4RecipCoeff (m + 1) : ℝ)| <
          (231 + 240 * ε) * |(eisenstein4RecipCoeff m : ℝ)| := by
    intro m hm
    have hx : kappaB (sigma3Seq ℂ) ε T * oneSeq ℝ m < ‖(-240 : ℂ)‖ := by
      have hm1 : oneSeq ℝ m = 1 := by cases m with | zero => omega | succ j => simp
      rw [hm1, mul_one, norm_neg, Complex.norm_ofNat]
      exact hκ
    have hb := norm_eval_attachedPoly_bounds_B (g := sigma3Seq ℂ) (h := oneSeq ℝ)
      (n := m + 1) (x := (-240 : ℂ)) (sigma3Seq_one ℂ) (oneSeq_zero ℝ) oneSeq_pos oneSeq_mono
      hε₀ hε₁ hT₀ (ofReal_lt_gTwoRadius_sigma3 hT₁) hG (by omega) (by simpa using hx)
    simp only [Nat.add_sub_cancel] at hb
    rw [attachedPoly_sigma3_oneSeq_eval_neg240_C, attachedPoly_sigma3_oneSeq_eval_neg240_C] at hb
    have hm1 : oneSeq ℝ m = 1 := by cases m with | zero => omega | succ j => simp
    rw [oneSeq_succ, hm1, sigma3Seq_two, Complex.ofReal_one, mul_one, div_one, h231, norm_neg,
      Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_intCast] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  intro k
  induction k with
  | zero =>
    rw [eisenstein4RecipCoeff_one]
    refine ⟨by norm_num, by norm_num, fun h ↦ by omega⟩
  | succ m ih =>
    have hs := hstep (m + 1) (by omega)
    have hlow : 240 * (231 - 240 * ε) ^ (m + 1) < |(eisenstein4RecipCoeff (m + 2) : ℝ)| := by
      calc
        240 * (231 - 240 * ε) ^ (m + 1)
            = (231 - 240 * ε) * (240 * (231 - 240 * ε) ^ m) := by ring
        _ ≤ (231 - 240 * ε) * |(eisenstein4RecipCoeff (m + 1) : ℝ)| :=
          mul_le_mul_of_nonneg_left ih.1 hpos_low.le
        _ < |(eisenstein4RecipCoeff (m + 2) : ℝ)| := hs.1
    have hhigh : |(eisenstein4RecipCoeff (m + 2) : ℝ)| < 240 * (231 + 240 * ε) ^ (m + 1) := by
      calc
        |(eisenstein4RecipCoeff (m + 2) : ℝ)|
            < (231 + 240 * ε) * |(eisenstein4RecipCoeff (m + 1) : ℝ)| := hs.2
        _ ≤ (231 + 240 * ε) * (240 * (231 + 240 * ε) ^ m) :=
          mul_le_mul_of_nonneg_left ih.2.1 hpos_high.le
        _ = 240 * (231 + 240 * ε) ^ (m + 1) := by ring
    exact ⟨hlow.le, hhigh.le, fun _ ↦ ⟨hlow, hhigh⟩⟩

/-- Explicit form of `kappaB (sigma3Seq ℂ) (1 / 250) T`. -/
theorem kappaB_sigma3_250 (T : ℝ) :
    kappaB (sigma3Seq ℂ) (1 / 250) T =
      (250 / 249 : ℝ) * (1 / T + (ArithmeticFunction.sigma 3 2 : ℝ)) := by
  rw [kappaB_def, sigma3Seq_two, sigma3_two, Complex.norm_ofNat]
  norm_num

/-- Two-sided exponential bounds on `|βₙ|` for `1 ≤ n` given `0 < T < 1` with
`gTwoSeries (sigma3Seq ℂ) T ≤ 1 / 250` and `kappaB (sigma3Seq ℂ) (1 / 250) T < 8 / |B₄|`. -/
theorem eisenstein4_abschaetzung {T : ℝ} (hT₀ : 0 < T) (hT₁ : T < 1)
    (hG : gTwoSeries (sigma3Seq ℂ) T ≤ 1 / 250)
    (hκ : kappaB (sigma3Seq ℂ) (1 / 250) T < 8 / |((_root_.bernoulli 4 : ℚ) : ℝ)|)
    {n : ℕ} (hn : 1 ≤ n) :
    240 * ((1 - (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) ≤ |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| ≤
        240 * ((1 + (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) := by
  rw [eight_div_abs_bernoulli_four] at hκ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := eisenstein4_abs_pow_bounds (ε := 1 / 250) (T := T) (by norm_num) (by norm_num)
    hT₀ hT₁ hG hκ k
  have h1 : (1 - (1 / 250 : ℝ) * (240 / 231)) * 231 = 231 - 240 * (1 / 250) := by ring
  have h2 : (1 + (1 / 250 : ℝ) * (240 / 231)) * 231 = 231 + 240 * (1 / 250) := by ring
  rw [Nat.add_sub_cancel, h1, h2]
  exact ⟨hb.1, hb.2.1⟩

/-- Strict version of `eisenstein4_abschaetzung` for all `2 ≤ n`. -/
theorem eisenstein4_abschaetzung_strict {T : ℝ} (hT₀ : 0 < T) (hT₁ : T < 1)
    (hG : gTwoSeries (sigma3Seq ℂ) T ≤ 1 / 250)
    (hκ : kappaB (sigma3Seq ℂ) (1 / 250) T < 8 / |((_root_.bernoulli 4 : ℚ) : ℝ)|)
    {n : ℕ} (hn : 2 ≤ n) :
    240 * ((1 - (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) < |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| <
        240 * ((1 + (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) := by
  rw [eight_div_abs_bernoulli_four] at hκ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := (eisenstein4_abs_pow_bounds (ε := 1 / 250) (T := T) (by norm_num) (by norm_num)
    hT₀ hT₁ hG hκ k).2.2 (by omega)
  have h1 : (1 - (1 / 250 : ℝ) * (240 / 231)) * 231 = 231 - 240 * (1 / 250) := by ring
  have h2 : (1 + (1 / 250 : ℝ) * (240 / 231)) * 231 = 231 + 240 * (1 / 250) := by ring
  rw [Nat.add_sub_cancel, h1, h2]
  exact hb

/-- Unconditional instantiation of `eisenstein4_abschaetzung` via `T = 87 / 20000`. -/
theorem eisenstein4_abschaetzung_unconditional {n : ℕ} (hn : 1 ≤ n) :
    240 * ((1 - (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) ≤ |(eisenstein4RecipCoeff n : ℝ)| ∧
      |(eisenstein4RecipCoeff n : ℝ)| ≤
        240 * ((1 + (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) := by
  have hB := gTwoSeries_sigma3_at_87_20000
  have hG : gTwoSeries (sigma3Seq ℂ) (87 / 20000) ≤ 1 / 250 :=
    hB.2.1.le.trans (by norm_num)
  have hκ : kappaB (sigma3Seq ℂ) (1 / 250) (87 / 20000) < 8 / |((_root_.bernoulli 4 : ℚ) : ℝ)| := by
    rw [eight_div_abs_bernoulli_four, kappaB_sigma3_250, sigma3_two]
    norm_num
  exact eisenstein4_abschaetzung (by norm_num) (by norm_num) hG hκ hn

private lemma abs_recipCoeff_eq_signed (n : ℕ) :
    |(eisenstein4RecipCoeff n : ℝ)| = (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) := by
  have hs := eisenstein4RecipCoeff_sign n
  have h := abs_of_pos hs
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
  exact h

/-- Two-sided integer-base bounds `230^(n-1) ≤ (-1)^n * βₙ / 240 ≤ 232^(n-1)` for `1 ≤ n`. -/
theorem eisenstein4_eq_beta {n : ℕ} (hn : 1 ≤ n) :
    (230 : ℝ) ^ (n - 1) ≤ (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ∧
      (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ≤ (232 : ℝ) ^ (n - 1) := by
  have hb := eisenstein4_abschaetzung_unconditional hn
  rw [abs_recipCoeff_eq_signed] at hb
  have hlow_base : (230 : ℝ) ≤ (1 - (1 / 250 : ℝ) * (240 / 231)) * 231 := by norm_num
  have hhigh_base : (1 + (1 / 250 : ℝ) * (240 / 231)) * 231 ≤ (232 : ℝ) := by norm_num
  have hlow_pow : (230 : ℝ) ^ (n - 1) ≤ ((1 - (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) hlow_base (n - 1)
  have hhigh_pow : ((1 + (1 / 250 : ℝ) * (240 / 231)) * 231) ^ (n - 1) ≤ (232 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) hhigh_base (n - 1)
  constructor <;> linarith

/-- Sharp two-sided bounds `(231 - 240 / 982)^(n-1) ≤ (-1)^n * βₙ / 240 ≤ (231 + 240 / 982)^(n-1)`
from `ε₂ = 1 / 982` and `T = 87 / 20000`, valid for all `1 ≤ n`. -/
theorem eisenstein4_remark_982_bounds {n : ℕ} (hn : 1 ≤ n) :
    (231 - 240 / 982 : ℝ) ^ (n - 1) ≤ (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ∧
      (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ≤ (231 + 240 / 982 : ℝ) ^ (n - 1) := by
  have hB := gTwoSeries_sigma3_at_87_20000
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := eisenstein4_abs_pow_bounds (ε := 1 / 982) (T := 87 / 20000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hB.2.1.le hB.2.2.2 k
  rw [abs_recipCoeff_eq_signed] at hb
  have h1 : (231 - 240 * (1 / 982) : ℝ) = 231 - 240 / 982 := by ring
  have h2 : (231 + 240 * (1 / 982) : ℝ) = 231 + 240 / 982 := by ring
  rw [h1, h2] at hb
  simp only [Nat.add_sub_cancel]
  constructor <;> linarith [hb.1, hb.2.1]

/-- Decimal form of `eisenstein4_remark_982_bounds`:
`230.7556^(n-1) ≤ (-1)^n * βₙ / 240 ≤ 231.2444^(n-1)` for all `1 ≤ n`. -/
theorem eisenstein4_remark_982_decimal_bounds {n : ℕ} (hn : 1 ≤ n) :
    (230.7556 : ℝ) ^ (n - 1) ≤ (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ∧
      (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 ≤ (231.2444 : ℝ) ^ (n - 1) := by
  have hb := eisenstein4_remark_982_bounds hn
  have hlow : (230.7556 : ℝ) ^ (n - 1) ≤ (231 - 240 / 982 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 1)
  have hhigh : (231 + 240 / 982 : ℝ) ^ (n - 1) ≤ (231.2444 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 1)
  exact ⟨hlow.trans hb.1, hb.2.trans hhigh⟩

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), ih, Finset.sum_range_succ, add_comm]

private lemma eisenstein4RecipCoeff_three :
    eisenstein4RecipCoeff 3 = -240 * 53308 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, eisenstein4RecipCoeff_zero,
    eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two]

private lemma eisenstein4RecipCoeff_four :
    eisenstein4RecipCoeff 4 = 240 * 12301607 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, eisenstein4RecipCoeff_zero,
    eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three]

private lemma eisenstein4RecipCoeff_five :
    eisenstein4RecipCoeff 5 = -240 * 2838775326 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five,
    eisenstein4RecipCoeff_zero, eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two,
    eisenstein4RecipCoeff_three, eisenstein4RecipCoeff_four]

private lemma eisenstein4RecipCoeff_six :
    eisenstein4RecipCoeff 6 = 240 * 655088819748 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five, sigma3_six,
    eisenstein4RecipCoeff_zero, eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two,
    eisenstein4RecipCoeff_three, eisenstein4RecipCoeff_four, eisenstein4RecipCoeff_five]

private lemma eisenstein4RecipCoeff_seven :
    eisenstein4RecipCoeff 7 = -240 * 151171301803544 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five, sigma3_six,
    sigma3_seven, eisenstein4RecipCoeff_zero, eisenstein4RecipCoeff_one,
    eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three, eisenstein4RecipCoeff_four,
    eisenstein4RecipCoeff_five, eisenstein4RecipCoeff_six]

private lemma eisenstein4RecipCoeff_eight :
    eisenstein4RecipCoeff 8 = 240 * 34884983226375975 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five, sigma3_six,
    sigma3_seven, sigma3_eight, eisenstein4RecipCoeff_zero, eisenstein4RecipCoeff_one,
    eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three, eisenstein4RecipCoeff_four,
    eisenstein4RecipCoeff_five, eisenstein4RecipCoeff_six, eisenstein4RecipCoeff_seven]

private lemma eisenstein4RecipCoeff_nine :
    eisenstein4RecipCoeff 9 = -240 * 8050218792755033557 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five, sigma3_six,
    sigma3_seven, sigma3_eight, sigma3_nine, eisenstein4RecipCoeff_zero,
    eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three,
    eisenstein4RecipCoeff_four, eisenstein4RecipCoeff_five, eisenstein4RecipCoeff_six,
    eisenstein4RecipCoeff_seven, eisenstein4RecipCoeff_eight]

private lemma eisenstein4RecipCoeff_ten :
    eisenstein4RecipCoeff 10 = 240 * 1857705425589167301906 := by
  rw [eisenstein4RecipCoeff_succ, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [sigma3_one, sigma3_two, sigma3_three, sigma3_four, sigma3_five, sigma3_six,
    sigma3_seven, sigma3_eight, sigma3_nine, sigma3_ten, eisenstein4RecipCoeff_zero,
    eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three,
    eisenstein4RecipCoeff_four, eisenstein4RecipCoeff_five, eisenstein4RecipCoeff_six,
    eisenstein4RecipCoeff_seven, eisenstein4RecipCoeff_eight, eisenstein4RecipCoeff_nine]

/-- Verification of all ten integer entries $\beta_n / 240$ ($1 \le n \le 10$) in Table 1. -/
theorem table1_eisenstein4RecipCoeff_div_240 :
    ((List.Ico 1 11).map fun n ↦ eisenstein4RecipCoeff n / 240) =
      [-1, 231, -53308, 12301607, -2838775326, 655088819748, -151171301803544,
        34884983226375975, -8050218792755033557, 1857705425589167301906] := by
  have hIco : List.Ico 1 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
  rw [hIco]
  simp only [List.map_cons, List.map_nil]
  rw [eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two, eisenstein4RecipCoeff_three,
    eisenstein4RecipCoeff_four, eisenstein4RecipCoeff_five, eisenstein4RecipCoeff_six,
    eisenstein4RecipCoeff_seven, eisenstein4RecipCoeff_eight, eisenstein4RecipCoeff_nine,
    eisenstein4RecipCoeff_ten]
  norm_num

/-- Analytic reciprocal identity on the upper half plane: for `τ : ℍ` with
`‖Function.Periodic.qParam 1 τ‖ < 1 / 232`, `ModularForm.E₄ τ ≠ 0` and
`∑' n, (βₙ : ℂ) * q^n = (ModularForm.E₄ τ)⁻¹`. -/
theorem eisenstein4_inv_hasSum {τ : ℍ} (hτ : ‖Function.Periodic.qParam 1 τ‖ < 1 / 232) :
    ModularForm.E₄ τ ≠ 0 ∧
      HasSum (fun n : ℕ ↦ (eisenstein4RecipCoeff n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
        (ModularForm.E₄ τ)⁻¹ := by
  let q : ℂ := Function.Periodic.qParam 1 τ
  have hq_lt_one : ‖q‖ < 1 := by
    have : ‖q‖ < 1 / 232 := hτ
    linarith
  have hf_norm : Summable fun n : ℕ ↦ ‖(eisenstein4RecipCoeff n : ℂ) * q ^ n‖ := by
    rw [← summable_nat_add_iff 1]
    have h232 : 232 * ‖q‖ < 1 := by
      have : ‖q‖ < 1 / 232 := hτ
      linarith
    have hgeom : Summable fun m : ℕ ↦ (240 * ‖q‖) * (232 * ‖q‖) ^ m :=
      (summable_geometric_of_lt_one (by positivity) h232).mul_left (240 * ‖q‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
    have hb := (eisenstein4_eq_beta (n := m + 1) (by omega)).2
    rw [Nat.add_sub_cancel, ← abs_recipCoeff_eq_signed] at hb
    have habs : |(eisenstein4RecipCoeff (m + 1) : ℝ)| ≤ 240 * (232 : ℝ) ^ m := by linarith
    calc
      ‖(eisenstein4RecipCoeff (m + 1) : ℂ) * q ^ (m + 1)‖
          = |(eisenstein4RecipCoeff (m + 1) : ℝ)| * ‖q‖ ^ (m + 1) := by
            rw [norm_mul, norm_pow, Complex.norm_intCast]
      _ ≤ (240 * (232 : ℝ) ^ m) * ‖q‖ ^ (m + 1) := by gcongr
      _ = (240 * ‖q‖) * (232 * ‖q‖) ^ m := by rw [pow_succ']; ring
  have hf : Summable fun n : ℕ ↦ (eisenstein4RecipCoeff n : ℂ) * q ^ n := hf_norm.of_norm
  have hE4_sum :
      HasSum (fun m : ℕ ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m * q ^ m)
        (ModularForm.E₄ τ) := by
    have : Fact (IsCusp .infty 𝒮ℒ) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one one_mem_strictPeriods_SL⟩
    exact ModularForm.hasSum_qExpansion (f := ModularForm.E₄) zero_lt_one
      one_mem_strictPeriods_SL τ
  have hg_norm :
      Summable fun m : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m * q ^ m‖ := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable fun k : ℕ ↦ (2160 * ‖q‖) * (((k + 3).choose 3 : ℝ) * ‖q‖ ^ k) :=
      (hasSum_choose_three_mul_pow (norm_nonneg q) hq_lt_one).summable.mul_left (2160 * ‖q‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (Nat.succ_ne_zero k)]
    have hs := (sigma3_le_three_halves_cube (k := k + 1) (by omega)).trans
      (three_halves_cube_le_nine_choose (k + 1))
    rw [show k + 1 + 2 = k + 3 by omega] at hs
    calc
      ‖((240 : ℂ) * (ArithmeticFunction.sigma 3 (k + 1) : ℂ)) * q ^ (k + 1)‖
          = 240 * (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * ‖q‖ ^ (k + 1) := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
      _ ≤ 240 * (9 * ((k + 3).choose 3 : ℝ)) * ‖q‖ ^ (k + 1) := by gcongr
      _ = (2160 * ‖q‖) * (((k + 3).choose 3 : ℝ) * ‖q‖ ^ k) := by rw [pow_succ']; ring
  have hprod : (∑' n : ℕ, (eisenstein4RecipCoeff n : ℂ) * q ^ n) * ModularForm.E₄ τ = 1 := by
    rw [← hE4_sum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
    have hterm :
        ∀ n : ℕ,
          (∑ kl ∈ Finset.antidiagonal n,
              ((eisenstein4RecipCoeff kl.1 : ℂ) * q ^ kl.1) *
                ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2 * q ^ kl.2)) =
            if n = 0 then (1 : ℂ) else 0 := by
      intro n
      have hsum :
          (∑ kl ∈ Finset.antidiagonal n,
              ((eisenstein4RecipCoeff kl.1 : ℂ) * q ^ kl.1) *
                ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2 * q ^ kl.2)) =
            (∑ kl ∈ Finset.antidiagonal n,
              (eisenstein4RecipCoeff kl.1 : ℂ) *
                (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2) * q ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hkl' := Finset.mem_antidiagonal.mp hkl
        calc
          ((eisenstein4RecipCoeff kl.1 : ℂ) * q ^ kl.1) *
              ((UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2 * q ^ kl.2)
              = ((eisenstein4RecipCoeff kl.1 : ℂ) *
                  (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2) *
                  (q ^ kl.1 * q ^ kl.2) := by ring
          _ = ((eisenstein4RecipCoeff kl.1 : ℂ) *
                (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2) * q ^ n := by
            rw [← pow_add, hkl']
      have hcoeff :
          (∑ kl ∈ Finset.antidiagonal n,
              (eisenstein4RecipCoeff kl.1 : ℂ) *
                (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff kl.2) =
            if n = 0 then (1 : ℂ) else 0 := by
        have hmul := congrArg (PowerSeries.coeff n) eisenstein4RecipCoeff_mul_qExpansion_E4
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hmul
        simpa [PowerSeries.coeff_mk] using hmul
      rw [hsum, hcoeff]
      cases n <;> simp
    simp_rw [hterm]
    exact (hasSum_ite_eq 0 (1 : ℂ)).tsum_eq
  refine ⟨right_ne_zero_of_mul_eq_one hprod, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hprod]
  exact hf.hasSum

private def e4Coeff (k : ℕ) : ℝ :=
  if k = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 k : ℝ)

private def signedRecip (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (eisenstein4RecipCoeff m : ℝ)

private def e4Partial (r : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * e4Coeff k * r ^ k

private lemma signedRecip_pos (m : ℕ) : 0 < signedRecip m :=
  eisenstein4RecipCoeff_sign m

private lemma signedRecip_ratio_ge (m : ℕ) (hm : 1 ≤ m) :
    230 * signedRecip (m - 1) ≤ signedRecip m := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp [signedRecip, eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_zero]
      norm_num
    | succ j =>
      have hb := (eisenstein4RecipCoeff_bounds_B (n := j + 2) (by omega)).1
      rw [eisenstein4RecipCoeff_one, abs_recipCoeff_eq_signed, abs_recipCoeff_eq_signed,
        show j + 2 - 1 = j + 1 by omega] at hb
      have hpos : 0 < signedRecip (j + 1) := signedRecip_pos (j + 1)
      have hc : (230 : ℝ) ≤ |231 + (1 / 982 : ℝ) * ((-240 : ℤ) : ℝ)| := by norm_num
      change 230 * signedRecip (j + 1) ≤ signedRecip (j + 2)
      simp only [signedRecip] at hpos ⊢
      nlinarith

private lemma signedRecip_convolution (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - m) * e4Coeff (n - m)) * signedRecip m =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [e4Coeff, signedRecip]
  | succ d =>
    rw [ite_eq_right (Nat.succ_ne_zero d), Finset.sum_range_succ, Nat.sub_self, pow_zero,
      show e4Coeff 0 = 1 by rfl, one_mul, one_mul]
    have hsum :
        ∑ m ∈ Finset.range (d + 1),
            ((-1 : ℝ) ^ (d + 1 - m) * e4Coeff (d + 1 - m)) * signedRecip m =
          (-1 : ℝ) ^ (d + 1) *
            (240 * ∑ k ∈ Finset.Icc 1 (d + 1),
              (ArithmeticFunction.sigma 3 k : ℝ) * (eisenstein4RecipCoeff (d + 1 - k) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ d + 1 - m) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Finset.mem_range.mp hm₁
        have h2 := Finset.mem_range.mp hm₂
        omega
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨d + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        have hne : d + 1 - m ≠ 0 := by omega
        have hsub : d + 1 - (d + 1 - m) = m := by omega
        have hpow : (-1 : ℝ) ^ (d + 1 - m) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (d + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        simp only [e4Coeff, signedRecip, hne, ↓reduceIte, hsub]
        calc
          (-1 : ℝ) ^ (d + 1 - m) * (240 * (ArithmeticFunction.sigma 3 (d + 1 - m) : ℝ)) *
              ((-1 : ℝ) ^ m * (eisenstein4RecipCoeff m : ℝ))
              = ((-1 : ℝ) ^ (d + 1 - m) * (-1 : ℝ) ^ m) *
                  (240 * ((ArithmeticFunction.sigma 3 (d + 1 - m) : ℝ) *
                    (eisenstein4RecipCoeff m : ℝ))) := by ring
          _ = (-1 : ℝ) ^ (d + 1) *
                (240 * ((ArithmeticFunction.sigma 3 (d + 1 - m) : ℝ) *
                  (eisenstein4RecipCoeff m : ℝ))) := by rw [hpow]
    rw [hsum]
    have hrec :
        (eisenstein4RecipCoeff (d + 1) : ℝ) =
          -240 * ∑ k ∈ Finset.Icc 1 (d + 1),
            (ArithmeticFunction.sigma 3 k : ℝ) * (eisenstein4RecipCoeff (d + 1 - k) : ℝ) := by
      have h := eisenstein4RecipCoeff_succ d
      exact_mod_cast h
    simp only [signedRecip]
    rw [hrec]
    ring

private lemma signedRecip_partial_sum_eq_one (r : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), signedRecip m * r ^ m * e4Partial r (N - m) = 1 := by
  induction N with
  | zero =>
    simp [signedRecip, e4Partial, e4Coeff]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hsplit :
        ∑ m ∈ Finset.range (n + 1), signedRecip m * r ^ m * e4Partial r (n + 1 - m) =
          (∑ m ∈ Finset.range (n + 1), signedRecip m * r ^ m * e4Partial r (n - m)) +
            ∑ m ∈ Finset.range (n + 1),
              signedRecip m * r ^ m *
                ((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m) * r ^ (n + 1 - m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub, e4Partial, Finset.sum_range_succ, mul_add]
      rfl
    rw [hsplit, ih]
    have h0 : e4Partial r 0 = 1 := by simp [e4Partial, e4Coeff]
    rw [h0, mul_one]
    have hconv := signedRecip_convolution (n + 1)
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self, pow_zero,
      show e4Coeff 0 = 1 by rfl, one_mul, one_mul] at hconv
    have hrest :
        (∑ m ∈ Finset.range (n + 1),
            signedRecip m * r ^ m *
              ((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m) * r ^ (n + 1 - m))) +
          signedRecip (n + 1) * r ^ (n + 1) =
        r ^ (n + 1) *
          ((∑ m ∈ Finset.range (n + 1),
              ((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m)) * signedRecip m) +
            signedRecip (n + 1)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        have hpow : r ^ m * r ^ (n + 1 - m) = r ^ (n + 1) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        calc
          signedRecip m * r ^ m *
              ((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m) * r ^ (n + 1 - m))
              = (r ^ m * r ^ (n + 1 - m)) *
                  (((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m)) * signedRecip m) := by ring
          _ = r ^ (n + 1) *
                (((-1 : ℝ) ^ (n + 1 - m) * e4Coeff (n + 1 - m)) * signedRecip m) := by rw [hpow]
      · ring
    rw [add_assoc, hrest, hconv, mul_zero, add_zero]

private lemma e4Partial_bounds_at_r :
    let r : ℝ := 10000 / 2307647
    e4Partial r 0 = 1 ∧
      (-1 / 20 : ℝ) ≤ e4Partial r 1 ∧
      (5 / 10000 : ℝ) ≤ e4Partial r 2 ∧
      (-1 / 100000 : ℝ) ≤ e4Partial r 3 ∧
      ∀ K : ℕ, 4 ≤ K → 0 ≤ e4Partial r K := by
  intro r
  have hr₀ : 0 ≤ r := by dsimp [r]; norm_num
  have hr₁ : r < 1 := by dsimp [r]; norm_num
  have h0 : e4Partial r 0 = 1 := by
    simp [e4Partial, e4Coeff]
  have h1 : e4Partial r 1 = 1 - 240 * r := by
    simp [e4Partial, Finset.sum_range_succ, e4Coeff]
    ring
  have h2 : e4Partial r 2 = 1 - 240 * r + 2160 * r ^ 2 := by
    simp [e4Partial, Finset.sum_range_succ, e4Coeff, sigma3_two]
    ring
  have h3 : e4Partial r 3 = 1 - 240 * r + 2160 * r ^ 2 - 6720 * r ^ 3 := by
    simp [e4Partial, Finset.sum_range_succ, e4Coeff, sigma3_two, sigma3_three]
    ring
  have h4 : e4Partial r 4 = 1 - 240 * r + 2160 * r ^ 2 - 6720 * r ^ 3 + 17520 * r ^ 4 := by
    simp [e4Partial, Finset.sum_range_succ, e4Coeff, sigma3_two, sigma3_three, sigma3_four]
    ring
  have h5 :
      e4Partial r 5 =
        1 - 240 * r + 2160 * r ^ 2 - 6720 * r ^ 3 + 17520 * r ^ 4 - 30240 * r ^ 5 := by
    simp [e4Partial, Finset.sum_range_succ, e4Coeff, sigma3_two, sigma3_three,
      sigma3_four, sigma3_five]
    ring
  refine ⟨h0, by rw [h1]; dsimp [r]; norm_num, by rw [h2]; dsimp [r]; norm_num,
    by rw [h3]; dsimp [r]; norm_num, ?_⟩
  intro K hK
  by_cases hK4 : K = 4
  · subst hK4
    rw [h4]
    dsimp [r]
    norm_num
  · by_cases hK5 : K = 5
    · subst hK5
      rw [h5]
      dsimp [r]
      norm_num
    · have hK6 : 6 ≤ K := by omega
      have hdiff :
          e4Partial r K - e4Partial r 5 =
            ∑ k ∈ Finset.Ico 6 (K + 1), (-1 : ℝ) ^ k * e4Coeff k * r ^ k := by
        have hsplit := Finset.sum_range_add_sum_Ico
          (fun k ↦ (-1 : ℝ) ^ k * e4Coeff k * r ^ k) (show 6 ≤ K + 1 by omega)
        change (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * e4Coeff k * r ^ k) -
            (∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k * e4Coeff k * r ^ k) = _
        linarith
      have htail_abs :
          |e4Partial r K - e4Partial r 5| ≤
            2160 * (1 / (1 - r) ^ 4 - ∑ k ∈ Finset.range 6, ((k + 3).choose 3 : ℝ) * r ^ k) := by
        rw [hdiff]
        have h1' :
            |∑ k ∈ Finset.Ico 6 (K + 1), (-1 : ℝ) ^ k * e4Coeff k * r ^ k| ≤
              ∑ k ∈ Finset.Ico 6 (K + 1), 2160 * (((k + 3).choose 3 : ℝ) * r ^ k) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk6 : 6 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk0 : k ≠ 0 := by omega
          have hk_nn : (0 : ℝ) ≤ 240 * (ArithmeticFunction.sigma 3 k : ℝ) := by positivity
          simp only [e4Coeff, hk0, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_of_nonneg hk_nn, abs_of_nonneg (pow_nonneg hr₀ k)]
          have hs := (sigma3_le_three_halves_cube (k := k) (by omega)).trans
            (three_halves_cube_le_nine_choose k)
          have hch : ((k + 2).choose 3 : ℝ) ≤ ((k + 3).choose 3 : ℝ) := by
            exact_mod_cast Nat.choose_le_choose 3 (by omega : k + 2 ≤ k + 3)
          calc
            240 * (ArithmeticFunction.sigma 3 k : ℝ) * r ^ k
                ≤ 240 * (9 * ((k + 2).choose 3 : ℝ)) * r ^ k := by gcongr
            _ ≤ 240 * (9 * ((k + 3).choose 3 : ℝ)) * r ^ k := by gcongr
            _ = 2160 * (((k + 3).choose 3 : ℝ) * r ^ k) := by ring
        have hsum_ico :
            ∑ k ∈ Finset.Ico 6 (K + 1), ((k + 3).choose 3 : ℝ) * r ^ k =
              (∑ k ∈ Finset.range (K + 1), ((k + 3).choose 3 : ℝ) * r ^ k) -
                (∑ k ∈ Finset.range 6, ((k + 3).choose 3 : ℝ) * r ^ k) := by
          have := Finset.sum_range_add_sum_Ico
            (fun k ↦ ((k + 3).choose 3 : ℝ) * r ^ k) (show 6 ≤ K + 1 by omega)
          linarith
        have hgeom := hasSum_choose_three_mul_pow hr₀ hr₁
        have hpart :
            ∑ k ∈ Finset.range (K + 1), ((k + 3).choose 3 : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 4 := by
          rw [← hgeom.tsum_eq]
          exact hgeom.summable.sum_le_tsum (Finset.range (K + 1)) fun k _ ↦ by positivity
        rw [← Finset.mul_sum, hsum_ico] at h1'
        linarith
      have h5_ge : (4 / 10 ^ 7 : ℝ) ≤ e4Partial r 5 := by
        rw [h5]
        dsimp [r]
        norm_num
      have htail_le :
          2160 * (1 / (1 - r) ^ 4 - ∑ k ∈ Finset.range 6, ((k + 3).choose 3 : ℝ) * r ^ k) ≤
            1 / 10 ^ 7 := by
        have hc3 : Nat.choose 3 3 = 1 := by decide
        have hc4 : Nat.choose 4 3 = 4 := by decide
        have hc5 : Nat.choose 5 3 = 10 := by decide
        have hc6 : Nat.choose 6 3 = 20 := by decide
        have hc7 : Nat.choose 7 3 = 35 := by decide
        have hc8 : Nat.choose 8 3 = 56 := by decide
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [hc3, hc4, hc5, hc6, hc7, hc8]
        dsimp [r]
        norm_num
      have habs := abs_sub_le_iff.mp (htail_abs.trans htail_le)
      linarith

/-- Disproof of the printed lower bound `230.7648^(n-1) ≤ (-1)^n * βₙ / 240` for all `1 ≤ n`. -/
theorem eisenstein4_remark_762_counterexample :
    ¬ ∀ n : ℕ, 1 ≤ n →
      (230.7648 : ℝ) ^ (n - 1) ≤ (-1 : ℝ) ^ n * (eisenstein4RecipCoeff n : ℝ) / 240 := by
  intro hall
  let r : ℝ := 10000 / 2307647
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hstep : ∀ m : ℕ, 1 ≤ m →
      signedRecip (m - 1) * r ^ (m - 1) ≤ 2 * (signedRecip m * r ^ m) := by
    intro m hm
    have hrat := signedRecip_ratio_ge m hm
    have h230r : (1 : ℝ) ≤ 2 * (230 * r) := by dsimp [r]; norm_num
    have hpow : r ^ m = r * r ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k => rw [Nat.add_sub_cancel, pow_succ']
    have hpos : 0 ≤ signedRecip (m - 1) * r ^ (m - 1) :=
      mul_nonneg (signedRecip_pos (m - 1)).le (pow_nonneg hr_pos.le _)
    rw [hpow]
    calc
      signedRecip (m - 1) * r ^ (m - 1)
          ≤ (2 * (230 * r)) * (signedRecip (m - 1) * r ^ (m - 1)) := by nlinarith
      _ = 2 * ((230 * signedRecip (m - 1)) * (r * r ^ (m - 1))) := by ring
      _ ≤ 2 * (signedRecip m * (r * r ^ (m - 1))) := by
        gcongr
  have hE := e4Partial_bounds_at_r
  have hbound : ∀ M : ℕ, (9 / 10 : ℝ) * (signedRecip (M + 4) * r ^ (M + 4)) ≤ 1 := by
    intro M
    have hsum := signedRecip_partial_sum_eq_one r (M + 4)
    have hsplit :
        ∑ m ∈ Finset.range (M + 5), signedRecip m * r ^ m * e4Partial r (M + 4 - m) =
          (∑ m ∈ Finset.range (M + 1), signedRecip m * r ^ m * e4Partial r (M + 4 - m)) +
            signedRecip (M + 1) * r ^ (M + 1) * e4Partial r 3 +
            signedRecip (M + 2) * r ^ (M + 2) * e4Partial r 2 +
            signedRecip (M + 3) * r ^ (M + 3) * e4Partial r 1 +
            signedRecip (M + 4) * r ^ (M + 4) * e4Partial r 0 := by
      simp only [Finset.sum_range_succ]
      have h0 : M + 4 - (M + 4) = 0 := by omega
      have h1 : M + 4 - (M + 3) = 1 := by omega
      have h2 : M + 4 - (M + 2) = 2 := by omega
      have h3 : M + 4 - (M + 1) = 3 := by omega
      rw [h0, h1, h2, h3]
    rw [hsplit] at hsum
    have hhead :
        0 ≤ ∑ m ∈ Finset.range (M + 1), signedRecip m * r ^ m * e4Partial r (M + 4 - m) := by
      refine Finset.sum_nonneg fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      exact mul_nonneg (mul_nonneg (signedRecip_pos m).le (pow_nonneg hr_pos.le m))
        (hE.2.2.2.2 (M + 4 - m) (by omega))
    have hpair1 :
        0 ≤ signedRecip (M + 1) * r ^ (M + 1) * e4Partial r 3 +
          signedRecip (M + 2) * r ^ (M + 2) * e4Partial r 2 := by
      have hs12 := hstep (M + 2) (by omega)
      rw [show M + 2 - 1 = M + 1 by omega] at hs12
      have hp1 : 0 ≤ signedRecip (M + 1) * r ^ (M + 1) :=
        mul_nonneg (signedRecip_pos _).le (pow_nonneg hr_pos.le _)
      have hp2 : 0 ≤ signedRecip (M + 2) * r ^ (M + 2) :=
        mul_nonneg (signedRecip_pos _).le (pow_nonneg hr_pos.le _)
      nlinarith [hE.2.2.1, hE.2.2.2.1]
    have hpair2 :
        (9 / 10 : ℝ) * (signedRecip (M + 4) * r ^ (M + 4)) ≤
          signedRecip (M + 3) * r ^ (M + 3) * e4Partial r 1 +
            signedRecip (M + 4) * r ^ (M + 4) * e4Partial r 0 := by
      have hs34 := hstep (M + 4) (by omega)
      rw [show M + 4 - 1 = M + 3 by omega] at hs34
      have hp3 : 0 ≤ signedRecip (M + 3) * r ^ (M + 3) :=
        mul_nonneg (signedRecip_pos _).le (pow_nonneg hr_pos.le _)
      have hp4 : 0 ≤ signedRecip (M + 4) * r ^ (M + 4) :=
        mul_nonneg (signedRecip_pos _).le (pow_nonneg hr_pos.le _)
      rw [hE.1]
      nlinarith [hE.2.1]
    linarith
  let q : ℝ := 230.7647 / 230.7648
  have hq₀ : 0 ≤ q := by dsimp [q]; norm_num
  have hq₁ : q < 1 := by dsimp [q]; norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hε : (0 : ℝ) < 240 * 9 / (10 * 230.7647) := by norm_num
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) _ hε
  let M : ℕ := K
  have hq_lt : q ^ (M + 3) < 240 * 9 / (10 * 230.7647) := by
    have hdist := hK (M + 3) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq₀ _)] at hdist
    exact hdist
  have hlow := hall (M + 4) (by omega)
  rw [show M + 4 - 1 = M + 3 by omega] at hlow
  have hlow' : 240 * (230.7648 : ℝ) ^ (M + 3) ≤ signedRecip (M + 4) := by
    change _ ≤ (-1 : ℝ) ^ (M + 4) * (eisenstein4RecipCoeff (M + 4) : ℝ)
    linarith
  have hup := hbound M
  have hinv_r : r * 230.7647 = 1 := by dsimp [r]; norm_num
  have hmul :
      (9 / 10 : ℝ) * (240 * (230.7648 : ℝ) ^ (M + 3) * r ^ (M + 4)) ≤ 1 := by
    have hr4 : 0 ≤ r ^ (M + 4) := pow_nonneg hr_pos.le _
    nlinarith
  have hpow_eq : (230.7648 : ℝ) ^ (M + 3) * r ^ (M + 4) = r / q ^ (M + 3) := by
    have hq_pos : 0 < q := by dsimp [q]; norm_num
    have hqr : q * (230.7648 : ℝ) * r = 1 := by dsimp [q, r]; norm_num
    rw [pow_succ r (M + 3)]
    have hprod : (q * (230.7648 : ℝ) * r) ^ (M + 3) = 1 := by rw [hqr, one_pow]
    rw [mul_pow, mul_pow] at hprod
    have hqp : q ^ (M + 3) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    calc
      (230.7648 : ℝ) ^ (M + 3) * (r ^ (M + 3) * r)
          = ((q ^ (M + 3) * (230.7648 : ℝ) ^ (M + 3) * r ^ (M + 3)) * r) / q ^ (M + 3) := by
            field_simp [hqp]
      _ = r / q ^ (M + 3) := by rw [hprod, one_mul]
  rw [mul_assoc (240 : ℝ), hpow_eq] at hmul
  have hq_pos : 0 < q ^ (M + 3) := pow_pos (by dsimp [q]; norm_num) _
  have hcontra : 240 * 9 / (10 * 230.7647) ≤ q ^ (M + 3) := by
    have h1 : (9 / 10 : ℝ) * (240 * r) ≤ q ^ (M + 3) := by
      have hdiv : (9 / 10 : ℝ) * (240 * r) / q ^ (M + 3) ≤ 1 := by
        simpa only [mul_div_assoc] using hmul
      have := (div_le_iff₀ hq_pos).mp hdiv
      linarith
    have hr_val : r = 1 / 230.7647 := by dsimp [r]; norm_num
    rw [hr_val] at h1
    linarith
  linarith

/-- Counterexample showing Table 2 (``) indexes rows from `0..9` while the values
displayed are for `n = 1..10`: at `n = 0`, `β₀ / (240 * 230^(-1 : ℤ)) ≠ -1` (and at `n = 1`,
`β₁ / 240 = -1` and `β₂ / (240 * 230) = 231 / 230`). -/
theorem eisenstein4_table2_index_counterexample :
    (eisenstein4RecipCoeff 0 : ℝ) / (240 * (230 : ℝ) ^ (-1 : ℤ)) ≠ -1 ∧
      (eisenstein4RecipCoeff 1 : ℝ) / (240 * (230 : ℝ) ^ (0 : ℤ)) = -1 ∧
      (eisenstein4RecipCoeff 2 : ℝ) / (240 * (230 : ℝ) ^ (1 : ℤ)) = 231 / 230 := by
  rw [eisenstein4RecipCoeff_zero, eisenstein4RecipCoeff_one, eisenstein4RecipCoeff_two]
  norm_num

end AsymptoticEstimates

end Papers.arxiv_2101_04654
