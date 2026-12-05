module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04100.SetCoverMultipliers

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.IntervalCases

/-!
# Direct Sum-of-Squares Rank Upper Bound for Set Cover

Direct `O(√n log n)` sum-of-squares rank upper bound for the Set Cover instance on the Boolean
hypercube `{0, 1}^σ` from Appendix A (``) of Kurpisz, Potechin, and
Wirth (`arXiv:2107.04100`), proved via explicit Chebyshev envelope polynomials without invoking the
general Symmetric Quadratic Function (SQF) certificate:

1. **Piecewise envelope and slope bounds (`exists_scAppendixP1_properties`,
   `exists_scAppendixP2_properties`)**: exterior Chebyshev Rivlin growth, exterior convexity on
   `(-∞, -1]`, and secant-slope bounds establishing the piecewise upper and lower envelopes of
   `scAppendixP1`, `scAppendixP2`, and `scAppendixP2.derivative` across `[0, n]`.
2. **Residual nonnegativity and direct Set Cover SoS rank bound (`scAppendixResidualF`,
   `scAppendixResidualF_neg_at_one`, `scAppendixResidualF_nonneg`,
   `exists_scAppendixResidualF_nonneg`, `exists_scAppendix_sosRank_le`,
   `sc_sosRank_le_bigO_direct`)**: nonnegativity of
   `f(x) = (x - 2) - p_1(x) h_1(x) - p_2(x) h_2(x)` on `[0, n]` for every `2 ≤ n` (with sharpness
   witness `f(1) = -1 / 2 < 0` at `n = 1`), Markov–Lukács lifting to the Boolean hypercube, and the
   resulting `O(√|σ| log |σ|)` upper bound on `sosRank (scConstraints σ) (hammingWeightPoly σ)`.

## Main declarations

- **Envelope bounds**: `Papers.arxiv_2107_04100.exists_scAppendixP1_properties`,
  `Papers.arxiv_2107_04100.exists_scAppendixP2_properties`.
- **Residual nonnegativity & direct Set Cover rank theorem**:
  `Papers.arxiv_2107_04100.scAppendixResidualF`,
  `Papers.arxiv_2107_04100.scAppendixResidualF_neg_at_one`,
  `Papers.arxiv_2107_04100.scAppendixResidualF_nonneg`,
  `Papers.arxiv_2107_04100.exists_scAppendixResidualF_nonneg`,
  `Papers.arxiv_2107_04100.exists_scAppendix_sosRank_le`,
  `Papers.arxiv_2107_04100.sc_sosRank_le_bigO_direct`,
  `Papers.arxiv_2107_04100.scAppendix_fin_two_witness`.

## Source correspondence

Corresponds to `arxiv.tex`, Appendix A
(``, lines 1034–1167):
- `` (lines 1034–1057): `exists_scAppendixP1_properties`.
- `` (lines 1059–1109): `exists_scAppendixP2_properties`.
- `` (lines 1114–1151): `scAppendixResidualF`,
  `scAppendixResidualF_neg_at_one`, `scAppendixResidualF_nonneg`,
  `exists_scAppendixResidualF_nonneg`.
- Direct proof of `` (lines 1152–1167): `exists_scAppendix_sosRank_le`,
  `sc_sosRank_le_bigO_direct`.

## Formalization Notes

None (in Appendix A, `` and `` work in the
regime `n ≥ C` and line 1141 notes `n ≥ 2`, matching feasibility of Set Cover; we prove both the
`∃ C, ∀ n ≥ C` form `exists_scAppendixResidualF_nonneg` and the sharp `2 ≤ n` refinement
`scAppendixResidualF_nonneg`, with `scAppendixResidualF_neg_at_one` showing `2 ≤ n` is sharp).
-/

public section

open MvPolynomial Polynomial Polynomial.Chebyshev Optimization.SumOfSquares
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Envelope, Convexity, and Slope Properties of `p₁` and `p₂` -/

section EnvelopeProperties

private lemma two_pow_le_exp_nat (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
  exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp (by simpa [one_div] using h1)

private lemma exp_sub_div_le_div {U V : ℝ} (hV : 0 < V) (hVU : V ≤ U) :
    Real.exp ((U - V) / U) ≤ U / V := by
  have hU : 0 < U := hV.trans_le hVU
  have h := Real.add_one_le_exp (V / U - 1)
  rw [sub_add_cancel, show V / U - 1 = -((U - V) / U) by field_simp [hU.ne']; ring,
    Real.exp_neg] at h
  exact (inv_le_inv₀ (div_pos hU hV) (Real.exp_pos _)).mp (by rwa [inv_div])

private lemma two_le_log_of_nine_le {n : ℕ} (hn : 9 ≤ n) : 2 ≤ Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.le_log_iff_exp_le hn_pos]
  have h1 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h' : (8 / 7 : ℝ)⁻¹ ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; norm_num at h ⊢; linarith
    exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 8 / 7) (Real.exp_pos _)).mp h'
  calc
    Real.exp 2 = Real.exp (((16 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by norm_num
    _ = (Real.exp (1 / 8 : ℝ)) ^ 16 := Real.exp_nat_mul _ 16
    _ ≤ (8 / 7 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 16
    _ ≤ 9 := by norm_num
    _ ≤ (n : ℝ) := by exact_mod_cast hn

private lemma four_mul_sqrt_mul_log_le_two_mul_deg (n : ℕ) :
    4 * Real.sqrt n * Real.log n ≤ (2 * scAppendixDeg n : ℝ) := by
  have hceil : 2 * Real.sqrt n * Real.log n ≤ (scAppendixDeg n : ℝ) := by
    rw [scAppendixDeg_def]; exact Nat.le_ceil _
  linarith

private lemma one_le_scAppendixC2_of_one_le_C1 {n : ℕ} (hn : 1 ≤ n) (hc1 : 1 ≤ scAppendixC1 n) :
    1 ≤ scAppendixC2 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrel : scAppendixC2 n = 2 * (n : ℝ) * scAppendixC1 n := by
    rw [scAppendixC2_def, scAppendixC1_def]; field_simp [hn_pos.ne']
  rw [hrel]; nlinarith

private lemma antitoneOn_eval_T_sq_Iic_neg_one (d : ℕ) :
    AntitoneOn (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) (Set.Iic (-1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x _ y _ _; simp
  · exact (strictAntiOn_eval_T_sq_Iic_neg_one hd).antitoneOn

private lemma eval_T_sq_le_one_of_mem_Icc (d : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ((T ℝ d).eval y) ^ 2 ≤ 1 := by
  have h := eval_T_real_mem_Icc (d : ℤ) hy; nlinarith [h.1, h.2]

private noncomputable def rivlinBase (x : ℝ) : ℝ :=
  -x + Real.sqrt (x ^ 2 - 1)

private lemma one_le_rivlinBase {x : ℝ} (hx : x ≤ -1) : 1 ≤ rivlinBase x := by
  dsimp [rivlinBase]; linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

private lemma rivlinBase_inv_eq {x : ℝ} (hx : x ≤ -1) :
    (rivlinBase x)⁻¹ = -x - Real.sqrt (x ^ 2 - 1) := by
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  exact inv_eq_of_mul_eq_one_right (by dsimp [rivlinBase]; nlinarith)

private lemma eval_T_sq_eq_rivlinBase {x : ℝ} (hx : x ≤ -1) (d : ℕ) :
    ((T ℝ d).eval x) ^ 2 = ((rivlinBase x) ^ d + ((rivlinBase x) ^ d)⁻¹) ^ 2 / 4 := by
  rw [eval_T_eq_neg_one_pow_mul_half_rivlin_le_neg_one hx, ← rivlinBase_inv_eq hx]
  change ((-1 : ℝ) ^ d * (((rivlinBase x)⁻¹ ^ d + (rivlinBase x) ^ d) / 2)) ^ 2 = _
  rw [mul_pow, ← pow_mul, mul_comm d 2, (even_two_mul d).neg_one_pow, one_mul, inv_pow,
    div_pow, add_comm]
  norm_num

private lemma one_le_eval_T_sq_of_le_neg_one {x : ℝ} (hx : x ≤ -1) (d : ℕ) :
    1 ≤ ((T ℝ d).eval x) ^ 2 := by
  rw [eval_T_sq_eq_rivlinBase hx d]
  set r : ℝ := (rivlinBase x) ^ d
  have hr : 0 < r := zero_lt_one.trans_le (one_le_pow₀ (one_le_rivlinBase hx))
  have hid : (r + r⁻¹) ^ 2 = (r - r⁻¹) ^ 2 + 4 := by
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    linear_combination 4 * this
  nlinarith [sq_nonneg (r - r⁻¹)]

private lemma rivlinBase_antitone {x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ -1) :
    rivlinBase x₂ ≤ rivlinBase x₁ := by
  dsimp [rivlinBase]
  linarith [Real.sqrt_le_sqrt (show x₂ ^ 2 - 1 ≤ x₁ ^ 2 - 1 by nlinarith)]

private lemma rivlin_ratio_step {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) (k : ℕ) :
    (a ^ k + (a ^ k)⁻¹) * (b ^ (k + 1) + (b ^ (k + 1))⁻¹) ≤
      (a ^ (k + 1) + (a ^ (k + 1))⁻¹) * (b ^ k + (b ^ k)⁻¹) := by
  set A : ℝ := a ^ k
  set B : ℝ := b ^ k
  have ha : 1 ≤ a := hb.trans hab
  have hB : 1 ≤ B := one_le_pow₀ hb
  have hBA : B ≤ A := pow_le_pow_left₀ (by linarith) hab k
  have hA : 1 ≤ A := hB.trans hBA
  have hpos : 0 < A * B * a * b := by positivity
  have hdiff :
      ((a ^ (k + 1) + (a ^ (k + 1))⁻¹) * (b ^ k + (b ^ k)⁻¹) -
        (a ^ k + (a ^ k)⁻¹) * (b ^ (k + 1) + (b ^ (k + 1))⁻¹)) * (A * B * a * b) =
      (a - b) * (A ^ 2 * B ^ 2 * a * b - 1) + (a * b - 1) * (A ^ 2 * a - B ^ 2 * b) := by
    have hA0 : A ≠ 0 := by linarith
    have hB0 : B ≠ 0 := by linarith
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    rw [pow_succ, pow_succ]
    change ((A * a + (A * a)⁻¹) * (B + B⁻¹) - (A + A⁻¹) * (B * b + (B * b)⁻¹)) * (A * B * a * b) = _
    field_simp [hA0, hB0, ha0, hb0]; ring
  have hAB : 1 ≤ A ^ 2 * B ^ 2 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  have hab1 : 1 ≤ a * b := by nlinarith
  have hprod1 : 1 ≤ A ^ 2 * B ^ 2 * a * b := by
    rw [mul_assoc (A ^ 2 * B ^ 2)]
    exact one_le_mul_of_one_le_of_one_le hAB hab1
  have hterm1 : 0 ≤ (a - b) * (A ^ 2 * B ^ 2 * a * b - 1) := mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ (a * b - 1) * (A ^ 2 * a - B ^ 2 * b) := by
    have hsq : B ^ 2 ≤ A ^ 2 := by nlinarith
    have hBAa : B ^ 2 * b ≤ A ^ 2 * a := by nlinarith
    exact mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma eval_T_sq_div_mono_deg {x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ -1)
    {d₀ d : ℕ} (hd : d₀ ≤ d) :
    ((T ℝ d₀).eval x₁) ^ 2 / ((T ℝ d₀).eval x₂) ^ 2 ≤
      ((T ℝ d).eval x₁) ^ 2 / ((T ℝ d).eval x₂) ^ 2 := by
  have hx₁ : x₁ ≤ -1 := hx₁₂.trans hx₂
  set a : ℝ := rivlinBase x₁
  set b : ℝ := rivlinBase x₂
  have hb : 1 ≤ b := one_le_rivlinBase hx₂
  have hab : b ≤ a := rivlinBase_antitone hx₁₂ hx₂
  have ha : 1 ≤ a := hb.trans hab
  have hbase : ∀ k : ℕ, d₀ ≤ k →
      (a ^ d₀ + (a ^ d₀)⁻¹) / (b ^ d₀ + (b ^ d₀)⁻¹) ≤
        (a ^ k + (a ^ k)⁻¹) / (b ^ k + (b ^ k)⁻¹) := by
    intro k hk
    induction hk with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact rivlin_ratio_step hb hab m
  have hsq := pow_le_pow_left₀ (by positivity) (hbase d hd) 2
  rw [eval_T_sq_eq_rivlinBase hx₁ d₀, eval_T_sq_eq_rivlinBase hx₂ d₀,
    eval_T_sq_eq_rivlinBase hx₁ d, eval_T_sq_eq_rivlinBase hx₂ d]
  change ((a ^ d₀ + (a ^ d₀)⁻¹) ^ 2 / 4) / ((b ^ d₀ + (b ^ d₀)⁻¹) ^ 2 / 4) ≤
    ((a ^ d + (a ^ d)⁻¹) ^ 2 / 4) / ((b ^ d + (b ^ d)⁻¹) ^ 2 / 4)
  rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0), ← div_pow, ← div_pow]
  exact hsq

private lemma eval_T_sq_mono_deg {x : ℝ} (hx : x ≤ -1) {d₀ d : ℕ} (hd : d₀ ≤ d) :
    ((T ℝ d₀).eval x) ^ 2 ≤ ((T ℝ d).eval x) ^ 2 := by
  have h := eval_T_sq_div_mono_deg hx le_rfl hd
  have hneg : ∀ k : ℕ, ((T ℝ k).eval (-1)) ^ 2 = 1 := fun k ↦ by
    rw [T_eval_neg_one, Int.cast_negOnePow_natCast, ← pow_mul, mul_comm k 2,
      (even_two_mul k).neg_one_pow]
  rw [hneg d₀, hneg d, div_one, div_one] at h
  exact h

private lemma mul_eval_T_sq_le_of_deg_le {x₁ x₂ c₁ c₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ -1)
    (hc₂ : 0 < c₂) {d₀ d : ℕ} (hd : d₀ ≤ d)
    (h0 : c₁ * ((T ℝ d₀).eval x₂) ^ 2 ≤ c₂ * ((T ℝ d₀).eval x₁) ^ 2) :
    c₁ * ((T ℝ d).eval x₂) ^ 2 ≤ c₂ * ((T ℝ d).eval x₁) ^ 2 := by
  have hpos₀ : 0 < ((T ℝ d₀).eval x₂) ^ 2 :=
    zero_lt_one.trans_le (one_le_eval_T_sq_of_le_neg_one hx₂ d₀)
  have hpos : 0 < ((T ℝ d).eval x₂) ^ 2 :=
    zero_lt_one.trans_le (one_le_eval_T_sq_of_le_neg_one hx₂ d)
  have hrat0 : c₁ / c₂ ≤ ((T ℝ d₀).eval x₁) ^ 2 / ((T ℝ d₀).eval x₂) ^ 2 :=
    (div_le_div_iff₀ hc₂ hpos₀).mpr (by linarith)
  have hrat := hrat0.trans (eval_T_sq_div_mono_deg hx₁₂ hx₂ hd)
  linarith [(div_le_div_iff₀ hc₂ hpos).mp hrat]

private lemma rivlinBase_neg_one_sub_div {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) :
    rivlinBase (-1 - c / n) =
      ((Real.sqrt (2 * n + c) + Real.sqrt c) / Real.sqrt (2 * n)) ^ 2 := by
  dsimp [rivlinBase]
  have hrad : (-1 - c / n) ^ 2 - 1 = (2 * n + c) * c / n ^ 2 := by field_simp [hn.ne']; ring
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le,
    div_pow, Real.sq_sqrt (by positivity)]
  have hnum : (Real.sqrt (2 * n + c) + Real.sqrt c) ^ 2 =
      2 * n + 2 * c + 2 * (Real.sqrt (2 * n + c) * Real.sqrt c) := by
    linear_combination Real.sq_sqrt (show 0 ≤ 2 * n + c by positivity) + Real.sq_sqrt hc
  rw [hnum]; field_simp [hn.ne']; ring

private lemma sqrt_two_mul_add_le_mul_sqrt {n : ℕ} (hn : 9 ≤ n) {c β₁ β₂ : ℝ}
    (hc : 0 ≤ c) (hβ₁0 : 0 ≤ β₁) (hβ₂0 : 0 ≤ β₂)
    (hβ₁ : 2 + c / 9 ≤ β₁ ^ 2) (hβ₂ : c ≤ β₂ ^ 2) :
    Real.sqrt (2 * (n : ℝ) + c) + Real.sqrt c ≤ (β₁ + β₂ / 3) * Real.sqrt n := by
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt3 : 3 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (2 * (n : ℝ) + c) ≤ β₁ * Real.sqrt n := by
    calc
      Real.sqrt (2 * (n : ℝ) + c) ≤ Real.sqrt (β₁ ^ 2 * (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = β₁ * Real.sqrt n := by rw [Real.sqrt_mul (sq_nonneg β₁), Real.sqrt_sq hβ₁0]
  have h2 : Real.sqrt c ≤ β₂ := by rw [← Real.sqrt_sq hβ₂0]; exact Real.sqrt_le_sqrt hβ₂
  nlinarith

private lemma exp_le_rivlinBase_div_pow {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ α r : ℝ}
    (hc₂ : 0 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hα : 0 < α)
    (hU : Real.sqrt (2 * (n : ℝ) + c₁) + Real.sqrt c₁ ≤ α * Real.sqrt n)
    (hr : r ≤ 4 * Real.log n * ((Real.sqrt c₁ - Real.sqrt c₂) / α)) :
    Real.exp r ≤ (rivlinBase (-1 - c₁ / (n : ℝ))) ^ (scAppendixDeg n) /
      (rivlinBase (-1 - c₂ / (n : ℝ))) ^ (scAppendixDeg n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hc₁0 : 0 ≤ c₁ := hc₂.trans hc₁₂
  set d := scAppendixDeg n
  set U : ℝ := Real.sqrt (2 * (n : ℝ) + c₁) + Real.sqrt c₁
  set V : ℝ := Real.sqrt (2 * (n : ℝ) + c₂) + Real.sqrt c₂
  set S : ℝ := Real.sqrt (2 * (n : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hV_pos : 0 < V := by
    linarith [Real.sqrt_pos.mpr (show 0 < 2 * (n : ℝ) + c₂ by positivity), Real.sqrt_nonneg c₂]
  have h1 : Real.sqrt (2 * (n : ℝ) + c₂) ≤ Real.sqrt (2 * (n : ℝ) + c₁) :=
    Real.sqrt_le_sqrt (by linarith)
  have hVU : V ≤ U := by linarith [Real.sqrt_le_sqrt hc₁₂]
  have hdiff_ge : Real.sqrt c₁ - Real.sqrt c₂ ≤ U - V := by linarith
  have hsqrt_diff_nn : 0 ≤ Real.sqrt c₁ - Real.sqrt c₂ := sub_nonneg.mpr (Real.sqrt_le_sqrt hc₁₂)
  have hfrac : (Real.sqrt c₁ - Real.sqrt c₂) / (α * Real.sqrt n) ≤ (U - V) / U := by
    rw [div_le_div_iff₀ (by positivity) (hV_pos.trans_le hVU)]
    exact (mul_le_mul_of_nonneg_left hU hsqrt_diff_nn).trans
      (mul_le_mul_of_nonneg_right hdiff_ge (by positivity))
  have hexp_arg : r ≤ ((2 * d : ℕ) : ℝ) * ((U - V) / U) := by
    have hd_ge : 4 * Real.sqrt n * Real.log n ≤ ((2 * d : ℕ) : ℝ) := by
      simpa [Nat.cast_mul] using four_mul_sqrt_mul_log_le_two_mul_deg n
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    calc
      r ≤ 4 * Real.log n * ((Real.sqrt c₁ - Real.sqrt c₂) / α) := hr
      _ = (4 * Real.sqrt n * Real.log n) * ((Real.sqrt c₁ - Real.sqrt c₂) / (α * Real.sqrt n)) := by
          field_simp [hsqrt_pos.ne', hα.ne']
      _ ≤ ((2 * d : ℕ) : ℝ) * ((U - V) / U) :=
          mul_le_mul hd_ge hfrac (by positivity) (by positivity)
  have hdiv_eq : (rivlinBase (-1 - c₁ / (n : ℝ))) ^ d /
      (rivlinBase (-1 - c₂ / (n : ℝ))) ^ d = (U / V) ^ (2 * d) := by
    rw [rivlinBase_neg_one_sub_div hc₁0 hn_pos, rivlinBase_neg_one_sub_div hc₂ hn_pos,
      ← pow_mul, ← pow_mul, ← div_pow, div_div_div_cancel_right₀ hS_pos.ne']
  rw [hdiv_eq]
  calc
    Real.exp r ≤ Real.exp (((2 * d : ℕ) : ℝ) * ((U - V) / U)) := Real.exp_le_exp.mpr hexp_arg
    _ = (Real.exp ((U - V) / U)) ^ (2 * d) := Real.exp_nat_mul _ (2 * d)
    _ ≤ (U / V) ^ (2 * d) := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_sub_div_le_div hV_pos hVU) _

private lemma sq_le_rivlinBase_four_thirds_pow {n : ℕ} (hn : 9 ≤ n) :
    (n : ℝ) ^ 2 ≤ (rivlinBase (-1 - (4 / 3 : ℝ) / (n : ℝ))) ^ (scAppendixDeg n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hU : Real.sqrt (2 * (n : ℝ) + 4 / 3) + Real.sqrt (4 / 3) ≤ 2 * Real.sqrt n := by
    have h2 := sqrt_two_mul_add_le_mul_sqrt hn (c := 2) (β₁ := 3 / 2) (β₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [Real.sqrt_le_sqrt (show 2 * (n : ℝ) + 4 / 3 ≤ 2 * (n : ℝ) + 2 by linarith),
      Real.sqrt_le_sqrt (by norm_num : (4 / 3 : ℝ) ≤ 2)]
  have hsqrt43 : (1 : ℝ) ≤ Real.sqrt (4 / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hexp := exp_le_rivlinBase_div_pow (by omega : 1 ≤ n) (c₁ := 4 / 3) (c₂ := 0) (α := 2)
    (r := 2 * Real.log n) le_rfl (by norm_num) (by norm_num) hU
    (by rw [Real.sqrt_zero, sub_zero]; nlinarith)
  have hbase0 : rivlinBase (-1 - 0 / (n : ℝ)) = 1 := by simp [rivlinBase]
  rw [hbase0, one_pow, div_one] at hexp
  calc
    (n : ℝ) ^ 2 = (Real.exp (Real.log n)) ^ 2 := by rw [Real.exp_log hn_pos]
    _ = Real.exp (2 * Real.log n) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (rivlinBase (-1 - (4 / 3 : ℝ) / (n : ℝ))) ^ (scAppendixDeg n) := hexp

private lemma one_le_scAppendixC1_of_nine_le {n : ℕ} (hn : 9 ≤ n) : 1 ≤ scAppendixC1 n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have h43_le : -1 - (4 / 3 : ℝ) / (n : ℝ) ≤ -1 := by
    have : 0 ≤ (4 / 3 : ℝ) / (n : ℝ) := by positivity
    linarith
  have harg : -1 - 2 / (n : ℝ) ≤ -1 - (4 / 3 : ℝ) / (n : ℝ) := by
    linarith [div_le_div_of_nonneg_right (by norm_num : (4 / 3 : ℝ) ≤ 2) hn_pos.le]
  set r : ℝ := (rivlinBase (-1 - 2 / (n : ℝ))) ^ (scAppendixDeg n)
  have ha : (n : ℝ) ^ 2 ≤ r := (sq_le_rivlinBase_four_thirds_pow hn).trans
    (pow_le_pow_left₀ (by linarith [one_le_rivlinBase h43_le]) (rivlinBase_antitone harg h43_le) _)
  have hT_ge : (n : ℝ) ^ 4 / 4 ≤ ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
    rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring,
      eval_T_sq_eq_rivlinBase (harg.trans h43_le)]
    have hr_nn : 0 ≤ r := by nlinarith
    have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_nn
    have hsq := pow_le_pow_left₀ (by positivity) (show (n : ℝ) ^ 2 ≤ r + r⁻¹ by linarith) 2
    nlinarith
  have hn2_ge : (81 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow4 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 / 4 := by
    nlinarith [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
  rw [scAppendixC1_def, one_div]
  exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)

private lemma ten_le_eval_T_sq_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    10 ≤ ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
  rw [← two_mul_sq_mul_scAppendixC1 (by omega : 1 ≤ n)]
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [one_le_scAppendixC1_of_nine_le hn]

private lemma eval_T_sq_ratio_ge_of_rivlin {n : ℕ} (hn : 9 ≤ n) {c₁ c₂ α : ℝ} {k : ℕ}
    (hc₂ : 4 / 3 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hα : 0 < α)
    (hU : Real.sqrt (2 * (n : ℝ) + c₁) + Real.sqrt c₁ ≤ α * Real.sqrt n)
    (hk : (k : ℝ) ≤ 8 * ((Real.sqrt c₁ - Real.sqrt c₂) / α)) :
    (256 * (4 : ℝ) ^ k / 289) * ((T ℝ (scAppendixDeg n)).eval (-1 - c₂ / (n : ℝ))) ^ 2 ≤
      ((T ℝ (scAppendixDeg n)).eval (-1 - c₁ / (n : ℝ))) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hc₁0 : 0 ≤ c₁ := hc₂0.trans hc₁₂
  set d := scAppendixDeg n
  set a : ℝ := rivlinBase (-1 - c₁ / (n : ℝ))
  set b : ℝ := rivlinBase (-1 - c₂ / (n : ℝ))
  have hx₁ : -1 - c₁ / (n : ℝ) ≤ -1 := by linarith [div_nonneg hc₁0 hn_pos.le]
  have hx₂ : -1 - c₂ / (n : ℝ) ≤ -1 := by linarith [div_nonneg hc₂0 hn_pos.le]
  have h43_le : -1 - (4 / 3 : ℝ) / (n : ℝ) ≤ -1 := by
    have : 0 ≤ (4 / 3 : ℝ) / (n : ℝ) := by positivity
    linarith
  have hb_ge16 : (16 : ℝ) ≤ b ^ d := by
    have h43 : -1 - c₂ / (n : ℝ) ≤ -1 - (4 / 3 : ℝ) / (n : ℝ) := by
      linarith [div_le_div_of_nonneg_right hc₂ hn_pos.le]
    have hpow := (sq_le_rivlinBase_four_thirds_pow hn).trans
      (pow_le_pow_left₀ (by linarith [one_le_rivlinBase h43_le])
        (rivlinBase_antitone h43 h43_le) d)
    nlinarith
  have hb_pos : 0 < b ^ d := by linarith
  have hT2_le : ((T ℝ d).eval (-1 - c₂ / (n : ℝ))) ^ 2 ≤ (289 / 1024 : ℝ) * (b ^ d) ^ 2 := by
    rw [eval_T_sq_eq_rivlinBase hx₂ d]
    have hinv : (b ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity)
      (show b ^ d + (b ^ d)⁻¹ ≤ (17 / 16 : ℝ) * b ^ d by linarith) 2
    nlinarith
  have hr : (k : ℝ) ≤ 4 * Real.log n * ((Real.sqrt c₁ - Real.sqrt c₂) / α) :=
    hk.trans (mul_le_mul_of_nonneg_right (by linarith [two_le_log_of_nine_le hn])
      (div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hc₁₂)) hα.le))
  have ha_ge : (2 : ℝ) ^ k * b ^ d ≤ a ^ d := (le_div_iff₀ hb_pos).mp
    ((two_pow_le_exp_nat k).trans
      (exp_le_rivlinBase_div_pow (by omega) hc₂0 hc₁₂ hα hU hr))
  have hT1_ge : ((4 : ℝ) ^ k / 4) * (b ^ d) ^ 2 ≤ ((T ℝ d).eval (-1 - c₁ / (n : ℝ))) ^ 2 := by
    rw [eval_T_sq_eq_rivlinBase hx₁ d]
    have ha_nn : 0 ≤ a ^ d := by linarith [one_le_pow₀ (one_le_rivlinBase hx₁) (n := d)]
    have hinv_nn : 0 ≤ (a ^ d)⁻¹ := inv_nonneg.mpr ha_nn
    have hsq := (pow_le_pow_left₀ (by positivity) ha_ge 2).trans
      (pow_le_pow_left₀ ha_nn (by linarith : a ^ d ≤ a ^ d + (a ^ d)⁻¹) 2)
    have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [mul_pow, h4k] at hsq
    linarith
  have hcombine : (256 * (4 : ℝ) ^ k / 289) * ((289 / 1024 : ℝ) * (b ^ d) ^ 2) =
      ((4 : ℝ) ^ k / 4) * (b ^ d) ^ 2 := by ring
  nlinarith [show 0 ≤ 256 * (4 : ℝ) ^ k / 289 by positivity]

private lemma eval_scAppendixP1_ge_of_eval_half {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / 2) :
    (scAppendixP1 n).eval (1 / 2) ≤ (scAppendixP1 n).eval x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc1_pos : 0 < scAppendixC1 n := scAppendixC1_pos hn
  have hcoef_nn : 0 ≤ 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) := by positivity
  have hsq_x : ((1 / 2 : ℝ) - 2) ^ 2 ≤ (x - 2) ^ 2 := by nlinarith
  have harg_x : 2 / (n : ℝ) * (x - 2) - 1 ≤ 2 / (n : ℝ) * ((1 / 2 : ℝ) - 2) - 1 := by
    linarith [mul_le_mul_of_nonneg_left (show x - 2 ≤ (1 / 2 : ℝ) - 2 by linarith)
      (by positivity : (0 : ℝ) ≤ 2 / n)]
  have harg_half : 2 / (n : ℝ) * ((1 / 2 : ℝ) - 2) - 1 ≤ -1 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 / n)
      (by norm_num : ((1 / 2 : ℝ) - 2) ≤ 0)]
  have hT_mono := antitoneOn_eval_T_sq_Iic_neg_one (scAppendixDeg n)
    (Set.mem_Iic.mpr (harg_x.trans harg_half)) (Set.mem_Iic.mpr harg_half) harg_x
  rw [eval_scAppendixP1, eval_scAppendixP1, mul_assoc (1 / _), mul_assoc (1 / _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hsq_x hT_mono (sq_nonneg _) (sq_nonneg _)) hcoef_nn

private lemma eval_scAppendixP1_half_ge_four {n : ℕ} (hn : 9 ≤ n) :
    4 ≤ (scAppendixP1 n).eval (1 / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hU : Real.sqrt (2 * (n : ℝ) + 3) + Real.sqrt 3 ≤ (11 / 5 : ℝ) * Real.sqrt n := by
    simpa [show (8 / 5 : ℝ) + (9 / 5) / 3 = 11 / 5 by norm_num] using
      sqrt_two_mul_add_le_mul_sqrt hn (c := 3) (β₁ := 8 / 5) (β₂ := 9 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt3 : (12 / 7 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 7)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hratio := eval_T_sq_ratio_ge_of_rivlin hn (c₁ := 3) (c₂ := 2) (α := 11 / 5) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) hU (by linarith)
  have hden_pos := eval_T_neg_two_div_sub_one_sq_pos hn1 (scAppendixDeg n)
  rw [eval_scAppendixP1, two_mul_sq_mul_scAppendixC1 hn1,
    show 2 / (n : ℝ) * ((1 / 2 : ℝ) - 2) - 1 = -1 - 3 / (n : ℝ) by ring,
    show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring]
  rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring] at hden_pos
  norm_num at hratio
  rw [one_div, mul_assoc]
  exact (le_inv_mul_iff₀ hden_pos).mpr (by linarith)

private lemma scAppendixP1_le_on_Icc_two_nat {n : ℕ} (hn : 1 ≤ n) (hc1 : 1 ≤ scAppendixC1 n)
    {x : ℝ} (hx : x ∈ Set.Icc (2 : ℝ) n) :
    (scAppendixP1 n).eval x ≤ 1 / (2 * (n : ℝ) ^ 2) * (x - 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg : 2 / (n : ℝ) * (x - 2) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / n) (sub_nonneg.mpr hx.1)], ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (show x - 2 ≤ (n : ℝ) by linarith [hx.2])
      (by positivity : (0 : ℝ) ≤ 2 / n)
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hT_le := eval_T_sq_le_one_of_mem_Icc (scAppendixDeg n) harg
  have hcoef_le : 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) ≤ 1 / (2 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  rw [eval_scAppendixP1]
  calc
    1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) * (x - 2) ^ 2 *
        ((T ℝ (scAppendixDeg n)).eval (2 / (n : ℝ) * (x - 2) - 1)) ^ 2
        ≤ 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) * (x - 2) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hT_le (mul_nonneg (by positivity) (sq_nonneg _))
    _ ≤ 1 / (2 * (n : ℝ) ^ 2) * (x - 2) ^ 2 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)

private lemma scAppendixP1_le_on_Icc_one_two {n : ℕ} (hn : 1 ≤ n)
    (hTd : 10 ≤ ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2)
    {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    (scAppendixP1 n).eval x ≤ (-9 / 10 * (x - 1) + 1) * (x - 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc1_pos : 0 < scAppendixC1 n := scAppendixC1_pos hn
  let d := scAppendixDeg n
  let α : ℝ := 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n)
  let g : ℝ → ℝ := fun z ↦ α * ((T ℝ d).eval (2 / (n : ℝ) * (z - 2) - 1)) ^ 2
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hg1 : g 1 = 1 := by
    dsimp only [g, α, d]
    rw [two_mul_sq_mul_scAppendixC1 hn, show (1 : ℝ) - 2 = -1 by ring,
      show 2 / (n : ℝ) * -1 - 1 = -2 / (n : ℝ) - 1 by ring]
    exact one_div_mul_cancel (eval_T_neg_two_div_sub_one_sq_pos hn (scAppendixDeg n)).ne'
  have hg2 : g 2 ≤ 1 / 10 := by
    dsimp [g, α]
    rw [two_mul_sq_mul_scAppendixC1 hn, sub_self, mul_zero, zero_sub, T_eval_neg_one,
      Int.cast_negOnePow_natCast, ← pow_mul, mul_comm d 2, (even_two_mul d).neg_one_pow, mul_one]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hTd
  have hT_conv := (convexOn_eval_T_sq_Iic_neg_one d).2
    (Set.mem_Iic.mpr (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le] :
      2 / (n : ℝ) * ((1 : ℝ) - 2) - 1 ≤ -1))
    (Set.mem_Iic.mpr (by norm_num : 2 / (n : ℝ) * ((2 : ℝ) - 2) - 1 ≤ -1))
    (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1) (by ring)
  simp only [smul_eq_mul] at hT_conv
  rw [show (2 - x) * (2 / (n : ℝ) * ((1 : ℝ) - 2) - 1) +
      (x - 1) * (2 / (n : ℝ) * ((2 : ℝ) - 2) - 1) = 2 / (n : ℝ) * (x - 2) - 1 by ring] at hT_conv
  have hg_le : g x ≤ -9 / 10 * (x - 1) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hT_conv hα_nn
    have hexp : α * ((2 - x) * ((T ℝ d).eval (2 / (n : ℝ) * (1 - 2) - 1)) ^ 2 +
        (x - 1) * ((T ℝ d).eval (2 / (n : ℝ) * (2 - 2) - 1)) ^ 2) =
        (2 - x) * g 1 + (x - 1) * g 2 := by dsimp [g]; ring
    rw [hexp, hg1] at hmul; nlinarith [hx.1, hx.2]
  rw [eval_scAppendixP1, show 1 / (2 * (n : ℝ) ^ 2 * scAppendixC1 n) * (x - 2) ^ 2 *
      ((T ℝ d).eval (2 / (n : ℝ) * (x - 2) - 1)) ^ 2 = g x * (x - 2) ^ 2 by dsimp [g, α]; ring]
  exact mul_le_mul_of_nonneg_right hg_le (sq_nonneg _)

/-- Envelope properties of `scAppendixP1 n` for sufficiently large `n`:
1. `4 ≤ (scAppendixP1 n).eval x` for all `x ∈ [0, 1 / 2]`;
2. `(scAppendixP1 n).eval x ≤ (-9 / 10 * (x - 1) + 1) * (x - 2)^2` for all `x ∈ [1, 2]`;
3. `(scAppendixP1 n).eval x ≤ (1 / (2 * n^2)) * (x - 2)^2` for all `x ∈ [2, n]`. -/
theorem exists_scAppendixP1_properties :
    ∃ C : ℕ, ∀ n ≥ C,
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 4 ≤ (scAppendixP1 n).eval x) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2,
        (scAppendixP1 n).eval x ≤ (-9 / 10 * (x - 1) + 1) * (x - 2) ^ 2) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) n,
        (scAppendixP1 n).eval x ≤ 1 / (2 * (n : ℝ) ^ 2) * (x - 2) ^ 2) := by
  refine ⟨9, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  exact ⟨fun x hx ↦ (eval_scAppendixP1_half_ge_four hn).trans
      (eval_scAppendixP1_ge_of_eval_half hn1 hx.2),
    fun x hx ↦ scAppendixP1_le_on_Icc_one_two hn1 (ten_le_eval_T_sq_of_nine_le hn) hx,
    fun x hx ↦ scAppendixP1_le_on_Icc_two_nat hn1 (one_le_scAppendixC1_of_nine_le hn) hx⟩

private lemma convexOn_eval_scAppendixP2 {n : ℕ} (hn : 1 ≤ n) :
    ConvexOn ℝ (Set.Iic 3) (fun x : ℝ ↦ (scAppendixP2 n).eval x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_pos : 0 < scAppendixC2 n := scAppendixC2_pos hn
  have hα_nn : 0 ≤ 1 / (2 * (n : ℝ) * scAppendixC2 n) := by positivity
  refine ⟨convex_Iic 3, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hux : 2 / (n : ℝ) * (x - 3) - 1 ∈ Set.Iic (-1 : ℝ) := Set.mem_Iic.mpr <| by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 / n)
      (sub_nonpos.mpr (Set.mem_Iic.mp hx))]
  have huy : 2 / (n : ℝ) * (y - 3) - 1 ∈ Set.Iic (-1 : ℝ) := Set.mem_Iic.mpr <| by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 / n)
      (sub_nonpos.mpr (Set.mem_Iic.mp hy))]
  simp only [smul_eq_mul]
  have haff : 2 / (n : ℝ) * (a * x + b * y - 3) - 1 =
      a * (2 / (n : ℝ) * (x - 3) - 1) + b * (2 / (n : ℝ) * (y - 3) - 1) := by
    linear_combination (6 / (n : ℝ) + 1) * hab
  have hT := (convexOn_eval_T_sq_Iic_neg_one (scAppendixDeg n)).2 hux huy ha hb hab
  simp only [smul_eq_mul] at hT
  simp_rw [eval_scAppendixP2]; rw [haff]
  linarith [mul_le_mul_of_nonneg_left hT hα_nn]

private lemma eval_scAppendixP2_ge_of_eval_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ 1) :
    (scAppendixP2 n).eval 1 ≤ (scAppendixP2 n).eval x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_pos : 0 < scAppendixC2 n := scAppendixC2_pos hn
  have hcoef_nn : 0 ≤ 1 / (2 * (n : ℝ) * scAppendixC2 n) := by positivity
  have harg_x : 2 / (n : ℝ) * (x - 3) - 1 ≤ 2 / (n : ℝ) * ((1 : ℝ) - 3) - 1 := by
    linarith [mul_le_mul_of_nonneg_left (show x - 3 ≤ (1 : ℝ) - 3 by linarith)
      (by positivity : (0 : ℝ) ≤ 2 / n)]
  have harg_one : 2 / (n : ℝ) * ((1 : ℝ) - 3) - 1 ≤ -1 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 / n)
      (by norm_num : ((1 : ℝ) - 3) ≤ 0)]
  have hT_mono := antitoneOn_eval_T_sq_Iic_neg_one (scAppendixDeg n)
    (Set.mem_Iic.mpr (harg_x.trans harg_one)) (Set.mem_Iic.mpr harg_one) harg_x
  simp_rw [eval_scAppendixP2]
  exact mul_le_mul_of_nonneg_left hT_mono hcoef_nn

private lemma eval_scAppendixP2_one_ge_four {n : ℕ} (hn : 9 ≤ n) :
    4 ≤ (scAppendixP2 n).eval 1 := by
  have hn1 : 1 ≤ n := by omega
  have hU : Real.sqrt (2 * (n : ℝ) + 4) + Real.sqrt 4 ≤ (7 / 3 : ℝ) * Real.sqrt n := by
    simpa [show (5 / 3 : ℝ) + 2 / 3 = 7 / 3 by norm_num] using
      sqrt_two_mul_add_le_mul_sqrt hn (c := 4) (β₁ := 5 / 3) (β₂ := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hratio := eval_T_sq_ratio_ge_of_rivlin hn (c₁ := 4) (c₂ := 2) (α := 7 / 3) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) hU (by rw [hsqrt4]; linarith)
  have hden_pos := eval_T_neg_two_div_sub_one_sq_pos hn1 (scAppendixDeg n)
  rw [eval_scAppendixP2, two_mul_scAppendixC2 hn1,
    show 2 / (n : ℝ) * ((1 : ℝ) - 3) - 1 = -1 - 4 / (n : ℝ) by ring,
    show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring]
  rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring] at hden_pos
  norm_num at hratio
  rw [one_div]; exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)

private lemma scAppendixP2_le_on_Icc_three_nat {n : ℕ} (hn : 1 ≤ n) (hc1 : 1 ≤ scAppendixC1 n)
    {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) n) :
    (scAppendixP2 n).eval x ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2 : 1 ≤ scAppendixC2 n := one_le_scAppendixC2_of_one_le_C1 hn hc1
  have harg : 2 / (n : ℝ) * (x - 3) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / n) (sub_nonneg.mpr hx.1)], ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (show x - 3 ≤ (n : ℝ) by linarith [hx.2])
      (by positivity : (0 : ℝ) ≤ 2 / n)
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hT_le := eval_T_sq_le_one_of_mem_Icc (scAppendixDeg n) harg
  have hcoef_le : 1 / (2 * (n : ℝ) * scAppendixC2 n) ≤ 1 / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  rw [eval_scAppendixP2]
  exact (mul_le_mul_of_nonneg_left hT_le (by positivity)).trans (by simpa using hcoef_le)

private lemma scAppendixP2_le_on_Icc_two_three {n : ℕ} (hn : 1 ≤ n)
    (hTd : 10 ≤ ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2)
    {x : ℝ} (hx : x ∈ Set.Icc (2 : ℝ) 3) :
    (scAppendixP2 n).eval x ≤ -9 / 20 * (x - 2) + 1 / 2 := by
  have hp2 : (scAppendixP2 n).eval 2 = 1 / 2 := eval_two_scAppendixP2 hn
  have hp3 : (scAppendixP2 n).eval 3 ≤ 1 / 20 := by
    rw [eval_scAppendixP2, two_mul_scAppendixC2 hn, sub_self, mul_zero, zero_sub,
      T_eval_neg_one, Int.cast_negOnePow_natCast, ← pow_mul, mul_comm (scAppendixDeg n) 2,
      (even_two_mul (scAppendixDeg n)).neg_one_pow, mul_one]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hinterp := (convexOn_eval_scAppendixP2 hn).2
    (Set.mem_Iic.mpr (by norm_num : (2 : ℝ) ≤ 3)) (Set.mem_Iic.mpr le_rfl)
    (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1) (by ring)
  simp only [smul_eq_mul] at hinterp
  rw [show (3 - x) * 2 + (x - 2) * 3 = x by ring, hp2] at hinterp
  nlinarith [hx.1, hx.2]

private lemma eval_scAppendixP2_seven_thirds_le {n : ℕ} (hn : 9 ≤ n) :
    (scAppendixP2 n).eval (7 / 3) ≤ 1 / 6 := by
  have hn1 : 1 ≤ n := by omega
  have hU : Real.sqrt (2 * (n : ℝ) + 2) + Real.sqrt 2 ≤ 2 * Real.sqrt n := by
    simpa [show (3 / 2 : ℝ) + (3 / 2) / 3 = 2 by norm_num] using
      sqrt_two_mul_add_le_mul_sqrt hn (c := 2) (β₁ := 3 / 2) (β₂ := 3 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt43 : Real.sqrt (4 / 3 : ℝ) ≤ 29 / 25 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 25)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hratio := eval_T_sq_ratio_ge_of_rivlin hn (c₁ := 2) (c₂ := 4 / 3) (α := 2) (k := 1)
    le_rfl (by norm_num) (by norm_num) hU (by linarith)
  have hden_pos := eval_T_neg_two_div_sub_one_sq_pos hn1 (scAppendixDeg n)
  rw [eval_scAppendixP2, two_mul_scAppendixC2 hn1,
    show 2 / (n : ℝ) * ((7 / 3 : ℝ) - 3) - 1 = -1 - (4 / 3 : ℝ) / (n : ℝ) by ring,
    show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring]
  rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring] at hden_pos
  norm_num at hratio
  rw [one_div]; exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)

private lemma derivative_scAppendixP2_le_neg_one_of_secant {n : ℕ} (hn : 1 ≤ n)
    {y : ℝ} (hy_gt : 2 < y) (hy_le : y ≤ 3) (hpy : (scAppendixP2 n).eval y ≤ 1 / 2 - (y - 2))
    {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    (scAppendixP2 n).derivative.eval x ≤ -1 := by
  have hconv := convexOn_eval_scAppendixP2 hn
  have hslope := hconv.le_slope_of_hasDerivAt
    (Set.mem_Iic.mpr (by norm_num : (2 : ℝ) ≤ 3)) (Set.mem_Iic.mpr hy_le) hy_gt
    ((scAppendixP2 n).hasDerivAt 2)
  rw [slope_def_field, eval_two_scAppendixP2 hn] at hslope
  have hd2 : (scAppendixP2 n).derivative.eval 2 ≤ -1 :=
    hslope.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hle : deriv (fun z : ℝ ↦ (scAppendixP2 n).eval z) x ≤
      deriv (fun z : ℝ ↦ (scAppendixP2 n).eval z) 2 :=
    (hconv.monotoneOn_deriv fun z _ ↦ (scAppendixP2 n).differentiableAt)
      (Set.mem_Iic.mpr (hx.2.trans (by norm_num))) (Set.mem_Iic.mpr (by norm_num)) hx.2
  rw [Polynomial.deriv, Polynomial.deriv] at hle
  exact hle.trans hd2

/-- Envelope and derivative properties of `scAppendixP2 n` for sufficiently large `n`:
1. `4 ≤ (scAppendixP2 n).eval x` for all `x ∈ [0, 1]`;
2. `(scAppendixP2 n).eval 2 = 1 / 2`;
3. `(scAppendixP2 n).derivative.eval x ≤ -1` for all `x ∈ [1, 2]`;
4. `(scAppendixP2 n).eval x ≤ -9 / 20 * (x - 2) + 1 / 2` for all `x ∈ [2, 3]`;
5. `(scAppendixP2 n).eval x ≤ 1 / (2 * n)` for all `x ∈ [3, n]`. -/
theorem exists_scAppendixP2_properties :
    ∃ C : ℕ, ∀ n ≥ C,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 4 ≤ (scAppendixP2 n).eval x) ∧
      (scAppendixP2 n).eval 2 = 1 / 2 ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, (scAppendixP2 n).derivative.eval x ≤ -1) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, (scAppendixP2 n).eval x ≤ -9 / 20 * (x - 2) + 1 / 2) ∧
      (∀ x ∈ Set.Icc (3 : ℝ) n, (scAppendixP2 n).eval x ≤ 1 / (2 * (n : ℝ))) := by
  refine ⟨9, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  exact ⟨fun x hx ↦ (eval_scAppendixP2_one_ge_four hn).trans
      (eval_scAppendixP2_ge_of_eval_one hn1 hx.2),
    eval_two_scAppendixP2 hn1,
    fun x hx ↦ derivative_scAppendixP2_le_neg_one_of_secant hn1 (y := 7 / 3) (by norm_num)
      (by norm_num) (by linarith [eval_scAppendixP2_seven_thirds_le hn]) hx,
    fun x hx ↦ scAppendixP2_le_on_Icc_two_three hn1 (ten_le_eval_T_sq_of_nine_le hn) hx,
    fun x hx ↦ scAppendixP2_le_on_Icc_three_nat hn1 (one_le_scAppendixC1_of_nine_le hn) hx⟩

end EnvelopeProperties

/-! ### 4. Residual Nonnegativity on `[0, n]` and Direct Set Cover SoS Rank Bound -/

section DirectSetCoverBound

/-- The univariate residual polynomial `(X - 2) - p₁(X) * (X - 1) - p₂(X) * X * (X - 2)` whose
nonnegativity on `[0, n]` certifies the Set Cover optimal value `2`. -/
noncomputable def scAppendixResidualF (n : ℕ) : ℝ[X] :=
  (Polynomial.X - 2) - scAppendixP1 n * scUniH1 - scAppendixP2 n * scUniH2

theorem scAppendixResidualF_def (n : ℕ) :
    scAppendixResidualF n =
      (Polynomial.X - 2) - scAppendixP1 n * scUniH1 - scAppendixP2 n * scUniH2 := by
  rfl

@[simp, grind =]
theorem eval_scAppendixResidualF (n : ℕ) (x : ℝ) :
    (scAppendixResidualF n).eval x =
      (x - 2) - (scAppendixP1 n).eval x * (x - 1) -
        (scAppendixP2 n).eval x * (x * (x - 2)) := by
  simp [scAppendixResidualF_def]

/-- Sharpness witness at `n = 1` for the `2 ≤ n` guard in `scAppendixResidualF_nonneg`: at `n = 1`,
`scAppendixDeg 1 = 0` and `(scAppendixResidualF 1).eval 1 = -1 / 2 < 0`. -/
theorem scAppendixResidualF_neg_at_one :
    scAppendixDeg 1 = 0 ∧
      (scAppendixResidualF 1).eval 1 = -1 / 2 ∧
      ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (scAppendixResidualF 1).eval x := by
  have heval : (scAppendixResidualF 1).eval 1 = -1 / 2 := by
    have hp2 : (scAppendixP2 1).eval 1 = 1 / 2 := by
      rw [eval_scAppendixP2, two_mul_scAppendixC2 (le_rfl : 1 ≤ 1), scAppendixDeg_one]
      norm_num
    rw [eval_scAppendixResidualF, hp2]
    norm_num
  refine ⟨scAppendixDeg_one, heval, fun h ↦ ?_⟩
  have h1 := h 1 ⟨by norm_num, le_rfl⟩
  rw [heval] at h1
  norm_num at h1

private lemma eval_two_sub_ge_of_deriv_le_neg_one {P : ℝ[X]}
    (h2 : P.eval 2 = 1 / 2)
    (hderiv : ∀ x ∈ Set.Icc (1 : ℝ) 2, P.derivative.eval x ≤ -1)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 + a ≤ P.eval (2 - a) := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · simp [h2]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ P.eval y)
      (fun y : ℝ ↦ P.derivative.eval y) (by linarith : 2 - a < 2)
      (Polynomial.differentiable P).continuous.continuousOn (fun y _ ↦ P.hasDerivAt y)
    have hdc : P.derivative.eval c ≤ -1 := hderiv c ⟨by linarith [ha.2, hc.1], hc.2.le⟩
    rw [h2, show (2 : ℝ) - (2 - a) = a by ring, eq_div_iff ha_pos.ne'] at hslope
    nlinarith

private lemma scAppendixResidualF_nonneg_of_bounds {n : ℕ} (hn : 2 ≤ n)
    (hp1_half : 4 ≤ (scAppendixP1 n).eval (1 / 2))
    (hp2_one : 2 ≤ (scAppendixP2 n).eval 1)
    (hTd : 10 ≤ ((T ℝ (scAppendixDeg n)).eval (-2 / (n : ℝ) - 1)) ^ 2)
    (hc1 : 1 ≤ scAppendixC1 n)
    (hderiv : ∀ x ∈ Set.Icc (1 : ℝ) 2, (scAppendixP2 n).derivative.eval x ≤ -1) :
    ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), 0 ≤ (scAppendixResidualF n).eval x := by
  intro x hx
  have hn1 : 1 ≤ n := by omega
  have hp1_nn : 0 ≤ (scAppendixP1 n).eval x := (isUniBoundedSOS_scAppendixP1 hn1).eval_nonneg x
  have hp2_nn : 0 ≤ (scAppendixP2 n).eval x := (isUniBoundedSOS_scAppendixP2 hn1).eval_nonneg x
  rw [eval_scAppendixResidualF]
  rcases le_total x (1 / 2 : ℝ) with hx_half | hx_half
  · have hp1 := hp1_half.trans (eval_scAppendixP1_ge_of_eval_half hn1 hx_half)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith : x - 2 ≤ 0)]
  · rcases le_total x 1 with hx_one | hx_one
    · have hp2 := hp2_one.trans (eval_scAppendixP2_ge_of_eval_one hn1 hx_one)
      have hquad_nn : 0 ≤ x * (2 - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ 2 * x - 1)]
    · rcases le_total x 2 with hx_two | hx_two
      · let a : ℝ := 2 - x
        have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
        have hp1 := scAppendixP1_le_on_Icc_one_two hn1 hTd ⟨hx_one, hx_two⟩
        have hp2 := eval_two_sub_ge_of_deriv_le_neg_one (eval_two_scAppendixP2 hn1) hderiv ha
        rw [show 2 - a = x by dsimp [a]; ring] at hp2
        have hterm1 : (scAppendixP1 n).eval x * (x - 1) ≤
            (9 / 10 * a + 1 / 10) * a ^ 2 * (1 - a) := by
          rw [show (-9 / 10 * (x - 1) + 1) * (x - 2) ^ 2 = (9 / 10 * a + 1 / 10) * a ^ 2 by
            dsimp [a]; ring] at hp1
          rw [show x - 1 = 1 - a by dsimp [a]; ring]
          exact mul_le_mul_of_nonneg_right hp1 (by linarith [ha.2])
        have hterm2 : (1 / 2 + a) * (a * (2 - a)) ≤ (scAppendixP2 n).eval x * (x * (2 - x)) := by
          rw [show a * (2 - a) = x * (2 - x) by dsimp [a]; ring]
          exact mul_le_mul_of_nonneg_right hp2 (mul_nonneg (by linarith) (by linarith))
        have hpoly : -a - (9 / 10 * a + 1 / 10) * a ^ 2 * (1 - a) + (1 / 2 + a) * (a * (2 - a)) =
            a ^ 2 * (9 / 10 * (a - 1) ^ 2 + 1 / 2) := by ring
        have hpos_poly : 0 ≤ a ^ 2 * (9 / 10 * (a - 1) ^ 2 + 1 / 2) := by positivity
        have hrew : (x - 2) - (scAppendixP1 n).eval x * (x - 1) -
            (scAppendixP2 n).eval x * (x * (x - 2)) =
            -a - (scAppendixP1 n).eval x * (x - 1) +
              (scAppendixP2 n).eval x * (x * (2 - x)) := by dsimp [a]; ring
        linarith
      · rcases le_total x 3 with hx_three | hx_three
        · let a : ℝ := x - 2
          have ha0 : 0 ≤ a := by dsimp [a]; linarith
          have hp1' : (scAppendixP1 n).eval x ≤ 1 / 4 * a ^ 2 := by
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            have hcoef : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 4 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
            exact (scAppendixP1_le_on_Icc_two_nat hn1 hc1 ⟨hx_two, hx.2⟩).trans
              (by dsimp [a]; exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
          have hp2 := scAppendixP2_le_on_Icc_two_three hn1 hTd ⟨hx_two, hx_three⟩
          have hterm1 : (scAppendixP1 n).eval x * (x - 1) ≤ (1 / 4 * a ^ 2) * (1 + a) := by
            rw [show x - 1 = 1 + a by dsimp [a]; ring]
            exact mul_le_mul_of_nonneg_right hp1' (by linarith)
          have hterm2 : (scAppendixP2 n).eval x * (x * (x - 2)) ≤
              (-9 / 20 * a + 1 / 2) * ((2 + a) * a) := by
            rw [show x * (x - 2) = (2 + a) * a by dsimp [a]; ring]
            exact mul_le_mul_of_nonneg_right (by dsimp [a] at *; linarith) (by positivity)
          have hpoly : a - (1 / 4 * a ^ 2) * (1 + a) - (-9 / 20 * a + 1 / 2) * ((2 + a) * a) =
              a ^ 2 * (3 / 20 + 1 / 5 * a) := by ring
          have hpos_poly : 0 ≤ a ^ 2 * (3 / 20 + 1 / 5 * a) := by positivity
          linarith [show x - 2 = a from rfl]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hterm1 : (scAppendixP1 n).eval x * (x - 1) ≤
              1 / (2 * (n : ℝ) ^ 2) * (x - 2) ^ 2 * (x - 1) :=
            mul_le_mul_of_nonneg_right (scAppendixP1_le_on_Icc_two_nat hn1 hc1 ⟨hx_two, hx.2⟩)
              (by linarith)
          have hterm2 : (scAppendixP2 n).eval x * (x * (x - 2)) ≤
              1 / (2 * (n : ℝ)) * (x * (x - 2)) :=
            mul_le_mul_of_nonneg_right (scAppendixP2_le_on_Icc_three_nat hn1 hc1 ⟨hx_three, hx.2⟩)
              (mul_nonneg (by linarith) (by linarith))
          have hfac : (x - 2) - 1 / (2 * (n : ℝ) ^ 2) * (x - 2) ^ 2 * (x - 1) -
              1 / (2 * (n : ℝ)) * (x * (x - 2)) =
              (x - 2) / (2 * (n : ℝ) ^ 2) *
                (2 * (n : ℝ) ^ 2 - (x - 2) * (x - 1) - (n : ℝ) * x) := by
            field_simp [hn_pos.ne']
          have hquad_le : (x - 2) * (x - 1) ≤ ((n : ℝ) - 2) * ((n : ℝ) - 1) :=
            mul_le_mul (by linarith [hx.2]) (by linarith [hx.2]) (by linarith) (by linarith)
          have hnx_le : (n : ℝ) * x ≤ (n : ℝ) ^ 2 := by nlinarith [hx.2]
          have hnum_nn : 0 ≤ 2 * (n : ℝ) ^ 2 - (x - 2) * (x - 1) - (n : ℝ) * x := by nlinarith
          have hrhs_nn : 0 ≤ (x - 2) / (2 * (n : ℝ) ^ 2) *
              (2 * (n : ℝ) ^ 2 - (x - 2) * (x - 1) - (n : ℝ) * x) :=
            mul_nonneg (div_nonneg (by linarith) (by positivity)) hnum_nn
          linarith

private lemma eval_T_two (x : ℝ) : (T ℝ 2).eval x = 2 * x ^ 2 - 1 := by
  rw [show (2 : ℤ) = 0 + 2 by norm_num, T_add_two]; simp; ring

private lemma eval_T_three (x : ℝ) : (T ℝ 3).eval x = 4 * x ^ 3 - 3 * x := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, T_add_two]
  simp [show (1 : ℤ) + 1 = 2 by norm_num, eval_T_two]; ring

private lemma eval_T_four (x : ℝ) : (T ℝ 4).eval x = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, T_add_two]
  simp [show (2 : ℤ) + 1 = 3 by norm_num, eval_T_three, eval_T_two]; ring

private lemma eval_T_five (x : ℝ) : (T ℝ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  rw [show (5 : ℤ) = 3 + 2 by norm_num, T_add_two]
  simp [show (3 : ℤ) + 1 = 4 by norm_num, eval_T_four, eval_T_three]; ring

private lemma deg_ge_of_pow_four_thirds {n d₀ k : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (hpow : (4 / 3 : ℝ) ^ k < n)
    (hsq : ((d₀ - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) * ((k : ℝ) / 2) ^ 2) :
    d₀ ≤ scAppendixDeg n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have h' : (4 / 3 : ℝ)⁻¹ ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; norm_num at h ⊢; linarith
    exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 4 / 3) (Real.exp_pos _)).mp h'
  have hlog : (k : ℝ) / 4 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    calc
      Real.exp ((k : ℝ) / 4) = Real.exp ((k : ℝ) * (1 / 4 : ℝ)) := by ring_nf
      _ = (Real.exp (1 / 4 : ℝ)) ^ k := Real.exp_nat_mul _ k
      _ ≤ (4 / 3 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_q k
      _ < (n : ℝ) := hpow
  have hle : ((d₀ - 1 : ℕ) : ℝ) ≤ Real.sqrt n * ((k : ℝ) / 2) := by
    calc
      ((d₀ - 1 : ℕ) : ℝ) = Real.sqrt (((d₀ - 1 : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((n : ℝ) * ((k : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt n * ((k : ℝ) / 2) := by
          rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (by positivity)]
  have hlt : ((d₀ - 1 : ℕ) : ℝ) < 2 * Real.sqrt n * Real.log n :=
    hle.trans_lt (by nlinarith)
  have hceil : d₀ - 1 < scAppendixDeg n := by rw [scAppendixDeg_def]; exact Nat.lt_ceil.mpr hlt
  omega

private lemma scAppendixResidualF_nonneg_of_deg_ge {n d₀ k : ℕ} (hn : 2 ≤ n) (hd₀ : 1 ≤ d₀)
    (hpow : (4 / 3 : ℝ) ^ k < n)
    (hsq : ((d₀ - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) * ((k : ℝ) / 2) ^ 2)
    (hTd_d0 : max 10 (2 * (n : ℝ) ^ 2) ≤ ((T ℝ d₀).eval (-1 - 2 / (n : ℝ))) ^ 2)
    (hp1_d0 : 16 * ((T ℝ d₀).eval (-1 - 2 / (n : ℝ))) ^ 2 ≤
      9 * ((T ℝ d₀).eval (-1 - 3 / (n : ℝ))) ^ 2)
    (hp2_d0 : 4 * ((T ℝ d₀).eval (-1 - 2 / (n : ℝ))) ^ 2 ≤
      ((T ℝ d₀).eval (-1 - 4 / (n : ℝ))) ^ 2)
    (hsec_d0 : 5 * ((T ℝ d₀).eval (-1 - 9 / (5 * (n : ℝ)))) ^ 2 ≤
      4 * ((T ℝ d₀).eval (-1 - 2 / (n : ℝ))) ^ 2) :
    ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), 0 ≤ (scAppendixResidualF n).eval x := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hdeg : d₀ ≤ scAppendixDeg n := deg_ge_of_pow_four_thirds hn1 hd₀ hpow hsq
  set d := scAppendixDeg n
  have hx2 : -1 - 2 / (n : ℝ) ≤ -1 := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le]
  have hx95 : -1 - 9 / (5 * (n : ℝ)) ≤ -1 := by
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 9) (by positivity : (0 : ℝ) ≤ 5 * n)]
  have hden_pos : 0 < ((T ℝ d).eval (-1 - 2 / (n : ℝ))) ^ 2 :=
    zero_lt_one.trans_le (one_le_eval_T_sq_of_le_neg_one hx2 d)
  have hTd_ge := hTd_d0.trans (eval_T_sq_mono_deg hx2 hdeg)
  have hTd : 10 ≤ ((T ℝ d).eval (-2 / (n : ℝ) - 1)) ^ 2 := by
    rw [show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring]
    exact (le_max_left _ _).trans hTd_ge
  have hc1 : 1 ≤ scAppendixC1 n := by
    rw [scAppendixC1_def, show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring, one_div]
    exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith [(le_max_right _ _).trans hTd_ge])
  have hp1_half : 4 ≤ (scAppendixP1 n).eval (1 / 2) := by
    have hmul := mul_eval_T_sq_le_of_deg_le
      (by linarith [div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hn_pos.le])
      hx2 (by norm_num) hdeg hp1_d0
    rw [eval_scAppendixP1, two_mul_sq_mul_scAppendixC1 hn1,
      show 2 / (n : ℝ) * ((1 / 2 : ℝ) - 2) - 1 = -1 - 3 / (n : ℝ) by ring,
      show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring, one_div, mul_assoc]
    exact (le_inv_mul_iff₀ hden_pos).mpr (by linarith)
  have hp2_one : 2 ≤ (scAppendixP2 n).eval 1 := by
    have hmul := mul_eval_T_sq_le_of_deg_le (x₁ := -1 - 4 / (n : ℝ)) (c₁ := 4) (c₂ := 1)
      (by linarith [div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hn_pos.le])
      hx2 zero_lt_one hdeg (by linarith)
    rw [eval_scAppendixP2, two_mul_scAppendixC2 hn1,
      show 2 / (n : ℝ) * ((1 : ℝ) - 3) - 1 = -1 - 4 / (n : ℝ) by ring,
      show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring, one_div]
    exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
  have hp2_sec : (scAppendixP2 n).eval (21 / 10) ≤ 2 / 5 := by
    have harg : -1 - 2 / (n : ℝ) ≤ -1 - 9 / (5 * (n : ℝ)) := by
      have : 9 / (5 * (n : ℝ)) ≤ 2 / (n : ℝ) := (div_le_div_iff₀ (by positivity) hn_pos).mpr
        (by linarith)
      linarith
    have hmul := mul_eval_T_sq_le_of_deg_le harg hx95 (by norm_num) hdeg hsec_d0
    rw [eval_scAppendixP2, two_mul_scAppendixC2 hn1,
      show 2 / (n : ℝ) * ((21 / 10 : ℝ) - 3) - 1 = -1 - 9 / (5 * (n : ℝ)) by ring,
      show -2 / (n : ℝ) - 1 = -1 - 2 / (n : ℝ) by ring, one_div]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
  exact scAppendixResidualF_nonneg_of_bounds hn hp1_half hp2_one hTd hc1
    (fun x hx ↦ derivative_scAppendixP2_le_neg_one_of_secant hn1 (y := 21 / 10)
      (by norm_num) (by norm_num) (by linarith) hx)

/-- Sharp residual nonnegativity: for every `2 ≤ n`, `scAppendixResidualF n` is nonnegative across
the entire interval `[0, n]`. -/
theorem scAppendixResidualF_nonneg {n : ℕ} (hn : 2 ≤ n) :
    ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), 0 ≤ (scAppendixResidualF n).eval x := by
  rcases le_or_gt 9 n with hn9 | hlt
  · have hn1 : 1 ≤ n := by omega
    exact scAppendixResidualF_nonneg_of_bounds hn (eval_scAppendixP1_half_ge_four hn9)
      (by linarith [eval_scAppendixP2_one_ge_four hn9]) (ten_le_eval_T_sq_of_nine_le hn9)
      (one_le_scAppendixC1_of_nine_le hn9)
      (fun x hx ↦ derivative_scAppendixP2_le_neg_one_of_secant hn1 (y := 7 / 3)
        (by norm_num) (by norm_num) (by linarith [eval_scAppendixP2_seven_thirds_le hn9]) hx)
  · interval_cases n
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 2) (k := 2) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_two]) (by norm_num [eval_T_two])
        (by norm_num [eval_T_two]) (by norm_num [eval_T_two])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 3) (k := 3) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_three]) (by norm_num [eval_T_three])
        (by norm_num [eval_T_three]) (by norm_num [eval_T_three])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 3) (k := 3) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_three]) (by norm_num [eval_T_three])
        (by norm_num [eval_T_three]) (by norm_num [eval_T_three])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 4) (k := 3) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_four]) (by norm_num [eval_T_four])
        (by norm_num [eval_T_four]) (by norm_num [eval_T_four])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 4) (k := 3) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_four]) (by norm_num [eval_T_four])
        (by norm_num [eval_T_four]) (by norm_num [eval_T_four])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 5) (k := 6) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_five]) (by norm_num [eval_T_five])
        (by norm_num [eval_T_five]) (by norm_num [eval_T_five])
    · exact scAppendixResidualF_nonneg_of_deg_ge (d₀ := 5) (k := 6) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num [eval_T_five]) (by norm_num [eval_T_five])
        (by norm_num [eval_T_five]) (by norm_num [eval_T_five])

/-- For sufficiently large `n` (in fact all `2 ≤ n`), `scAppendixResidualF n` is nonnegative across
the entire interval `[0, n]`. -/
theorem exists_scAppendixResidualF_nonneg :
    ∃ C : ℕ, ∀ n ≥ C, ∀ x ∈ Set.Icc (0 : ℝ) n, 0 ≤ (scAppendixResidualF n).eval x :=
  ⟨2, fun _ hn ↦ scAppendixResidualF_nonneg hn⟩

private lemma natDegree_scAppendixResidualF_le {n : ℕ} (hn : 1 ≤ n) :
    (scAppendixResidualF n).natDegree ≤ 2 * (scAppendixDeg n + 1) + 2 := by
  let d := scAppendixDeg n
  have hd_p1 : (scAppendixP1 n).natDegree ≤ 2 * (d + 1) :=
    (isUniBoundedSOS_scAppendixP1 hn).natDegree_le
  have hd_p2 : (scAppendixP2 n).natDegree ≤ 2 * d :=
    (isUniBoundedSOS_scAppendixP2 hn).natDegree_le
  have hd_lin : (Polynomial.X - (2 : ℝ[X])).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hd_h1 : scUniH1.natDegree ≤ 1 := by
    rw [scUniH1_def]; exact (natDegree_sub_le _ _).trans (by simp)
  have hd_h2 : scUniH2.natDegree ≤ 2 := by
    rw [scUniH2_def]; refine natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X]; omega
  have hd_m1 : (scAppendixP1 n * scUniH1).natDegree ≤ 2 * (d + 1) + 2 :=
    natDegree_mul_le.trans (by omega)
  have hd_m2 : (scAppendixP2 n * scUniH2).natDegree ≤ 2 * (d + 1) + 2 :=
    natDegree_mul_le.trans (by omega)
  rw [scAppendixResidualF_def]
  exact (natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) hd_m1)) hd_m2)

private lemma scAppendix_sosRank_le {σ : Type*} [Fintype σ] (hcard : 2 ≤ Fintype.card σ) :
    sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ scAppendixDeg (Fintype.card σ) + 1 := by
  let n := Fintype.card σ
  have hn1 : 1 ≤ n := by omega
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  let d := scAppendixDeg n
  refine sosRank_le_of_isExactSoS ((isExactSoS_sc_iff hcard (d + 1)).mpr ?_)
  let w := hammingWeightPoly σ
  have h0 : IsConstrainedHypercubeSOS (scConstraints σ) (d + 1)
      (Polynomial.aeval w (scAppendixResidualF n)) :=
    isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (scConstraints σ)
      (isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg
        (natDegree_scAppendixResidualF_le hn1) (scAppendixResidualF_nonneg hcard))
  have h1 : IsConstrainedHypercubeSOS (scConstraints σ) (d + 1)
      (scPolyH1 σ * Polynomial.aeval w (scAppendixP1 n)) := by
    dsimp only [d, w]
    simpa only [Nat.zero_add] using
      (isConstrainedHypercubeSOS_scPolyH1 (σ := σ)).mul_isBoundedDegreeSOS
        (aeval_hammingWeightPoly_isBoundedDegreeSOS (isUniBoundedSOS_scAppendixP1 hn1))
  have h2 : IsConstrainedHypercubeSOS (scConstraints σ) (d + 1)
      (scPolyH2 σ * Polynomial.aeval w (scAppendixP2 n)) := by
    dsimp only [d, w]
    rw [Nat.add_comm (scAppendixDeg n) 1]
    exact (isConstrainedHypercubeSOS_scPolyH2 σ).mul_isBoundedDegreeSOS
      (aeval_hammingWeightPoly_isBoundedDegreeSOS (isUniBoundedSOS_scAppendixP2 hn1))
  have hid : w - 2 =
      Polynomial.aeval w (scAppendixResidualF n) +
        scPolyH1 σ * Polynomial.aeval w (scAppendixP1 n) +
        scPolyH2 σ * Polynomial.aeval w (scAppendixP2 n) := by
    rw [scAppendixResidualF_def]
    simp only [w, map_sub, map_mul, Polynomial.aeval_X, map_ofNat, aeval_scUniH1, aeval_scUniH2]
    ring
  exact hid ▸ (h0.add h1).add h2

/-- Direct quantitative Set Cover SoS rank bound: there exists `C : ℕ` (in fact `C = 2`) such that
for every finite variable index type `σ` with `max 2 C ≤ |σ|`,
`sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ scAppendixDeg |σ| + 1`. -/
theorem exists_scAppendix_sosRank_le :
    ∃ C : ℕ, ∀ (σ : Type*) [Fintype σ], max 2 C ≤ Fintype.card σ →
      sosRank (scConstraints σ) (hammingWeightPoly σ) ≤
        scAppendixDeg (Fintype.card σ) + 1 :=
  ⟨2, fun _ _ h ↦ scAppendix_sosRank_le ((le_max_left 2 2).trans h)⟩

/-- **Direct Set Cover SoS rank upper bound**: there exists an absolute constant `C_sc > 0` such
that for every finite variable index type `σ` with `2 ≤ |σ|`,
`sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ C_sc * √|σ| * log |σ|`. -/
theorem sc_sosRank_le_bigO_direct :
    ∃ C_sc > 0, ∀ (σ : Type*) [Fintype σ], 2 ≤ Fintype.card σ →
      (sosRank (scConstraints σ) (hammingWeightPoly σ) : ℝ) ≤
        C_sc * Real.sqrt (Fintype.card σ) * Real.log (Fintype.card σ) := by
  refine ⟨6, by norm_num, fun σ _ hcard ↦ ?_⟩
  let n := Fintype.card σ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hcard
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (exp_half_le_two.trans hn2)
  have hprod_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt n * Real.log n := by nlinarith
  have hrank_real : (sosRank (scConstraints σ) (hammingWeightPoly σ) : ℝ) ≤
      (scAppendixDeg n : ℝ) + 1 := by exact_mod_cast scAppendix_sosRank_le hcard
  have hceil_lt : (scAppendixDeg n : ℝ) < 2 * Real.sqrt n * Real.log n + 1 := by
    rw [scAppendixDeg_def]; exact Nat.ceil_lt_add_one (by linarith)
  linarith

/-- Concrete `Fin 2` witness activating `isConstrainedHypercubeSOS_scPolyH1`,
`isConstrainedHypercubeSOS_scPolyH2`, and `eval_one_scAppendixP1` / `eval_two_scAppendixP2`. -/
theorem scAppendix_fin_two_witness :
    IsConstrainedHypercubeSOS (scConstraints (Fin 2)) 0 (scPolyH1 (Fin 2)) ∧
      IsConstrainedHypercubeSOS (scConstraints (Fin 2)) 1 (scPolyH2 (Fin 2)) ∧
      (scAppendixP1 2).eval 1 = 1 ∧
      (scAppendixP2 2).eval 2 = 1 / 2 :=
  ⟨isConstrainedHypercubeSOS_scPolyH1,
    isConstrainedHypercubeSOS_scPolyH2 (Fin 2),
    eval_one_scAppendixP1 (by omega),
    eval_two_scAppendixP2 (by omega)⟩

end DirectSetCoverBound

end Papers.arxiv_2107_04100
