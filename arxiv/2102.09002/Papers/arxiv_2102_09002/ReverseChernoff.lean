module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.TailInequalities

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Reverse and Inverse Chernoff Bounds

Formalizes Lemma 3 (`\label{lem:reverse-chernoff}`, Ash 1990 Lemma 4.7.2) and Corollary 4
(`\label{cor:inverse}`) of Section 2.1 of Ioannis Caragiannis, George Christodoulou, and
Nicos Protopapas, *Impartial selection with prior information* (`arXiv:2102.09002`), including
compiling counterexamples to the unguarded literal statements and sharp repaired theorems proved
unconditionally under standard Lean axioms via Mathlib's `Stirling` module.

## Main results

- `binomial_singleton_ge_ash`, `reverse_chernoff` (`\label{lem:reverse-chernoff}`): Ash's reverse
  Chernoff bound for integer thresholds `k = n (p + δ) ∈ {1, ..., n - 1}`.
- `reverse_chernoff_counterexample`: counterexample showing the literal non-integer statement fails.
- `inverse_chernoff_counterexample`: counterexample showing Corollary 4 fails at `n = 1, δ = 0`.
- `inverse_chernoff_of_nat`: Corollary 4 for all `n ≥ 2` when `n (1/2 + δ)` is an integer.
- `inverse_chernoff` (`\label{cor:inverse}`): sharp repaired Corollary 4 holding for all `n ≥ 8`
  and all real `δ ∈ [0, 1/10]`.
- `inverse_chernoff_sharp_large`: refined exponent `-5/2 · δ² n` for `n ≥ 100` and `δ ∈ [0, 1/20]`.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval Filter
open scoped ENNReal NNReal ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2102_09002

/-! ### Robbins' Stirling bound and Lemma 3 (`\label{lem:reverse-chernoff}`) -/

/-- Robbins' upper Stirling bound derived from Mathlib's `Stirling.log_stirlingSeq_sdiff_le`:
for every `n ≥ 1`, `log (stirlingSeq n) ≤ log √π + 1 / (12 n)`. -/
private theorem log_stirlingSeq_le_robbins {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)) := by
  have htel : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hpos : (0 : ℝ) < (n + m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hpos1 : (0 : ℝ) < ((n + m : ℕ) : ℝ) + 1 := by linarith
      have halg : (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * (((n + m : ℕ) : ℝ) + 1)) := by
        field_simp [ne_of_gt hpos, ne_of_gt hpos1]
        ring
      have hcast : ((n + (m + 1) : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hidx : n + (m + 1) = (n + m) + 1 := by omega
      rw [hidx]
      linarith
  have htend_lhs : Tendsto (fun m : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      have := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
      simpa [Function.comp_def, add_comm] using this
    exact tendsto_const_nhds.sub (h1.log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)))
  have htend_rhs : Tendsto (fun m : ℕ ↦ 1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)))
      atTop (𝓝 (1 / (12 * (n : ℝ)) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hnat : Tendsto (fun m : ℕ ↦ 12 * ((n + m : ℕ) : ℝ)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) ?_
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat n)
      simpa [Function.comp_def, add_comm] using h
    exact tendsto_const_nhds.div_atTop hnat
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall htel)
  linarith

/-- Robbins' factorial upper bound for `n ≥ 1`:
`n! ≤ √(2 π n) (n / e)^n exp(1 / (12 n))`. -/
private theorem factorial_le_stirling_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hlog := log_stirlingSeq_le_robbins hn
  have hpos_seq : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hseq_le : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    rw [← Real.exp_log hpos_seq, ← Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hdef : Stirling.stirlingSeq n =
      (n.factorial : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := rfl
  rw [hdef, div_le_iff₀ hden_pos] at hseq_le
  refine hseq_le.trans_eq ?_
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1; ring
  rw [hsqrt]; ring

/-- Numerical constant bound: `√(2 π) * exp(1/9) ≤ √8`. -/
private theorem sqrt_two_pi_mul_exp_one_ninth_le :
    Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) ≤ Real.sqrt 8 := by
  have hexp9 : Real.exp (1 / 9 : ℝ) ≤ (1.118 : ℝ) := by
    have hpow : (Real.exp (1 / 9 : ℝ)) ^ 9 ≤ (1.118 : ℝ) ^ 9 := by
      rw [← Real.exp_nat_mul]
      have h1 : (9 : ℕ) * (1 / 9 : ℝ) = 1 := by norm_num
      rw [h1]
      have he := Real.exp_one_lt_d9
      norm_num at he ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) (by norm_num) hpow
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ)) ^ 2 ≤ (Real.sqrt 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    have hexp_sq : (Real.exp (1 / 9 : ℝ)) ^ 2 ≤ (1.118 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp9 2
    nlinarith [Real.pi_pos]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 8)

/-- Core combinatorial inequality underlying Ash (1990) Lemma 4.7.2:
for all `n ≥ 2` and `1 ≤ k < n`, with `q = k / n`,
`choose(n, k) q^k (1 - q)^(n - k) ≥ 1 / √(8 n q (1 - q))`. -/
private theorem choose_mul_self_pow_ge_ash {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1q : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub (le_of_lt hkn)]
    field_simp [ne_of_gt hn_pos]
  by_cases hn4 : n < 4
  · interval_cases n
    · interval_cases k
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · interval_cases k
      · have hsq : (1 / Real.sqrt (8 * (3 : ℝ) * (1 / 3) * (1 - 1 / 3))) ^ 2 ≤
            ((3 : ℝ) * (1 / 3) ^ 1 * (1 - 1 / 3) ^ 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        simpa [Nat.choose] using le_of_sq_le_sq hsq (by norm_num)
      · have hsq : (1 / Real.sqrt (8 * (3 : ℝ) * (2 / 3) * (1 - 2 / 3))) ^ 2 ≤
            ((3 : ℝ) * (2 / 3) ^ 2 * (1 - 2 / 3) ^ 1) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        simpa [Nat.choose] using le_of_sq_le_sq hsq (by norm_num)
  push Not at hn4
  have hinv_sum : 1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 9 := by
    by_cases hcase : 3 ≤ k
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hcase
      have hnk1 : (1 : ℝ) ≤ (n - k : ℕ) := by exact_mod_cast (show 1 ≤ n - k by omega)
      have h1 : 1 / (12 * (k : ℝ)) ≤ 1 / 36 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · by_cases hcase2 : 3 ≤ n - k
      · have hnk3 : (3 : ℝ) ≤ (n - k : ℕ) := by exact_mod_cast hcase2
        have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have h1 : 1 / (12 * (k : ℝ)) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 36 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · have hk2 : k = 2 := by omega
        have hn4' : n = 4 := by omega
        subst hk2; subst hn4'
        norm_num
  have h_n := Stirling.le_factorial_stirling n
  have h_k := factorial_le_stirling_robbins hk1
  have h_nk := factorial_le_stirling_robbins (show 1 ≤ n - k by omega)
  have hchoose : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
  have hden_pos : 0 < (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by positivity
  have hchoose_ge :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ)))) *
         (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
            Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) ≤ (n.choose k : ℝ) := by
    rw [hchoose]
    refine div_le_div₀ (by positivity) h_n hden_pos
      (mul_le_mul h_k h_nk (by positivity) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hchoose_ge
    (show 0 ≤ ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) by rw [h1q]; positivity)
  have hsimp :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ)))) *
         (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
            Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) *
        (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) =
      1 / (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ))) *
        Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    rw [h1q, Real.exp_add]
    have hpow_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hkn)]
    have hsq1 : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have hsq2 : Real.sqrt (2 * Real.pi * k) = Real.sqrt (2 * Real.pi) * Real.sqrt k :=
      Real.sqrt_mul (by positivity) k
    have hsq3 : Real.sqrt (2 * Real.pi * (n - k : ℕ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (n - k : ℕ) :=
      Real.sqrt_mul (by positivity) _
    have hsq4 : Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) =
        Real.sqrt k * Real.sqrt (n - k : ℕ) / Real.sqrt n := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hk_pos.le]
    rw [hpow_n, hsq1, hsq2, hsq3, hsq4]
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hne2 : Real.sqrt k ≠ 0 := by positivity
    have hne3 : Real.sqrt (n - k : ℕ) ≠ 0 := by positivity
    have hne4 : Real.sqrt n ≠ 0 := by positivity
    have hne5 : (((k : ℝ) / Real.exp 1) ^ k) ≠ 0 := by positivity
    have hne6 : ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) ≠ 0 := by positivity
    have hne7 : Real.exp (1 / (12 * (k : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    have hne8 : Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    have hpow_k' : ((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / n) ^ k = ((k : ℝ) / Real.exp 1) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [ne_of_gt hn_pos]
    have hpow_nk' : ((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / n) ^ (n - k) =
        (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← mul_pow]; congr 1; field_simp [ne_of_gt hn_pos]
    calc (Real.sqrt (2 * Real.pi) * Real.sqrt n *
            (((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k))) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k *
              Real.exp (1 / (12 * (k : ℝ))) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (n - k : ℕ) *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) *
          (((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) / n) ^ (n - k))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt n *
            (((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / n) ^ k) *
            (((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / n) ^ (n - k))) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k *
              Real.exp (1 / (12 * (k : ℝ))) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (n - k : ℕ) *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) := by ring
      _ = 1 / (Real.sqrt (2 * Real.pi) *
            (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) *
            (Real.sqrt k * Real.sqrt (n - k : ℕ) / Real.sqrt n)) := by
          rw [hpow_k', hpow_nk']
          field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8]
  have hden_le :
      Real.sqrt (2 * Real.pi) *
          Real.exp (1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ))) *
          Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) := by
    have hrew : 8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n) =
        8 * ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      rw [h1q]; field_simp [ne_of_gt hn_pos]
    conv_rhs => rw [hrew, Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt (2 * Real.pi) *
            Real.exp (1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ)))
        ≤ Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hinv_sum) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 8 := sqrt_two_pi_mul_exp_one_ninth_le
  have hstep1 :
      1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) ≤
        1 / (Real.sqrt (2 * Real.pi) *
          Real.exp (1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ))) *
          Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  rw [hsimp] at hmul
  calc 1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n))
      ≤ (n.choose k : ℝ) * (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) :=
        hstep1.trans hmul
    _ = (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by ring

/-- Pointwise Ash (1990) Lemma 4.7.2 lower bound on `Pr[Bin(n, p) = k]` for `1 ≤ k < n`. -/
theorem binomial_singleton_ge_ash {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (p : I) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n))) *
        (((p : ℝ) / ((k : ℝ) / n)) ^ ((k : ℝ) / n) *
          ((1 - (p : ℝ)) / (1 - (k : ℝ) / n)) ^ (1 - (k : ℝ) / n)) ^ n ≤
      Bin(n, p).real {k} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < (k : ℝ) / n := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have h1q0 : 0 < 1 - (k : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hkn
  by_cases hp0 : (p : ℝ) = 0
  · rw [hp0, zero_div, Real.zero_rpow (ne_of_gt hq0), zero_mul, zero_pow (by omega), mul_zero]
    exact measureReal_nonneg
  by_cases hp1 : (p : ℝ) = 1
  · rw [hp1, sub_self, zero_div, Real.zero_rpow (ne_of_gt h1q0), mul_zero, zero_pow (by omega),
      mul_zero]
    exact measureReal_nonneg
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
  have hpow :
      (((p : ℝ) / ((k : ℝ) / n)) ^ ((k : ℝ) / n) *
          ((1 - (p : ℝ)) / (1 - (k : ℝ) / n)) ^ (1 - (k : ℝ) / n)) ^ n =
        ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) /
          (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h1 : (k : ℝ) / n * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    have h2 : (1 - (k : ℝ) / n) * (n : ℝ) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hkn)]
      field_simp [ne_of_gt hn_pos]
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast,
      div_pow (p : ℝ) ((k : ℝ) / n) k, div_pow (1 - (p : ℝ)) (1 - (k : ℝ) / n) (n - k),
      div_mul_div_comm]
  rw [hpow, binomial_real_singleton]
  have hash := choose_mul_self_pow_ge_ash hk1 hkn
  have hmul := mul_le_mul_of_nonneg_right hash
    (show 0 ≤ ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) /
      (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) by positivity)
  refine hmul.trans_eq ?_
  have hne1 : ((k : ℝ) / n) ^ k ≠ 0 := by positivity
  have hne2 : (1 - (k : ℝ) / n) ^ (n - k) ≠ 0 := by positivity
  calc (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) *
        ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) /
          (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)))
      = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
        ((((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) /
          (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k))) := by ring
    _ = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
        rw [div_self (mul_ne_zero hne1 hne2), mul_one]

/-- **Lemma 3 (`\label{lem:reverse-chernoff}`, repaired per Ash 1990 Lemma 4.7.2)**:
For `B ~ Bin(n, p)` and `δ ∈ [0, 1 - p)` such that `n (p + δ)` is an integer `k ∈ {1, ..., n - 1}`,
`Pr[B ≥ n(p + δ)] ≥ (1 / √(8 n (p+δ) (1-p-δ))) ((p/(p+δ))^{p+δ} ((1-p)/(1-p-δ))^{1-p-δ})^n`. -/
theorem reverse_chernoff (n : ℕ) (p : I) {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1 - (p : ℝ))
    (hint : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ (k : ℝ) = (n : ℝ) * ((p : ℝ) + δ)) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((p : ℝ) + δ) * (1 - (p : ℝ) - δ))) *
        (((p : ℝ) / ((p : ℝ) + δ)) ^ ((p : ℝ) + δ) *
          ((1 - (p : ℝ)) / (1 - (p : ℝ) - δ)) ^ (1 - (p : ℝ) - δ)) ^ n ≤
      Bin(n, p).real {m | (n : ℝ) * ((p : ℝ) + δ) ≤ (m : ℝ)} := by
  rcases hint with ⟨k, hk1, hkn, hk_eq⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq_eq : (p : ℝ) + δ = (k : ℝ) / n := by
    rw [eq_div_iff (ne_of_gt hn_pos), mul_comm]; exact hk_eq.symm
  have h1q_eq : 1 - (p : ℝ) - δ = 1 - (k : ℝ) / n := by linarith
  rw [hq_eq, h1q_eq]
  have hsing := binomial_singleton_ge_ash hk1 hkn p
  have hmono : Bin(n, p).real {k} ≤ Bin(n, p).real {m | (n : ℝ) * ((k : ℝ) / n) ≤ (m : ℝ)} := by
    refine measureReal_mono fun m hm ↦ ?_
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    simp only [Set.mem_ofPred_eq, mul_div_cancel₀ _ (ne_of_gt hn_pos), le_refl]
  exact hsing.trans hmono

/-- Counterexample showing that the literal statement of Lemma 3 (`\label{lem:reverse-chernoff}`)
in `main.tex:532-537` fails when `n (p + δ)` is not an integer (at `n = 1, p = 1/2, δ = 0`,
where `LHS = 1/2 < 1/√2 = RHS`). -/
theorem reverse_chernoff_counterexample :
    ∃ (n : ℕ) (p : I) (δ : ℝ),
      0 ≤ δ ∧ δ < 1 - (p : ℝ) ∧
      Bin(n, p).real {m | (n : ℝ) * ((p : ℝ) + δ) ≤ (m : ℝ)} <
        (1 / Real.sqrt (8 * (n : ℝ) * ((p : ℝ) + δ) * (1 - (p : ℝ) - δ))) *
          (((p : ℝ) / ((p : ℝ) + δ)) ^ ((p : ℝ) + δ) *
            ((1 - (p : ℝ)) / (1 - (p : ℝ) - δ)) ^ (1 - (p : ℝ) - δ)) ^ n := by
  refine ⟨1, halfI, 0, le_rfl, by norm_num, ?_⟩
  classical
  have hlhs : Bin(1, halfI).real {m | ((1 : ℕ) : ℝ) * ((halfI : ℝ) + 0) ≤ (m : ℝ)} = 1 / 2 := by
    rw [binomial_real_setOf_eq_sum]
    have hf :
        (Finset.Iic (1 : ℕ)).filter (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * ((halfI : ℝ) + 0) ≤ (m : ℝ)) =
          {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, coe_halfI]
      constructor
      · intro ⟨hm1, hm2⟩
        interval_cases m
        · norm_num at hm2
        · rfl
      · rintro rfl; norm_num
    rw [hf, Finset.sum_singleton]
    norm_num
  rw [hlhs]
  have hrhs :
      (1 / Real.sqrt (8 * ((1 : ℕ) : ℝ) * ((halfI : ℝ) + 0) * (1 - (halfI : ℝ) - 0))) *
        (((halfI : ℝ) / ((halfI : ℝ) + 0)) ^ ((halfI : ℝ) + 0) *
          ((1 - (halfI : ℝ)) / (1 - (halfI : ℝ) - 0)) ^ (1 - (halfI : ℝ) - 0)) ^ 1 =
      1 / Real.sqrt 2 := by
    simp only [coe_halfI, Nat.cast_one]
    norm_num
  rw [hrhs]
  have hsqrt : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
  linarith

/-! ### Corollary 4: Inverse Chernoff bound (`\label{cor:inverse}`) -/

/-- Counterexample showing that the literal statement of Corollary 4 (`\label{cor:inverse}`) in
`main.tex:539-544` fails for `n = 1, δ = 0` (`LHS = 1/2 < 1/√2 = RHS`). -/
theorem inverse_chernoff_counterexample :
    ∃ (n : ℕ) (δ : ℝ), 0 ≤ δ ∧ δ ≤ 1 / 10 ∧
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} <
        (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) := by
  refine ⟨1, 0, le_rfl, by norm_num, ?_⟩
  classical
  have hlhs : Bin(1, halfI).real {m | ((1 : ℕ) : ℝ) * (1 / 2 + 0) ≤ (m : ℝ)} = 1 / 2 := by
    rw [binomial_real_setOf_eq_sum]
    have hf :
        (Finset.Iic (1 : ℕ)).filter (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * (1 / 2 + 0) ≤ (m : ℝ)) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro ⟨hm1, hm2⟩
        interval_cases m
        · norm_num at hm2
        · rfl
      · rintro rfl; norm_num
    rw [hf, Finset.sum_singleton]
    norm_num
  rw [hlhs]
  norm_num
  have hsqrt : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
  exact hsqrt

/-- Elementary polynomial upper bound on binary KL divergence around `1/2`:
for `d ∈ [0, 1/2)`, `(1/2 + d) log(1 + 2d) + (1/2 - d) log(1 - 2d) ≤ 2 d² + (16/3) d⁴`. -/
private theorem kl_half_le_poly {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    (1 / 2 + d) * Real.log (1 + 2 * d) + (1 / 2 - d) * Real.log (1 - 2 * d) ≤
      2 * d ^ 2 + (16 / 3 : ℝ) * d ^ 4 := by
  set u : ℝ := 2 * d
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u < 1 := by linarith
  have hlog_pos : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
    let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t ^ 3 / (1 + t)) t := by
      intro t ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
        have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        exact ((hasDerivAt_id t).sub ha).add hb
      have h2 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (ne_of_gt ht1)
      convert h1.sub h2 using 1
      field_simp [ne_of_gt ht1]; ring
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have ht0 : 0 ≤ t := ht'.1
        positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hfu : 0 ≤ f u := by rw [← hf0]; exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [f] at hfu
    linarith
  have hlog_neg : Real.log (1 - u) ≤ -u - u ^ 2 / 2 - u ^ 3 / 3 := by
    let f : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 2 - t ^ 3 / 3 - Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t ^ 3 / (1 - t)) t := by
      intro t ht
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun x : ℝ ↦ -x - x ^ 2 / 2 - x ^ 3 / 3) (-1 - t - t ^ 2) t := by
        have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        exact (((hasDerivAt_id t).neg).sub ha).sub hb
      have h2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
        have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using hs.log (ne_of_gt ht1)
      convert h1.sub h2 using 1
      field_simp [ne_of_gt ht1]; ring
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have ht0 : 0 ≤ t := ht'.1
        have ht1 : 0 < 1 - t := by linarith [ht'.2]
        positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hfu : 0 ≤ f u := by rw [← hf0]; exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [f] at hfu
    linarith
  have h1 : 0 ≤ 1 / 2 + d := by linarith
  have h2 : 0 ≤ 1 / 2 - d := by linarith
  have hcomb :
      (1 / 2 + d) * Real.log (1 + u) + (1 / 2 - d) * Real.log (1 - u) ≤
        (1 / 2 + d) * (u - u ^ 2 / 2 + u ^ 3 / 3) +
        (1 / 2 - d) * (-u - u ^ 2 / 2 - u ^ 3 / 3) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog_pos h1) (mul_le_mul_of_nonneg_left hlog_neg h2)
  refine hcomb.trans_eq ?_
  simp only [u]
  ring

/-- Pointwise Ash lower bound for `Bin(n, 1/2)` at an integer `k ∈ [n/2, n)`:
`Bin(n, 1/2)[B = k] ≥ (1 / √(2n)) exp(-n (2 d² + (16/3) d⁴))` where `d = k/n - 1/2`. -/
private theorem binomial_half_singleton_ge_exp {n k : ℕ} (hk_lo : (n : ℝ) / 2 ≤ (k : ℝ))
    (hkn : k < n) :
    (1 / Real.sqrt (2 * (n : ℝ))) *
        Real.exp (-(n : ℝ) * (2 * ((k : ℝ) / n - 1 / 2) ^ 2 +
          (16 / 3 : ℝ) * ((k : ℝ) / n - 1 / 2) ^ 4)) ≤
      Bin(n, halfI).real {k} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hk_lo
    linarith
  set d : ℝ := (k : ℝ) / n - 1 / 2
  have hd0 : 0 ≤ d := by
    simp only [d, sub_nonneg]
    rw [le_div_iff₀ hn_pos]; linarith
  have hd1 : d < 1 / 2 := by
    simp only [d]
    have : (k : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
    linarith
  have hash := binomial_singleton_ge_ash hk1 hkn halfI
  have hq : (k : ℝ) / n = 1 / 2 + d := by simp [d]
  have hpref : 1 / Real.sqrt (2 * (n : ℝ)) ≤
      1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) := by
    refine one_div_le_one_div_of_le ?_ (Real.sqrt_le_sqrt ?_)
    · rw [hq]
      have ha : 0 < 1 / 2 + d := by linarith
      have hb : 0 < 1 - (1 / 2 + d) := by linarith
      exact Real.sqrt_pos.mpr (by positivity)
    · rw [hq]; nlinarith [hn_pos, sq_nonneg d]
  have hbase_eq :
      (((halfI : ℝ) / ((k : ℝ) / n)) ^ ((k : ℝ) / n) *
          ((1 - (halfI : ℝ)) / (1 - (k : ℝ) / n)) ^ (1 - (k : ℝ) / n)) ^ n =
        Real.exp (-(n : ℝ) * ((1 / 2 + d) * Real.log (1 + 2 * d) +
          (1 / 2 - d) * Real.log (1 - 2 * d))) := by
    rw [coe_halfI, hq]
    have hsub : (1 : ℝ) - (1 / 2 + d) = 1 / 2 - d := by ring
    rw [hsub]
    have h1 : (1 / 2 : ℝ) / (1 / 2 + d) = (1 + 2 * d)⁻¹ := by
      field_simp [show (1 : ℝ) + 2 * d ≠ 0 by linarith]
    have h2 : (1 - (1 / 2 : ℝ)) / (1 / 2 - d) = (1 - 2 * d)⁻¹ := by
      field_simp [show (1 : ℝ) - 2 * d ≠ 0 by linarith]; ring
    rw [h1, h2]
    have hp1 : 0 < (1 + 2 * d)⁻¹ := inv_pos.mpr (by linarith)
    have hp2 : 0 < (1 - 2 * d)⁻¹ := inv_pos.mpr (by linarith)
    rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    rw [Real.log_inv, Real.log_inv]
    ring
  have hexp_le :
      Real.exp (-(n : ℝ) * (2 * d ^ 2 + (16 / 3 : ℝ) * d ^ 4)) ≤
        Real.exp (-(n : ℝ) * ((1 / 2 + d) * Real.log (1 + 2 * d) +
          (1 / 2 - d) * Real.log (1 - 2 * d))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hn_pos, kl_half_le_poly hd0 hd1]
  calc (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-(n : ℝ) * (2 * d ^ 2 + (16 / 3 : ℝ) * d ^ 4))
      ≤ (1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n))) *
          Real.exp (-(n : ℝ) * ((1 / 2 + d) * Real.log (1 + 2 * d) +
            (1 / 2 - d) * Real.log (1 - 2 * d))) :=
        mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)
    _ = (1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n))) *
          (((halfI : ℝ) / ((k : ℝ) / n)) ^ ((k : ℝ) / n) *
            ((1 - (halfI : ℝ)) / (1 - (k : ℝ) / n)) ^ (1 - (k : ℝ) / n)) ^ n := by
        rw [hbase_eq]
    _ ≤ Bin(n, halfI).real {k} := hash

/-- **Corollary 4 (integer-threshold case)**: holds for all `n ≥ 2` and `δ ∈ [0, 1/10]` when
`n * (1/2 + δ)` is an integer. -/
theorem inverse_chernoff_of_nat {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hint : ∃ k : ℕ, (k : ℝ) = (n : ℝ) * (1 / 2 + δ)) :
    (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
  rcases hint with ⟨k, hk⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_lo : (n : ℝ) / 2 ≤ (k : ℝ) := by nlinarith
  have hkn : k < n := by
    have : (k : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hd_eq : (k : ℝ) / n - 1 / 2 = δ := by
    rw [hk, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]; ring
  have hsing := binomial_half_singleton_ge_exp hk_lo hkn
  rw [hd_eq] at hsing
  have hexp : Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤
      Real.exp (-(n : ℝ) * (2 * δ ^ 2 + (16 / 3 : ℝ) * δ ^ 4)) := by
    apply Real.exp_le_exp.mpr
    have h4 : (16 / 3 : ℝ) * δ ^ 4 ≤ δ ^ 2 := by
      have : δ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg δ]
    nlinarith [hn_pos]
  have hmono : Bin(n, halfI).real {k} ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
    refine measureReal_mono fun m hm ↦ ?_
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    simp [hk]
  calc (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ))
      ≤ (1 / Real.sqrt (2 * (n : ℝ))) *
          Real.exp (-(n : ℝ) * (2 * δ ^ 2 + (16 / 3 : ℝ) * δ ^ 4)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ Bin(n, halfI).real {k} := hsing
    _ ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := hmono

/-- Ratio of consecutive `Bin(n, 1/2)` probabilities:
`Pr[B = k + 1] = ((n - k) / (k + 1)) * Pr[B = k]`. -/
private theorem binomial_half_singleton_succ {n k : ℕ} (hk : k < n) :
    Bin(n, halfI).real {k + 1} = ((n - k : ℝ) / (k + 1 : ℝ)) * Bin(n, halfI).real {k} := by
  rw [binomial_half_real_singleton (by omega), binomial_half_real_singleton (le_of_lt hk)]
  have hch : (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (n.choose k : ℝ) * (n - k : ℝ) := by
    have hnat := Nat.choose_succ_right_eq n k
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (le_of_lt hk)] at hcast
    exact hcast
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk1]
  linarith [congrArg (· * (2 : ℝ)⁻¹ ^ n) hch]

/-- Auxiliary bound for `n ≥ 25` in `inverse_chernoff`. -/
private theorem inverse_chernoff_ge_twentyfive {n : ℕ} (hn : 25 ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) :
    (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnr : (25 : ℝ) ≤ n := by exact_mod_cast hn
  set k : ℕ := Nat.ceil ((n : ℝ) * (1 / 2 + δ))
  have hk_ge : (n : ℝ) * (1 / 2 + δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (n : ℝ) * (1 / 2 + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk2_le : k + 2 ≤ n := by
    have : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hkn : k < n := by omega
  have hk1n : k + 1 < n := by omega
  have h3 : Bin(n, halfI).real {k} + Bin(n, halfI).real {k + 1} + Bin(n, halfI).real {k + 2} ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
    have hdisj1 : Disjoint ({k} : Set ℕ) {k + 1} := by simp
    have hdisj2 : Disjoint ({k} ∪ {k + 1} : Set ℕ) {k + 2} := by
      simp [Set.disjoint_left]
    have hsub : ({k} ∪ {k + 1} ∪ {k + 2} : Set ℕ) ⊆ {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
      intro m hm
      simp only [Set.mem_union, Set.mem_singleton_iff] at hm
      simp only [Set.mem_ofPred_eq]
      rcases hm with (rfl | rfl) | rfl
      · exact hk_ge
      · push_cast; linarith
      · push_cast; linarith
    calc Bin(n, halfI).real {k} + Bin(n, halfI).real {k + 1} + Bin(n, halfI).real {k + 2}
        = Bin(n, halfI).real ({k} ∪ {k + 1}) + Bin(n, halfI).real {k + 2} := by
          rw [measureReal_union hdisj1 (measurableSet_singleton _)]
      _ = Bin(n, halfI).real ({k} ∪ {k + 1} ∪ {k + 2}) := by
          rw [measureReal_union hdisj2 (measurableSet_singleton _)]
      _ ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := measureReal_mono hsub
  have hr1 : (1 : ℝ) / 2 ≤ ((n : ℝ) - k) / (k + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hr2 : (2 : ℝ) / 5 ≤ ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast; nlinarith
  have h3_fac : (17 / 10 : ℝ) * Bin(n, halfI).real {k} ≤
      Bin(n, halfI).real {k} + Bin(n, halfI).real {k + 1} + Bin(n, halfI).real {k + 2} := by
    have hpk1 := binomial_half_singleton_succ hkn
    have hpk2 := binomial_half_singleton_succ hk1n
    have hnn : 0 ≤ Bin(n, halfI).real {k} := measureReal_nonneg
    have h1 : (1 / 2 : ℝ) * Bin(n, halfI).real {k} ≤ Bin(n, halfI).real {k + 1} := by
      rw [hpk1]; exact mul_le_mul_of_nonneg_right hr1 hnn
    have h2 : (1 / 5 : ℝ) * Bin(n, halfI).real {k} ≤ Bin(n, halfI).real {k + 2} := by
      rw [hpk2]
      calc (1 / 5 : ℝ) * Bin(n, halfI).real {k}
          = (2 / 5 : ℝ) * ((1 / 2 : ℝ) * Bin(n, halfI).real {k}) := by ring
        _ ≤ (2 / 5 : ℝ) * Bin(n, halfI).real {k + 1} := by linarith
        _ ≤ ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) *
              Bin(n, halfI).real {k + 1} :=
            mul_le_mul_of_nonneg_right hr2 measureReal_nonneg
    linarith
  set d' : ℝ := (k : ℝ) / n - 1 / 2
  have hd'_lo : δ ≤ d' := by
    simp only [d', le_sub_iff_add_le, le_div_iff₀ hn_pos]; linarith
  have hd'_hi : d' < δ + 1 / (n : ℝ) := by
    simp only [d', sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
    field_simp [ne_of_gt hn_pos]; linarith
  have hd'_nn : 0 ≤ d' := hδ0.trans hd'_lo
  have hd'_14 : d' ≤ 7 / 50 := by
    have : 1 / (n : ℝ) ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hnr
    linarith
  have hpoly : 2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4 ≤ (53 / 25 : ℝ) * d' ^ 2 := by
    have : d' ^ 2 ≤ (7 / 50 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg d']
  have hdiff : (n : ℝ) * ((53 / 25 : ℝ) * d' ^ 2) - 3 * δ ^ 2 * (n : ℝ) ≤ (51 / 100 : ℝ) := by
    have hsq : d' ^ 2 ≤ (δ + 1 / (n : ℝ)) ^ 2 := by nlinarith
    have h1 : (n : ℝ) * d' ^ 2 ≤ (n : ℝ) * δ ^ 2 + 2 * δ + 1 / (n : ℝ) := by
      calc (n : ℝ) * d' ^ 2 ≤ (n : ℝ) * (δ + 1 / (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = (n : ℝ) * δ ^ 2 + 2 * δ + 1 / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
    have hinv : 1 / (n : ℝ) ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hnr
    nlinarith [sq_nonneg δ, hn_pos]
  have hexp51 : Real.exp (51 / 100 : ℝ) ≤ 17 / 10 := by
    have hpow : (Real.exp (51 / 100 : ℝ)) ^ 100 ≤ (17 / 10 : ℝ) ^ 100 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((100 : ℕ) : ℝ) * (51 / 100 : ℝ) = 51 := by norm_num
      rw [h1]
      calc Real.exp 51 = (Real.exp 1) ^ 51 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.7183 : ℝ) ^ 51 := by
            refine pow_le_pow_left₀ (Real.exp_pos 1).le ?_ 51
            linarith [Real.exp_one_lt_d9]
        _ ≤ (17 / 10 : ℝ) ^ 100 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (by norm_num) hpow
  have hsing := binomial_half_singleton_ge_exp (n := n) (k := k) (by nlinarith) hkn
  calc (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ))
      ≤ (17 / 10 : ℝ) * ((1 / Real.sqrt (2 * (n : ℝ))) *
          Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4))) := by
        have hstep : Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤
            (17 / 10 : ℝ) * Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) := by
          calc Real.exp (-3 * δ ^ 2 * (n : ℝ))
              = Real.exp ((n : ℝ) * ((53 / 25 : ℝ) * d' ^ 2) - 3 * δ ^ 2 * (n : ℝ)) *
                  Real.exp (-(n : ℝ) * ((53 / 25 : ℝ) * d' ^ 2)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (51 / 100 : ℝ) *
                  Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) := by
                refine mul_le_mul (Real.exp_le_exp.mpr hdiff)
                  (Real.exp_le_exp.mpr (by nlinarith [hn_pos, hpoly]))
                  (Real.exp_pos _).le (Real.exp_pos _).le
            _ ≤ (17 / 10 : ℝ) * Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) :=
                mul_le_mul_of_nonneg_right hexp51 (Real.exp_pos _).le
        have hsq : 0 ≤ 1 / Real.sqrt (2 * (n : ℝ)) := by positivity
        nlinarith
    _ ≤ (17 / 10 : ℝ) * Bin(n, halfI).real {k} :=
        mul_le_mul_of_nonneg_left hsing (by norm_num)
    _ ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := h3_fac.trans h3

/-- Fast kernel-computable binomial coefficient via factorials. -/
private def fastChoose (n m : ℕ) : ℕ :=
  n.factorial / (m.factorial * (n - m).factorial)

private theorem fastChoose_eq_choose {n m : ℕ} (hm : m ≤ n) : fastChoose n m = n.choose m := by
  unfold fastChoose
  rw [← Nat.choose_mul_factorial_mul_factorial hm, mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n - m)))]

/-- Decidable `ℕ`-level certificate for `inverse_chernoff` on `8 ≤ n ≤ 24`. -/
private def checkSmallInvChernoff : Bool :=
  (List.range' 8 17).all fun n ↦
    (List.range' (n / 2 + 1) (n - n / 2)).all fun k ↦
      if 5 * (k - 1) < 3 * n then
        let num : ℕ := 2 * (k - 1) - n
        let tail : ℕ := (List.range' k (n + 1 - k)).foldl (fun acc m ↦ acc + fastChoose n m) 0
        ((4 * n * n) * 2 ^ n) ^ 2 ≤ 2 * n * ((4 * n * n + 3 * num * num * n) * tail) ^ 2
      else true

private theorem checkSmallInvChernoff_true : checkSmallInvChernoff = true := by decide

private theorem foldl_add_choose_eq_sum (n k : ℕ) (hkn : k ≤ n) :
    (((List.range' k (n + 1 - k)).foldl (fun acc m ↦ acc + fastChoose n m) 0 : ℕ) : ℝ) =
      ∑ m ∈ (Finset.Iic n).filter (fun m ↦ k ≤ m), (n.choose m : ℝ) := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc m ↦ acc + fastChoose n m) init = init + (l.map (fastChoose n)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hfold, zero_add]
  have hnodup : (List.range' k (n + 1 - k)).Nodup := List.nodup_range'
  have hfin : (List.range' k (n + 1 - k)).toFinset = (Finset.Iic n).filter (fun m ↦ k ≤ m) := by
    ext m
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_filter, Finset.mem_Iic]
    omega
  have hnat : ((List.range' k (n + 1 - k)).map (fastChoose n)).sum =
      ∑ m ∈ (Finset.Iic n).filter (fun m ↦ k ≤ m), fastChoose n m := by
    rw [← hfin, List.sum_toFinset _ hnodup]
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Iic] at hm
  rw [fastChoose_eq_choose hm.1]

/-- **Corollary 4 (`\label{cor:inverse}`, sharp repaired Inverse Chernoff bound)**:
For `B ~ Bin(n, 1/2)`, `n ≥ 8`, and every real `δ ∈ [0, 1/10]` (with no integrality restriction),
`Pr[B ≥ n(1/2 + δ)] ≥ (1 / √(2n)) exp(-3 δ² n)`. -/
theorem inverse_chernoff {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) :
    (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
  by_cases hn25 : 25 ≤ n
  · exact inverse_chernoff_ge_twentyfive hn25 hδ0 hδ1
  push Not at hn25
  by_cases hδ_zero : δ = 0
  · subst hδ_zero
    have hsym : Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + 0) ≤ (m : ℝ)} =
        Bin(n, halfI).real {m | (m : ℝ) ≤ (n : ℝ) / 2} := by
      rw [binomial_real_le_eq_symm_ge, symm_halfI]
      congr 1; ext m; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hsym]
    have hhalf := binomial_half_real_le_half_ge_half n
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt : (4 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      have : Real.sqrt 16 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      simpa [show (16 : ℝ) = 4 ^ 2 by norm_num] using this
    have h1 : (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * (0 : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / 2 := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, Real.exp_zero, mul_one]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h1.trans hhalf
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set k : ℕ := Nat.ceil ((n : ℝ) * (1 / 2 + δ))
  have hk_ge : (n : ℝ) * (1 / 2 + δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (n : ℝ) * (1 / 2 + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_lo : n / 2 + 1 ≤ k := by
    have hhalf_lt : ((n / 2 : ℕ) : ℝ) < (k : ℝ) := by
      have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      nlinarith
    have hlt_nat : n / 2 < k := by exact_mod_cast hhalf_lt
    omega
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by
    have : (k : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : k < n + 1 := by exact_mod_cast this
    omega
  have hk_ub : 5 * (k - 1) < 3 * n := by
    have hk1_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) * (1 / 2 + δ) := by
      rw [Nat.cast_sub hk1]; push_cast; linarith
    have : (5 : ℝ) * ((k - 1 : ℕ) : ℝ) < 3 * (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hcert := checkSmallInvChernoff_true
  unfold checkSmallInvChernoff at hcert
  rw [List.all_eq_true] at hcert
  have hn_mem : n ∈ List.range' 8 17 := by rw [List.mem_range'_1]; omega
  have hcert_n := hcert n hn_mem
  rw [List.all_eq_true] at hcert_n
  have hk_mem : k ∈ List.range' (n / 2 + 1) (n - n / 2) := by rw [List.mem_range'_1]; omega
  have hcert_nk := hcert_n k hk_mem
  simp only [hk_ub, ite_true, decide_eq_true_eq] at hcert_nk
  set num : ℕ := 2 * (k - 1) - n
  set tailNat : ℕ := (List.range' k (n + 1 - k)).foldl (fun acc m ↦ acc + fastChoose n m) 0
  have hcert_real :
      (((4 * (n : ℝ) * n) * (2 : ℝ) ^ n) ^ 2) ≤
        2 * (n : ℝ) * (((4 * (n : ℝ) * n + 3 * (num : ℝ) * num * n) * (tailNat : ℝ)) ^ 2) := by
    exact_mod_cast hcert_nk
  set d₀ : ℝ := (num : ℝ) / (2 * (n : ℝ))
  have hd0_nn : 0 ≤ d₀ := by positivity
  have hd0_le : d₀ ≤ δ := by
    simp only [d₀]
    rw [div_le_iff₀ (by positivity)]
    by_cases hge : n ≤ 2 * (k - 1)
    · have hnum : (num : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) - (n : ℝ) := by
        simp only [num]; rw [Nat.cast_sub hge]; push_cast; ring
      have hk1_lt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) * (1 / 2 + δ) := by
        rw [Nat.cast_sub hk1]; push_cast; linarith
      linarith
    · have hnum : num = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hnum, Nat.cast_zero]
      positivity
  have htail_eq :
      (tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
    have h1 : Bin(n, halfI).real {m | k ≤ m} = (tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      rw [binomial_real_setOf_eq_sum]
      have hfold := foldl_add_choose_eq_sum n k hkn
      change (∑ m ∈ (Finset.Iic n).filter (fun m ↦ k ≤ m),
        (n.choose m : ℝ) * (halfI : ℝ) ^ m * (1 - (halfI : ℝ)) ^ (n - m)) =
        (tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n
      rw [show (tailNat : ℝ) = ∑ m ∈ (Finset.Iic n).filter (fun m ↦ k ≤ m), (n.choose m : ℝ) from
        hfold, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Iic] at hm
      rw [coe_halfI]
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub, mul_assoc, ← pow_add, Nat.add_sub_cancel' hm.1, one_div]
    rw [← h1]
    refine measureReal_mono fun m hm ↦ ?_
    simp only [Set.mem_ofPred_eq] at hm ⊢
    exact hk_ge.trans (Nat.cast_le.mpr hm)
  have hexp : Real.exp (-3 * δ ^ 2 * (n : ℝ)) ≤ 1 / (1 + 3 * d₀ ^ 2 * (n : ℝ)) := by
    have h1 : 3 * d₀ ^ 2 * (n : ℝ) ≤ 3 * δ ^ 2 * (n : ℝ) := by
      have : d₀ ^ 2 ≤ δ ^ 2 := by nlinarith
      nlinarith
    have h2 : 1 + 3 * d₀ ^ 2 * (n : ℝ) ≤ Real.exp (3 * δ ^ 2 * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (3 * δ ^ 2 * (n : ℝ))]
    rw [show -3 * δ ^ 2 * (n : ℝ) = -(3 * δ ^ 2 * (n : ℝ)) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  have hfactor : 1 + 3 * d₀ ^ 2 * (n : ℝ) =
      (4 * (n : ℝ) * n + 3 * (num : ℝ) * num * n) / (4 * (n : ℝ) * n) := by
    simp only [d₀]
    field_simp [ne_of_gt hn_pos]
    ring
  have hsqrt_le : 1 / (Real.sqrt (2 * (n : ℝ)) * (1 + 3 * d₀ ^ 2 * (n : ℝ))) ≤
      (tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * (1 + 3 * d₀ ^ 2 * (n : ℝ)) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hsq_rhs :
        (1 : ℝ) ^ 2 ≤
          ((tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n * (Real.sqrt (2 * (n : ℝ)) *
            (1 + 3 * d₀ ^ 2 * (n : ℝ)))) ^ 2 := by
      rw [hfactor]
      have hpos_den : 0 < (4 * (n : ℝ) * n * (2 : ℝ) ^ n) ^ 2 := by positivity
      have hrew :
          ((tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n * (Real.sqrt (2 * (n : ℝ)) *
            ((4 * (n : ℝ) * n + 3 * (num : ℝ) * num * n) / (4 * (n : ℝ) * n)))) ^ 2 =
          (2 * (n : ℝ) * (((4 * (n : ℝ) * n + 3 * (num : ℝ) * num * n) * (tailNat : ℝ)) ^ 2)) /
            ((4 * (n : ℝ) * n) * (2 : ℝ) ^ n) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow]
        field_simp [ne_of_gt hn_pos]
      rw [hrew, one_pow, one_le_div hpos_den]
      exact hcert_real
    exact le_of_sq_le_sq hsq_rhs (by positivity)
  calc (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ))
      ≤ (1 / Real.sqrt (2 * (n : ℝ))) * (1 / (1 + 3 * d₀ ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / (Real.sqrt (2 * (n : ℝ)) * (1 + 3 * d₀ ^ 2 * (n : ℝ))) := by
        rw [one_div_mul_one_div]
    _ ≤ (tailNat : ℝ) * (2 : ℝ)⁻¹ ^ n := hsqrt_le
    _ ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := htail_eq

/-- Sharper inverse Chernoff bound for large `n ≥ 100` and `δ ∈ [0, 1/20]`:
`Pr[B ≥ n(1/2 + δ)] ≥ (1 / √(2n)) exp(-5/2 · δ² n)`. Used for the integer ceiling in
Lemma 14 (`\label{lem:lb-step1}`). -/
theorem inverse_chernoff_sharp_large {n : ℕ} (hn : 100 ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20) :
    (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-(5 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnr : (100 : ℝ) ≤ n := by exact_mod_cast hn
  set k : ℕ := Nat.ceil ((n : ℝ) * (1 / 2 + δ))
  have hk_ge : (n : ℝ) * (1 / 2 + δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (n : ℝ) * (1 / 2 + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1_le : k + 1 ≤ n := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hkn : k < n := by omega
  have h2 : Bin(n, halfI).real {k} + Bin(n, halfI).real {k + 1} ≤
      Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
    have hdisj : Disjoint ({k} : Set ℕ) {k + 1} := by simp
    have hsub : ({k} ∪ {k + 1} : Set ℕ) ⊆ {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := by
      intro m hm
      simp only [Set.mem_union, Set.mem_singleton_iff] at hm
      simp only [Set.mem_ofPred_eq]
      rcases hm with rfl | rfl
      · exact hk_ge
      · push_cast; linarith
    rw [← measureReal_union hdisj (measurableSet_singleton _)]
    exact measureReal_mono hsub
  have hr1 : (7 / 10 : ℝ) ≤ ((n : ℝ) - k) / (k + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2_fac : (17 / 10 : ℝ) * Bin(n, halfI).real {k} ≤
      Bin(n, halfI).real {k} + Bin(n, halfI).real {k + 1} := by
    rw [binomial_half_singleton_succ hkn]
    have h1 := mul_le_mul_of_nonneg_right hr1 (measureReal_nonneg (μ := Bin(n, halfI)) (s := {k}))
    linarith
  set d' : ℝ := (k : ℝ) / n - 1 / 2
  have hd'_hi : d' < δ + 1 / (n : ℝ) := by
    simp only [d']
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
    field_simp [ne_of_gt hn_pos]; linarith
  have hd'_lo : δ ≤ d' := by
    simp only [d', le_sub_iff_add_le, le_div_iff₀ hn_pos]; linarith
  have hd'_nn : 0 ≤ d' := hδ0.trans hd'_lo
  have hd'_06 : d' ≤ 3 / 50 := by
    have : 1 / (n : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hnr
    linarith
  have hpoly : 2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4 ≤ (101 / 50 : ℝ) * d' ^ 2 := by
    have : d' ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg d']
  have hdiff :
      (n : ℝ) * ((101 / 50 : ℝ) * d' ^ 2) - (5 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ≤ (1 / 4 : ℝ) := by
    have hsq : d' ^ 2 ≤ (δ + 1 / (n : ℝ)) ^ 2 := by nlinarith
    have h1 : (n : ℝ) * d' ^ 2 ≤ (n : ℝ) * δ ^ 2 + 2 * δ + 1 / (n : ℝ) := by
      calc (n : ℝ) * d' ^ 2 ≤ (n : ℝ) * (δ + 1 / (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = (n : ℝ) * δ ^ 2 + 2 * δ + 1 / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
    have hinv : 1 / (n : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hnr
    nlinarith [sq_nonneg δ, hn_pos]
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 17 / 10 := by
    have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (17 / 10 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow
  have hsing := binomial_half_singleton_ge_exp (n := n) (k := k) (by nlinarith) hkn
  calc (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-(5 / 2 : ℝ) * δ ^ 2 * (n : ℝ))
      ≤ (17 / 10 : ℝ) * ((1 / Real.sqrt (2 * (n : ℝ))) *
          Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4))) := by
        have hstep : Real.exp (-(5 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) ≤
            (17 / 10 : ℝ) * Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) := by
          calc Real.exp (-(5 / 2 : ℝ) * δ ^ 2 * (n : ℝ))
              = Real.exp ((n : ℝ) * ((101 / 50 : ℝ) * d' ^ 2) - (5 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) *
                  Real.exp (-(n : ℝ) * ((101 / 50 : ℝ) * d' ^ 2)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (1 / 4 : ℝ) *
                  Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) := by
                refine mul_le_mul (Real.exp_le_exp.mpr hdiff)
                  (Real.exp_le_exp.mpr (by nlinarith [hn_pos, hpoly]))
                  (Real.exp_pos _).le (Real.exp_pos _).le
            _ ≤ (17 / 10 : ℝ) * Real.exp (-(n : ℝ) * (2 * d' ^ 2 + (16 / 3 : ℝ) * d' ^ 4)) :=
                mul_le_mul_of_nonneg_right hexp14 (Real.exp_pos _).le
        have hsq : 0 ≤ 1 / Real.sqrt (2 * (n : ℝ)) := by positivity
        nlinarith
    _ ≤ (17 / 10 : ℝ) * Bin(n, halfI).real {k} :=
        mul_le_mul_of_nonneg_left hsing (by norm_num)
    _ ≤ Bin(n, halfI).real {m | (n : ℝ) * (1 / 2 + δ) ≤ (m : ℝ)} := h2_fac.trans h2

end Papers.arxiv_2102_09002
