module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14358.AAKConstruction

import Mathlib.Tactic.Positivity

/-!
# Asymptotic Upper Bounds and Benchmarks for AAK Grid Set-Systems (under standard Lean axioms)

This module derives the subexponential asymptotic upper bounds for `aakMinCard` from the
Adiprasito–Avvakumov–Karasev grid set-system construction inside
`namespace Papers.arxiv_2103_14358` under standard Lean axioms, together with a concrete
non-vacuity benchmark witnessing the sharp `s > 4` versus `s ≤ 4` directed-exchange dichotomy.

## Main declarations (in `Papers.arxiv_2103_14358`)

1. **Subexponential asymptotic upper bounds for `aakMinCard`**:
   - `aakOptPartSize`, `aakOptPartSize_def`, `aakOptPartCount`, `aakOptPartCount_def`,
     `le_aakOptPartCount_mul_aakOptPartSize`, `tendsto_aakOptPartSize_div_sqrt`,
     `tendsto_aakOptPartCount_div_sqrt`.
   - `exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb`,
     `eventually_aakMinCard_le_two_rpow_sqrt_mul_logb`.
   - `exists_o_aakMinCard_le_exp_sqrt_mul_log`,
     `eventually_aakMinCard_le_exp_sqrt_mul_log`.
   - `exists_o_aakMinCard_le_two_rpow_half_sqrt_mul_logb`,
     `eventually_aakMinCard_le_two_rpow_half_sqrt_mul_logb`.
2. **Non-vacuity benchmark witness**:
   - `aakGridFamily_two_five_and_two_four_benchmark`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 1 (``, lines 112–116):
  `exists_o_aakMinCard_le_two_rpow_half_sqrt_mul_logb`,
  `eventually_aakMinCard_le_two_rpow_half_sqrt_mul_logb`,
  `exists_o_aakMinCard_le_exp_sqrt_mul_log`, `eventually_aakMinCard_le_exp_sqrt_mul_log`.
* Section 1 (``, lines 127–131): `aakOptPartSize`, `aakOptPartCount`,
  `tendsto_aakOptPartSize_div_sqrt`, `tendsto_aakOptPartCount_div_sqrt`,
  `exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb`,
  `eventually_aakMinCard_le_two_rpow_sqrt_mul_logb`.
* Section 1 (lines 180–185): `aakGridFamily_two_five_and_two_four_benchmark`.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset Filter

/-! ### 1. Subexponential Asymptotic Upper Bounds for `aakMinCard` -/

section Asymptotics

/-- Asymptotically balanced part size `s(n) = ⌈√(n * log₂ n / 2)⌉₊` for the grid construction. -/
noncomputable def aakOptPartSize (n : ℕ) : ℕ :=
  ⌈Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ) / 2)⌉₊

/-- Definitional unfolding of `aakOptPartSize`. -/
theorem aakOptPartSize_def (n : ℕ) :
    aakOptPartSize n = ⌈Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ) / 2)⌉₊ := by
  rw [aakOptPartSize]

/-- Asymptotically balanced part count `t(n) = ⌈n / s(n)⌉₊` for the grid construction. -/
noncomputable def aakOptPartCount (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / (aakOptPartSize n : ℝ)⌉₊

/-- Definitional unfolding of `aakOptPartCount`. -/
theorem aakOptPartCount_def (n : ℕ) :
    aakOptPartCount n = ⌈(n : ℝ) / (aakOptPartSize n : ℝ)⌉₊ := by
  rw [aakOptPartCount]

private lemma two_le_logb_two_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ = Real.logb 2 4 := by norm_num
    _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

private lemma logb_two_pos_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (0 : ℝ) < Real.logb 2 (n : ℝ) :=
  lt_of_lt_of_le (by norm_num) (two_le_logb_two_of_four_le hn)

private lemma four_le_sqrt_two_mul_logb_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (4 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hL : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := two_le_logb_two_of_four_le hn
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_half_eq_half_sqrt_two_mul {n : ℕ} :
    Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ) / 2) =
      Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) / 2 := by
  rw [show (n : ℝ) * Real.logb 2 (n : ℝ) / 2 =
        (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) / (2 ^ 2) by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

private lemma one_le_aakOptPartSize {n : ℕ} (hn : 2 ≤ n) : 1 ≤ aakOptPartSize n := by
  rw [aakOptPartSize_def, Nat.one_le_iff_ne_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.logb_lt_logb (b := 2) (by norm_num) zero_lt_one (by linarith : (1 : ℝ) < n)
  exact (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'

private lemma one_le_aakOptPartCount {n : ℕ} (hn : 2 ≤ n) : 1 ≤ aakOptPartCount n := by
  rw [aakOptPartCount_def, Nat.one_le_iff_ne_zero]
  have hs : (0 : ℝ) < (aakOptPartSize n : ℝ) := by exact_mod_cast one_le_aakOptPartSize hn
  exact (Nat.ceil_pos.mpr (div_pos (by positivity) hs)).ne'

/-- For `2 ≤ n`, the product `aakOptPartCount n * aakOptPartSize n` covers at least `n` elements. -/
theorem le_aakOptPartCount_mul_aakOptPartSize {n : ℕ} (hn : 2 ≤ n) :
    n ≤ aakOptPartCount n * aakOptPartSize n := by
  have hs_pos : (0 : ℝ) < (aakOptPartSize n : ℝ) := by exact_mod_cast one_le_aakOptPartSize hn
  have hreal : (n : ℝ) ≤ ((aakOptPartCount n * aakOptPartSize n : ℕ) : ℝ) := by
    push_cast
    exact (div_le_iff₀ hs_pos).mp (Nat.le_ceil _)
  exact_mod_cast hreal

private lemma tendsto_logb_two_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_two_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero

private lemma tendsto_logb_two_div_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_logb_two_div_id_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (f n)) atTop (nhds 0) := by
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hf

private lemma tendsto_inv_logb_two_natCast_atTop :
    Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_logb_two_natCast_atTop

private lemma tendsto_inv_sqrt_mul_logb_atTop :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) atTop (nhds 0) := by
  have hprod : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * (Real.logb 2 (n : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
      tendsto_inv_logb_two_natCast_atTop
  exact (tendsto_sqrt_zero hprod).congr fun _ ↦ by rw [← mul_inv, Real.sqrt_inv, one_div]

private lemma tendsto_inv_sqrt_div_logb_atTop :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ))) atTop (nhds 0) :=
  (tendsto_sqrt_zero tendsto_logb_two_div_natCast_atTop).congr fun _ ↦ by
    rw [one_div, ← Real.sqrt_inv, inv_div]

private lemma tendsto_logb_div_sqrt_two_mul_logb_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)))
      atTop (nhds 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.logb 2 (n : ℝ) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_logb_two_div_natCast_atTop.const_mul (1 / 2 : ℝ)
  refine (tendsto_sqrt_zero hhalf).congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hL : (0 : ℝ) < Real.logb 2 (n : ℝ) := logb_two_pos_of_four_le hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [show (1 / 2 : ℝ) * (Real.logb 2 (n : ℝ) / (n : ℝ)) =
        (Real.logb 2 (n : ℝ)) ^ 2 / (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) by field_simp,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hL.le]

private lemma tendsto_logb_logb_div_logb_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) atTop (nhds 0) :=
  tendsto_logb_two_div_id_atTop.comp tendsto_logb_two_natCast_atTop

/-- Asymptotic scaling `aakOptPartSize n / √(n log₂ n) → 1 / √2` as `n → ∞`. -/
theorem tendsto_aakOptPartSize_div_sqrt :
    Tendsto (fun n : ℕ ↦ (aakOptPartSize n : ℝ) / Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))
      atTop (nhds (1 / Real.sqrt 2)) := by
  have hupper : Tendsto
      (fun n : ℕ ↦ 1 / Real.sqrt 2 + 1 / Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))
      atTop (nhds (1 / Real.sqrt 2)) := by
    simpa using tendsto_const_nhds.add tendsto_inv_sqrt_mul_logb_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hL := logb_two_pos_of_four_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hS_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hle :
        Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / Real.sqrt 2 ≤ (aakOptPartSize n : ℝ) := by
      rw [aakOptPartSize_def, ← Real.sqrt_div' _ (by norm_num)]
      exact Nat.le_ceil _
    rw [div_le_div_iff₀ (by positivity) hS_pos]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg 2)
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcancel : Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / Real.sqrt 2 * Real.sqrt 2 =
        1 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hL := logb_two_pos_of_four_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hS_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlt : (aakOptPartSize n : ℝ) ≤
        Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / Real.sqrt 2 + 1 := by
      rw [aakOptPartSize_def, ← Real.sqrt_div' _ (by norm_num)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    refine (div_le_div_of_nonneg_right hlt hS_pos.le).trans_eq ?_
    have hSne := hS_pos.ne'
    field_simp

/-- Asymptotic scaling `aakOptPartCount n / √(n / log₂ n) → √2` as `n → ∞`. -/
theorem tendsto_aakOptPartCount_div_sqrt :
    Tendsto (fun n : ℕ ↦ (aakOptPartCount n : ℝ) / Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)))
      atTop (nhds (Real.sqrt 2)) := by
  have hinv : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / (aakOptPartSize n : ℝ))
      atTop (nhds (Real.sqrt 2)) := by
    simpa [inv_div] using
      tendsto_aakOptPartSize_div_sqrt.inv₀ (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
  have hupper : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / (aakOptPartSize n : ℝ) +
        1 / Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)))
      atTop (nhds (Real.sqrt 2)) := by
    simpa using hinv.add tendsto_inv_sqrt_div_logb_atTop
  have hprod_sqrt : ∀ {n : ℕ}, 4 ≤ n →
      (n : ℝ) / Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) =
        Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    intro n hn
    have hL := logb_two_pos_of_four_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hQ_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsq_eq :
        (n : ℝ) * Real.logb 2 (n : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) = (n : ℝ) ^ 2 := by
      field_simp
    rw [div_eq_iff hQ_pos.ne', ← Real.sqrt_mul (by positivity), hsq_eq, Real.sqrt_sq hn_pos.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hL := logb_two_pos_of_four_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hQ_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [← hprod_sqrt hn, div_right_comm]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hQ_pos.le
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hL := logb_two_pos_of_four_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hs_pos : (0 : ℝ) < (aakOptPartSize n : ℝ) := by
      exact_mod_cast one_le_aakOptPartSize (by omega : 2 ≤ n)
    have hQ_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlt : (aakOptPartCount n : ℝ) ≤ (n : ℝ) / (aakOptPartSize n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    refine (div_le_div_of_nonneg_right hlt hQ_pos.le).trans_eq ?_
    rw [add_div, ← hprod_sqrt hn, div_right_comm]

/-- Explicit `o(1)` error sequence governing the base-2 subexponential upper bound. -/
private noncomputable def aakUpperBoundErr (n : ℕ) : ℝ :=
  let L := Real.logb 2 (n : ℝ)
  let M := Real.sqrt (2 * (n : ℝ) * L)
  (1 / 2) * L⁻¹ + (1 / 2) * (Real.logb 2 L / L) +
    (3 / 2) * (L / M) + (3 / 2) * (L⁻¹ * (L / M)) +
    (1 / 2) * ((Real.logb 2 L / L) * (L / M))

private lemma tendsto_aakUpperBoundErr :
    Tendsto aakUpperBoundErr atTop (nhds 0) := by
  unfold aakUpperBoundErr
  have hL := tendsto_inv_logb_two_natCast_atTop
  have hLL := tendsto_logb_logb_div_logb_atTop
  have hLM := tendsto_logb_div_sqrt_two_mul_logb_atTop
  have h := ((((hL.const_mul (1 / 2 : ℝ)).add (hLL.const_mul (1 / 2 : ℝ))).add
    (hLM.const_mul (3 / 2 : ℝ))).add ((hL.mul hLM).const_mul (3 / 2 : ℝ))).add
    ((hLL.mul hLM).const_mul (1 / 2 : ℝ))
  simpa only [mul_zero, add_zero] using h

private lemma aakMinCard_le_two_rpow_aakUpperBoundErr {n : ℕ} (hn : 4 ≤ n) :
    (aakMinCard n : ℝ) ≤
      (2 : ℝ) ^ ((1 + aakUpperBoundErr n) * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))) := by
  let L : ℝ := Real.logb 2 (n : ℝ)
  let M : ℝ := Real.sqrt (2 * (n : ℝ) * L)
  let s : ℕ := aakOptPartSize n
  let t : ℕ := aakOptPartCount n
  have hn2 : 2 ≤ n := by omega
  have hn_four : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL2 : (2 : ℝ) ≤ L := two_le_logb_two_of_four_le hn
  have hL_pos : (0 : ℝ) < L := by linarith
  have hM4 : (4 : ℝ) ≤ M := four_le_sqrt_two_mul_logb_of_four_le hn
  have hM_pos : (0 : ℝ) < M := by linarith
  have hs1 : 1 ≤ s := one_le_aakOptPartSize hn2
  have ht1 : 1 ≤ t := one_le_aakOptPartCount hn2
  have hcov : n ≤ t * s := le_aakOptPartCount_mul_aakOptPartSize hn2
  have hs_ge : M / 2 ≤ (s : ℝ) := by
    rw [← sqrt_half_eq_half_sqrt_two_mul]; exact Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ M / 2 + 1 := by
    rw [← sqrt_half_eq_half_sqrt_two_mul]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hs1_le_M : (s : ℝ) + 1 ≤ M := by linarith
  have hM_sq : M ^ 2 = 2 * (n : ℝ) * L := Real.sq_sqrt (by positivity)
  have ht_ceil : (t : ℝ) ≤ (n : ℝ) / (s : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ht_le_div : (t : ℝ) ≤ M / L + 1 := by
    have hdiv_le : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) / (M / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hs_ge
    have hdiv_eq : (n : ℝ) / (M / 2) = M / L := by
      rw [div_eq_div_iff (by linarith) hL_pos.ne']; nlinarith [hM_sq]
    linarith
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by
    have hdiv2 : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hlog_t : Real.logb 2 (t : ℝ) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast ht1) ht_le_n
  have hlog_M : Real.logb 2 M = L / 2 + (1 + Real.logb 2 L) / 2 := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hlog_sq : Real.log M = (Real.log 2 + Real.log (n : ℝ) + Real.log L) / 2 := by
      dsimp only [M]
      rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hL_ne,
        Real.log_mul (by norm_num) hn_ne]
    simp only [Real.logb, L] at hlog_sq ⊢
    rw [hlog_sq]; field_simp; ring
  have hlog_s1 : Real.logb 2 ((s : ℝ) + 1) ≤ L / 2 + (1 + Real.logb 2 L) / 2 :=
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) hs1_le_M).trans_eq hlog_M
  have hlogL_nonneg : 0 ≤ Real.logb 2 L := by
    simpa using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) zero_lt_one (by linarith : (1 : ℝ) ≤ L)
  have hterm2 : (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) ≤
      (M / L + 1) * (L / 2 + (1 + Real.logb 2 L) / 2) :=
    (mul_le_mul_of_nonneg_left hlog_s1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right ht_le_div (by positivity))
  have hexp_le :
      (s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) + Real.logb 2 (t : ℝ) ≤
        (1 + aakUpperBoundErr n) * M := by
    have hid : (M / 2 + 1) + (M / L + 1) * (L / 2 + (1 + Real.logb 2 L) / 2) + L =
        (1 + aakUpperBoundErr n) * M := by
      have hM_ne := hM_pos.ne'; have hL_ne := hL_pos.ne'
      change (M / 2 + 1) + (M / L + 1) * (L / 2 + (1 + Real.logb 2 L) / 2) + L =
        (1 + ((1 / 2) * L⁻¹ + (1 / 2) * (Real.logb 2 L / L) +
          (3 / 2) * (L / M) + (3 / 2) * (L⁻¹ * (L / M)) +
          (1 / 2) * ((Real.logb 2 L / L) * (L / M)))) * M
      field_simp; ring
    linarith
  have hmin_le : (aakMinCard n : ℝ) ≤ (#(aakFinFamily t s) : ℝ) := by
    exact_mod_cast (aakMinCard_mono hcov).trans (isAAKSystem_aakFinFamily ht1 s).aakMinCard_le
  exact hmin_le.trans ((card_aakFinFamily_lt_two_rpow ht1 hs1).le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))

/-- Explicit `o(1)` sequence form of the base-2 subexponential upper bound on `aakMinCard n`:
there exists `o_fn : ℕ → ℝ` with `o_fn n → 0` such that eventually
`aakMinCard n ≤ 2 ^ ((1 + o_fn n) * √(2 n log₂ n))`. -/
theorem exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb :
    ∃ o_fn : ℕ → ℝ, Tendsto o_fn atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          (2 : ℝ) ^ ((1 + o_fn n) * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))) := by
  refine ⟨aakUpperBoundErr, tendsto_aakUpperBoundErr, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact aakMinCard_le_two_rpow_aakUpperBoundErr hn

/-- Universal `ε`-form of the base-2 subexponential upper bound on `aakMinCard n`. -/
theorem eventually_aakMinCard_le_two_rpow_sqrt_mul_logb :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          (2 : ℝ) ^ ((1 + ε) * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))) := by
  intro ε hε
  obtain ⟨o_fn, ho, hbound⟩ := exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb
  filter_upwards [hbound, ho.eventually (gt_mem_nhds hε)] with n hbn hlt
  exact hbn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))

/-- Explicit `o(1)` sequence form of the natural-exponential upper bound on `aakMinCard n`:
there exists `o_fn : ℕ → ℝ` with `o_fn n → 0` such that eventually
`aakMinCard n ≤ exp ((1 / 2 + o_fn n) * √n * ln n)`. -/
theorem exists_o_aakMinCard_le_exp_sqrt_mul_log :
    ∃ o_fn : ℕ → ℝ, Tendsto o_fn atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          Real.exp ((1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨o₂, ho₂, hbound⟩ := exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt_log_inv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (n : ℝ))) atTop (nhds 0) :=
    (tendsto_sqrt_zero hlog_inv).congr fun _ ↦ by rw [Real.sqrt_inv, one_div]
  have hcoeff_zero : Tendsto
      (fun n : ℕ ↦ ((1 + o₂ n) * Real.sqrt (2 * Real.log 2)) * (1 / Real.sqrt (Real.log (n : ℝ))))
      atTop (nhds 0) := by
    have hleft :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add ho₂).mul_const (Real.sqrt (2 * Real.log 2))
    simpa only [add_zero, one_mul, mul_zero] using hleft.mul hsqrt_log_inv
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop 4, hbound,
    hcoeff_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hbn hlt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_id :
      Real.log 2 * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) =
        (Real.sqrt (2 * Real.log 2) * (1 / Real.sqrt (Real.log (n : ℝ)))) *
          (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    have hsq_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogn_pos).ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    have hlhs : Real.log 2 * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) =
        Real.sqrt (2 * Real.log 2) * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      calc
        Real.log 2 * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))
          = Real.sqrt ((Real.log 2) ^ 2 * (2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2))) := by
            rw [Real.logb, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog2_pos.le]
        _ = Real.sqrt ((2 * Real.log 2) * (n : ℝ) * Real.log (n : ℝ)) := by congr 1; field_simp
        _ = Real.sqrt (2 * Real.log 2) * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [hlhs]
    field_simp
    rw [Real.sq_sqrt hlogn_pos.le]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hbn
  refine hbn.trans (Real.exp_le_exp.mpr ?_)
  have hexp_eq :
      Real.log 2 * ((1 + o₂ n) * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))) =
        (((1 + o₂ n) * Real.sqrt (2 * Real.log 2)) * (1 / Real.sqrt (Real.log (n : ℝ)))) *
          (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    calc
      Real.log 2 * ((1 + o₂ n) * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ)))
        = (1 + o₂ n) * (Real.log 2 * Real.sqrt (2 * (n : ℝ) * Real.logb 2 (n : ℝ))) := by ring
      _ = (1 + o₂ n) * ((Real.sqrt (2 * Real.log 2) * (1 / Real.sqrt (Real.log (n : ℝ)))) *
            (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) := by rw [hsqrt_id]
      _ = (((1 + o₂ n) * Real.sqrt (2 * Real.log 2)) * (1 / Real.sqrt (Real.log (n : ℝ)))) *
            (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by ring
  rw [hexp_eq, mul_assoc (1 / 2 + 0 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hlogn_pos.le)

/-- Universal `ε`-form of the natural-exponential upper bound on `aakMinCard n`. -/
theorem eventually_aakMinCard_le_exp_sqrt_mul_log :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          Real.exp ((1 / 2 + ε) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  intro ε hε
  obtain ⟨o_fn, ho, hbound⟩ := exists_o_aakMinCard_le_exp_sqrt_mul_log
  filter_upwards [eventually_ge_atTop 2, hbound, ho.eventually (gt_mem_nhds hε)] with n hn hbn hlt
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine hbn.trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hlogn_nonneg)

/-- Explicit `o(1)` sequence form of the `(1 / 2 + o(1)) √n log₂ n` base-2 upper bound on
`aakMinCard n`: there exists `o_fn : ℕ → ℝ` with `o_fn n → 0` such that eventually
`aakMinCard n ≤ 2 ^ ((1 / 2 + o_fn n) * √n * log₂ n)`. -/
theorem exists_o_aakMinCard_le_two_rpow_half_sqrt_mul_logb :
    ∃ o_fn : ℕ → ℝ, Tendsto o_fn atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          (2 : ℝ) ^ ((1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  obtain ⟨o_fn, ho, hbound⟩ := exists_o_aakMinCard_le_exp_sqrt_mul_log
  refine ⟨o_fn, ho, ?_⟩
  filter_upwards [hbound] with n hbn
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb]
  have hexp :
      Real.log 2 * ((1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.log 2)) =
        (1 / 2 + o_fn n) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    field_simp
  rwa [hexp]

/-- Universal `ε`-form of the `(1 / 2 + ε) √n log₂ n` base-2 upper bound on `aakMinCard n`. -/
theorem eventually_aakMinCard_le_two_rpow_half_sqrt_mul_logb :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (aakMinCard n : ℝ) ≤
          (2 : ℝ) ^ ((1 / 2 + ε) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  intro ε hε
  obtain ⟨o_fn, ho, hbound⟩ := exists_o_aakMinCard_le_two_rpow_half_sqrt_mul_logb
  filter_upwards [eventually_ge_atTop 2, hbound, ho.eventually (gt_mem_nhds hε)] with n hn hbn hlt
  have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  refine hbn.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hlogb_nonneg)

end Asymptotics

/-! ### 2. Non-Vacuity Benchmark Witness -/

section Benchmark

/-- Concrete non-vacuity benchmark exhibiting `aakGridFamily 2 5` (a proper AAK system on 10
elements of cardinality `348 < 2 ^ 10` and rank `6` that fails `HasDirectedExchange`) alongside
`aakGridFamily 2 4` (a proper AAK system on 8 elements of cardinality `135 < 2 ^ 8` and rank `5`
that satisfies `HasDirectedExchange`). -/
theorem aakGridFamily_two_five_and_two_four_benchmark :
    IsAAKSystem (aakGridFamily 2 5) ∧
      #(aakGridFamily 2 5) = 348 ∧
      #(aakGridFamily 2 5) < 2 ^ 10 ∧
      setSystemRank (aakGridFamily 2 5) = 6 ∧
      ¬ HasDirectedExchange (aakGridFamily 2 5) ∧
      aakMinCard 10 ≤ 348 ∧
      IsAAKSystem (aakGridFamily 2 4) ∧
      #(aakGridFamily 2 4) = 135 ∧
      #(aakGridFamily 2 4) < 2 ^ 8 ∧
      setSystemRank (aakGridFamily 2 4) = 5 ∧
      HasDirectedExchange (aakGridFamily 2 4) := by
  have hcard25 : #(aakGridFamily 2 5) = 348 := by
    rw [card_aakGridFamily (by norm_num) 5]
    norm_num
  have hcard24 : #(aakGridFamily 2 4) = 135 := by
    rw [card_aakGridFamily (by norm_num) 4]
    norm_num
  have hmin10 : aakMinCard 10 ≤ 348 := by
    simpa using aakMinCard_mul_le (t := 2) (by norm_num) 5
  refine ⟨isAAKSystem_aakGridFamily (by norm_num) 5,
    hcard25, by omega,
    by rw [setSystemRank_aakGridFamily (by norm_num) (by norm_num)],
    not_hasDirectedExchange_aakGridFamily (by norm_num) (by norm_num),
    hmin10,
    isAAKSystem_aakGridFamily (by norm_num) 4,
    hcard24, by omega,
    by rw [setSystemRank_aakGridFamily (by norm_num) (by norm_num)],
    hasDirectedExchange_aakGridFamily_of_le_four 2 (by norm_num)⟩

end Benchmark

end Papers.arxiv_2103_14358
