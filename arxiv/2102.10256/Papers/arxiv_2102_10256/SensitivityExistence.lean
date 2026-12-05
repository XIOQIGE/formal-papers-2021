module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.InteriorExistence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generalized Group Testing: Boundary Designs and Unified `H(f)` Existence

Boundary Bernoulli test designs at `q = 1 / (d + 1)` and `q = d / (d + 1)` and the unified
existence theorem bounding `min_{q ∈ (0, 1)} Γ̂(q)` by `376017 * H(f) * d * log₂(2n / ε)`.

## Main declarations

- **Boundary designs**: `one_sub_inv_pow_ge_exp_neg_one`, `reqTestsUpper_one_div_succ_le`,
  `reqTestsUpper_div_succ_le`.
- **Unified `H(f)` existence**: `exists_reqTestsUpper_le_intervalBeta`,
  `exists_reqTestsUpper_le_sensitivityParam`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{prop:existence_margin}`, `\eqref{eq:existence_margin_z}`,
  `\eqref{eq:existence_margin_d}`, `\eqref{eq:existence}` (`lem_existence_final.tex`,
  `proof_of_num_tests.tex`): `reqTestsUpper_one_div_succ_le`, `reqTestsUpper_div_succ_le`,
  `exists_reqTestsUpper_le_intervalBeta`, `exists_reqTestsUpper_le_sensitivityParam`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2102_10256

/-! ### Boundary designs and unified `H(f)` existence -/

/-- Monotonicity lower bound `(1 - 1 / (d + 1)) ^ d ≥ exp(-1)` for `1 ≤ d`. -/
theorem one_sub_inv_pow_ge_exp_neg_one {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (d : ℝ))]
  have h2 : (Real.exp (1 / (d : ℝ)))⁻¹ ≤ (1 + 1 / (d : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
  have h3 : (1 + 1 / (d : ℝ))⁻¹ = 1 - 1 / ((d : ℝ) + 1) := by
    field_simp [hd_pos.ne', (by linarith : (d : ℝ) + 1 ≠ 0)]; ring
  rw [← Real.exp_neg, h3] at h2
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h2 d
  rw [← Real.exp_nat_mul] at hpow
  have harg : (d : ℝ) * -(1 / (d : ℝ)) = -1 := by field_simp [hd_pos.ne']
  rwa [harg] at hpow

private lemma numerical_const_266_45 :
    (3606 / 100 : ℝ) * (Real.exp 1) ^ 2 ≤ 26645 / 100 := by
  have hexp : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : (Real.exp 1) ^ 2 ≤ (27182818286 / 10000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_nonneg 1) hexp.le 2
  linarith

/-- Boundary design bound at `q = 1 / (d + 1)` (`prop:existence_margin`(1)). -/
theorem reqTestsUpper_one_div_succ_le {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hf1 : f 0 < f 1) :
    reqTestsUpper f n d ε (1 / ((d : ℝ) + 1)) ≤
      (26645 / 100) / (f 1 - f 0) ^ 2 * d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq : 1 / ((d : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hf_lt : f 0 < f d := lt_of_lt_of_le hf1 (hf_mono hd)
  have hlog_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
    refine Real.logb_pos (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [one_lt_div hε.1]; linarith [hε.2]
  have hΔ_ge : Real.exp (-1) * (f 1 - f 0) ≤ itemInclSensitivity f d (1 / ((d : ℝ) + 1)) := by
    rw [itemInclSensitivity_eq_sum f hd (1 / ((d : ℝ) + 1))]
    have h0_mem : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
    have hterm := Finset.single_le_sum
      (f := fun j ↦ ((d - 1).choose j : ℝ) * (1 / ((d : ℝ) + 1)) ^ j *
        (1 - 1 / ((d : ℝ) + 1)) ^ (d - j) * (f (j + 1) - f j))
      (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hq.1.le _)) (pow_nonneg (sub_nonneg.mpr hq.2.le) _))
        (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))) h0_mem
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      zero_add] at hterm
    exact (mul_le_mul_of_nonneg_right (one_sub_inv_pow_ge_exp_neg_one hd)
      (sub_pos.mpr hf1).le).trans hterm
  have hΔ_sq : (Real.exp (-1) * (f 1 - f 0)) ^ 2 ≤
      (itemInclSensitivity f d (1 / ((d : ℝ) + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hΔ_ge 2
  have hq_ratio : (1 - 1 / ((d : ℝ) + 1)) / (1 / ((d : ℝ) + 1)) = (d : ℝ) := by
    field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
  refine (reqTestsUpper_le_3606 hd hn hf_mono hf_mem hf_lt hε hq).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
  calc (3606 / 100 : ℝ) * (1 - 1 / ((d : ℝ) + 1)) /
        ((1 / ((d : ℝ) + 1)) * (itemInclSensitivity f d (1 / ((d : ℝ) + 1))) ^ 2)
      = ((3606 / 100 : ℝ) * ((1 - 1 / ((d : ℝ) + 1)) / (1 / ((d : ℝ) + 1)))) /
          (itemInclSensitivity f d (1 / ((d : ℝ) + 1))) ^ 2 := by ring
    _ ≤ ((3606 / 100 : ℝ) * d) / (Real.exp (-1) * (f 1 - f 0)) ^ 2 := by
        rw [hq_ratio]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_sq
    _ = ((3606 / 100 : ℝ) * (Real.exp 1) ^ 2) / (f 1 - f 0) ^ 2 * d := by
        rw [Real.exp_neg, mul_pow, inv_pow]
        have hne : (Real.exp 1) ^ 2 * (f 1 - f 0) ^ 2 ≠ 0 :=
          mul_ne_zero (by positivity) (pow_ne_zero 2 (sub_pos.mpr hf1).ne')
        field_simp [hne]
    _ ≤ (26645 / 100) / (f 1 - f 0) ^ 2 * d := by
        refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
        exact div_le_div_of_nonneg_right numerical_const_266_45 (sq_nonneg _)

/-- Boundary design bound at `q = d / (d + 1)` (`prop:existence_margin`(2)). -/
theorem reqTestsUpper_div_succ_le {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hfd : f (d - 1) < f d) :
    reqTestsUpper f n d ε ((d : ℝ) / ((d : ℝ) + 1)) ≤
      (26645 / 100) / (f d - f (d - 1)) ^ 2 * d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq : (d : ℝ) / ((d : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hf_lt : f 0 < f d := lt_of_le_of_lt (hf_mono (Nat.zero_le _)) hfd
  have hlog_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
    refine Real.logb_pos (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [one_lt_div hε.1]; linarith [hε.2]
  have hΔ_ge : Real.exp (-1) / (d : ℝ) * (f d - f (d - 1)) ≤
      itemInclSensitivity f d ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [itemInclSensitivity_eq_sum f hd ((d : ℝ) / ((d : ℝ) + 1))]
    have hd1_mem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum
      (f := fun j ↦ ((d - 1).choose j : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) ^ j *
        (1 - (d : ℝ) / ((d : ℝ) + 1)) ^ (d - j) * (f (j + 1) - f j))
      (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hq.1.le _)) (pow_nonneg (sub_nonneg.mpr hq.2.le) _))
        (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))) hd1_mem
    have hsub1 : d - (d - 1) = 1 := by omega
    have hadd1 : d - 1 + 1 = d := by omega
    rw [Nat.choose_self, Nat.cast_one, one_mul, hsub1, pow_one, hadd1] at hterm
    have hpow_eq : ((d : ℝ) / ((d : ℝ) + 1)) ^ (d - 1) * (1 - (d : ℝ) / ((d : ℝ) + 1)) =
        (1 - 1 / ((d : ℝ) + 1)) ^ d / (d : ℝ) := by
      have h1 : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
        field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
      have h2 : 1 - (d : ℝ) / ((d : ℝ) + 1) = 1 / ((d : ℝ) + 1) := by
        field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
      rw [h1, h2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp only [Nat.add_sub_cancel, pow_succ]
      have hne : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [hpow_eq] at hterm
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (one_sub_inv_pow_ge_exp_neg_one hd) hd_pos.le)
      (sub_pos.mpr hfd).le).trans hterm
  have hΔ_sq : (Real.exp (-1) / (d : ℝ) * (f d - f (d - 1))) ^ 2 ≤
      (itemInclSensitivity f d ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hΔ_ge 2
  have hq_ratio : (1 - (d : ℝ) / ((d : ℝ) + 1)) / ((d : ℝ) / ((d : ℝ) + 1)) = 1 / (d : ℝ) := by
    field_simp [hd_pos.ne', (by linarith : (d : ℝ) + 1 ≠ 0)]; ring
  refine (reqTestsUpper_le_3606 hd hn hf_mono hf_mem hf_lt hε hq).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
  calc (3606 / 100 : ℝ) * (1 - (d : ℝ) / ((d : ℝ) + 1)) /
        (((d : ℝ) / ((d : ℝ) + 1)) * (itemInclSensitivity f d ((d : ℝ) / ((d : ℝ) + 1))) ^ 2)
      = ((3606 / 100 : ℝ) * ((1 - (d : ℝ) / ((d : ℝ) + 1)) / ((d : ℝ) / ((d : ℝ) + 1)))) /
          (itemInclSensitivity f d ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 := by ring
    _ ≤ ((3606 / 100 : ℝ) * (1 / (d : ℝ))) / (Real.exp (-1) / (d : ℝ) * (f d - f (d - 1))) ^ 2 := by
        rw [hq_ratio]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_sq
    _ = ((3606 / 100 : ℝ) * (Real.exp 1) ^ 2) / (f d - f (d - 1)) ^ 2 * d := by
        rw [Real.exp_neg, mul_pow, div_pow, inv_pow]
        have hne : (Real.exp 1) ^ 2 * (f d - f (d - 1)) ^ 2 * (d : ℝ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (sub_pos.mpr hfd).ne'))
            hd_pos.ne'
        field_simp [hne]
    _ ≤ (26645 / 100) / (f d - f (d - 1)) ^ 2 * d := by
        refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
        exact div_le_div_of_nonneg_right numerical_const_266_45 (sq_nonneg _)

/-- Unified interval existence bound over any `0 ≤ L < U ≤ d` with `f L < f U`. -/
theorem exists_reqTestsUpper_le_intervalBeta {f : ℕ → ℝ} {n d L U : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hLU : L < U) (hUd : U ≤ d) (hfLU : f L < f U) :
    ∃ qStar ∈ Set.Ioo ((L : ℝ) / d) ((U : ℝ) / d),
      reqTestsUpper f n d ε qStar ≤
        376017 / (intervalBeta d L U) ^ 2 * (((U : ℝ) - L) / (f U - f L)) ^ 2 *
          d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < intervalBeta d L U := intervalBeta_pos hLU hUd
  have hUL_pos : (0 : ℝ) < (U : ℝ) - L := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hf_pos : 0 < f U - f L := sub_pos.mpr hfLU
  have hlog_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
    refine Real.logb_pos (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [one_lt_div hε.1]; linarith [hε.2]
  have hβ_le_one_of_zero : L = 0 → intervalBeta d L U ≤ 1 := by
    rintro rfl; rw [intervalBeta_def]; simp only [Nat.cast_zero, zero_add, Real.sqrt_one]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le_one_of_d : U = d → intervalBeta d L U ≤ 1 := by
    rintro rfl; rw [intervalBeta_def]; simp only [Nat.sub_self, Nat.cast_zero, zero_add,
      Real.sqrt_one]
    exact (min_le_right _ _).trans (min_le_right _ _)
  by_cases hL0 : L = 0
  · subst hL0
    have hβ1 : (intervalBeta d 0 U) ^ 2 ≤ 1 := by
      have := hβ_le_one_of_zero rfl
      nlinarith only [hβ_pos, this]
    by_cases hU1 : U = 1
    · subst hU1
      rw [Nat.cast_zero, zero_div]
      refine ⟨1 / ((d : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
      · rw [Nat.cast_one]; exact div_lt_div_of_pos_left zero_lt_one hd_pos (by linarith)
      · refine (reqTestsUpper_one_div_succ_le hd hn hf_mono hf_mem hε hfLU).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
        refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
        simp only [Nat.cast_one, sub_zero, one_div]
        have h1 : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d 0 1) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ((f 1 - f 0)⁻¹))
    · have hU2 : 2 ≤ U := by omega
      by_cases hdU : d = U
      · subst hdU
        by_cases hd2 : d = 2
        · subst hd2
          by_cases hsplit : f 1 - f 0 ≤ f 2 - f 1
          · have hf12 : 0 < f 2 - f 1 := by linarith only [hfLU, hsplit]
            refine ⟨2 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
            have hq2 : (2 : ℝ) / ((2 : ℕ) + 1) = 2 / 3 := by norm_num
            refine (hq2 ▸ reqTestsUpper_div_succ_le hd hn hf_mono hf_mem hε
              (sub_pos.mp hf12)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            simp only [Nat.reduceSubDiff, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
            have hinv : ((f 2 - f 1) ^ 2)⁻¹ ≤ (2 / (f 2 - f 0)) ^ 2 := by
              rw [← one_div, div_pow,
                div_le_div_iff₀ (sq_pos_of_pos hf12) (sq_pos_of_pos hf_pos), one_mul]
              have : (f 2 - f 0) ^ 2 ≤ (2 * (f 2 - f 1)) ^ 2 :=
                pow_le_pow_left₀ hf_pos.le (by linarith only [hsplit]) 2
              linarith only [this]
            have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta 2 0 2) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
            rw [div_eq_mul_inv]
            exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
              (div_nonneg (by norm_num) (sq_nonneg _))
          · push Not at hsplit
            have hf01 : 0 < f 1 - f 0 := by linarith only [hfLU, hsplit]
            refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
            have hq1 : (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 := by norm_num
            refine (hq1 ▸ reqTestsUpper_one_div_succ_le hd hn hf_mono hf_mem hε
              (sub_pos.mp hf01)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            simp only [Nat.cast_ofNat, Nat.cast_zero, sub_zero]
            have hinv : ((f 1 - f 0) ^ 2)⁻¹ ≤ (2 / (f 2 - f 0)) ^ 2 := by
              rw [← one_div, div_pow,
                div_le_div_iff₀ (sq_pos_of_pos hf01) (sq_pos_of_pos hf_pos), one_mul]
              have : (f 2 - f 0) ^ 2 ≤ (2 * (f 1 - f 0)) ^ 2 :=
                pow_le_pow_left₀ hf_pos.le (by linarith only [hsplit]) 2
              linarith only [this]
            have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta 2 0 2) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
            rw [div_eq_mul_inv]
            exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
              (div_nonneg (by norm_num) (sq_nonneg _))
        · have hd3 : 3 ≤ d := by omega
          by_cases hc1 : f (d - 1) - f 1 ≤ ((d - 2 : ℕ) : ℝ) * (f 1 - f 0) ∧
              f d - f (d - 1) ≤ f 1 - f 0
          · have hf01 : 0 < f 1 - f 0 := by
              have h1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
              have h0 : 0 ≤ f 1 - f 0 := sub_nonneg.mpr (hf_mono (by omega))
              nlinarith only [hfLU, hc1.1, hc1.2, h1, h0]
            rw [Nat.cast_zero, zero_div, div_self hd_pos.ne']
            refine ⟨1 / ((d : ℝ) + 1), ⟨by positivity,
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            refine (reqTestsUpper_one_div_succ_le hd hn hf_mono hf_mem hε
              (sub_pos.mp hf01)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            simp only [sub_zero]
            have hd2_eq : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ d)
            have hsum : f d - f 0 ≤ (d : ℝ) * (f 1 - f 0) := by
              rw [hd2_eq] at hc1; linarith only [hc1.1, hc1.2]
            have hinv : ((f 1 - f 0) ^ 2)⁻¹ ≤ ((d : ℝ) / (f d - f 0)) ^ 2 := by
              rw [← one_div, div_pow,
                div_le_div_iff₀ (sq_pos_of_pos hf01) (sq_pos_of_pos hf_pos), one_mul]
              exact (pow_le_pow_left₀ hf_pos.le hsum 2).trans_eq (mul_pow _ _ 2)
            have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d 0 d) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
            rw [div_eq_mul_inv]
            exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
              (div_nonneg (by norm_num) (sq_nonneg _))
          · by_cases hc2 : ((d - 2 : ℕ) : ℝ) * (f 1 - f 0) ≤ f (d - 1) - f 1 ∧
                ((d - 2 : ℕ) : ℝ) * (f d - f (d - 1)) ≤ f (d - 1) - f 1
            · have hf1d : 0 < f (d - 1) - f 1 := by
                have h1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
                have h01 : 0 ≤ f 1 - f 0 := sub_nonneg.mpr (hf_mono (by omega))
                have h02 : 0 ≤ f d - f (d - 1) := sub_nonneg.mpr (hf_mono (by omega))
                nlinarith only [hfLU, hc2.1, hc2.2, h1, h01, h02]
              obtain ⟨qStar, hqMem, hqEx⟩ := exists_reqTestsUpper_le hd3 hn hf_mono hf_mem hε
                le_rfl (by omega : 1 < d - 1) le_rfl (sub_pos.mp hf1d)
              rw [Nat.cast_zero, zero_div, div_self hd_pos.ne']
              refine ⟨qStar, ⟨lt_of_le_of_lt (by positivity) hqMem.1,
                lt_of_lt_of_le hqMem.2 ((div_le_one hd_pos).mpr (Nat.cast_le.mpr (by omega)))⟩, ?_⟩
              refine hqEx.trans ?_
              refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
              refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
              have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              have hα_half : (1 / 2 : ℝ) * min (((d - 1 : ℕ) : ℝ) - (1 : ℕ))
                  (min (Real.sqrt (1 : ℕ)) (Real.sqrt ((d : ℝ) - (d - 1 : ℕ)))) = 1 / 2 := by
                rw [hd1_eq]; simp only [Nat.cast_one, Real.sqrt_one, sub_sub_cancel]
                have h2 : min ((d : ℝ) - 1 - 1) 1 = 1 :=
                  min_eq_right (by linarith [show (3 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd3])
                rw [min_self, h2]; norm_num
              rw [hα_half]
              have hd2_eq : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ d)
              have hsum : ((d : ℝ) - 2) * (f d - f 0) ≤ (d : ℝ) * (f (d - 1) - f 1) := by
                rw [hd2_eq] at hc2; linarith only [hc2.1, hc2.2]
              have hinv : (((d - 1 : ℕ) : ℝ) - (1 : ℕ)) / (f (d - 1) - f 1) ≤
                  ((d : ℝ) - (0 : ℕ)) / (f d - f 0) := by
                rw [hd1_eq]; simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
                rw [div_le_div_iff₀ hf1d hf_pos]
                have : ((d : ℝ) - 2) * (f d - f 0) = ((d : ℝ) - 1 - 1) * (f d - f 0) := by ring
                linarith only [hsum, this]
              have hinv_sq : ((((d - 1 : ℕ) : ℝ) - (1 : ℕ)) / (f (d - 1) - f 1)) ^ 2 ≤
                  (((d : ℝ) - (0 : ℕ)) / (f d - f 0)) ^ 2 :=
                pow_le_pow_left₀ (div_nonneg (by
                  rw [hd1_eq]; simp only [Nat.cast_one]
                  linarith [show (3 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd3]) hf1d.le) hinv 2
              have hconst : (3133475 / 100 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤
                  376017 / (intervalBeta d 0 d) ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
              rw [Nat.cast_zero, sub_zero] at hinv_sq
              simp only [sub_zero]
              exact mul_le_mul hconst hinv_sq (sq_nonneg _)
                (div_nonneg (by norm_num) (sq_nonneg _))
            · have hd2_eq : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ d)
              have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) - 2 := by
                have := show (3 : ℝ) ≤ d from Nat.ofNat_le_cast.mpr hd3
                linarith only [this]
              have h01 : 0 ≤ f 1 - f 0 := sub_nonneg.mpr (hf_mono (by omega))
              have h1d : 0 ≤ f (d - 1) - f 1 := sub_nonneg.mpr (hf_mono (by omega))
              have hdd : 0 ≤ f d - f (d - 1) := sub_nonneg.mpr (hf_mono (by omega))
              have hrel : f (d - 1) - f 1 ≤ ((d : ℝ) - 2) * (f d - f (d - 1)) ∧
                  f 1 - f 0 ≤ f d - f (d - 1) := by
                rw [hd2_eq] at hc1 hc2
                by_cases h1 : ((d : ℝ) - 2) * (f d - f (d - 1)) < f (d - 1) - f 1
                · have h2 : f (d - 1) - f 1 < ((d : ℝ) - 2) * (f 1 - f 0) := by
                    by_contra! hle; exact hc2 ⟨hle, h1.le⟩
                  have h3 : f d - f (d - 1) < f 1 - f 0 := by nlinarith only [hd2_ge1, h1, h2]
                  exfalso; exact hc1 ⟨h2.le, h3.le⟩
                · push Not at h1
                  have h2 : f 1 - f 0 ≤ f d - f (d - 1) := by
                    by_contra! hlt
                    have h3 : f (d - 1) - f 1 ≤ ((d : ℝ) - 2) * (f 1 - f 0) :=
                      h1.trans (mul_le_mul_of_nonneg_left hlt.le (by linarith only [hd2_ge1]))
                    exact hc1 ⟨h3, hlt.le⟩
                  exact ⟨h1, h2⟩
              have hfd_pos : 0 < f d - f (d - 1) := by
                nlinarith only [hfLU, hd2_ge1, hrel.1, hrel.2]
              rw [Nat.cast_zero, zero_div, div_self hd_pos.ne']
              refine ⟨(d : ℝ) / ((d : ℝ) + 1), ⟨by positivity,
                (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
              refine (reqTestsUpper_div_succ_le hd hn hf_mono hf_mem hε
                (sub_pos.mp hfd_pos)).trans ?_
              refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
              refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
              simp only [sub_zero]
              have hsum : f d - f 0 ≤ (d : ℝ) * (f d - f (d - 1)) := by
                linarith only [hrel.1, hrel.2]
              have hinv : ((f d - f (d - 1)) ^ 2)⁻¹ ≤ ((d : ℝ) / (f d - f 0)) ^ 2 := by
                rw [← one_div, div_pow,
                  div_le_div_iff₀ (sq_pos_of_pos hfd_pos) (sq_pos_of_pos hf_pos), one_mul]
                exact (pow_le_pow_left₀ hf_pos.le hsum 2).trans_eq (mul_pow _ _ 2)
              have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d 0 d) ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
              rw [div_eq_mul_inv]
              exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
                (div_nonneg (by norm_num) (sq_nonneg _))
      · have hUd_sub : U ≤ d - 1 := by omega
        have hd3 : 3 ≤ d := by omega
        by_cases hsplit : ((U - 1 : ℕ) : ℝ) * (f 1 - f 0) ≤ f U - f 1
        · have hf1U : 0 < f U - f 1 := by
            have h1 : (1 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            have h0 : 0 ≤ f 1 - f 0 := sub_nonneg.mpr (hf_mono (by omega))
            nlinarith only [hfLU, hsplit, h1, h0]
          obtain ⟨qStar, hqMem, hqEx⟩ := exists_reqTestsUpper_le hd3 hn hf_mono hf_mem hε
            le_rfl (by omega : 1 < U) hUd_sub (sub_pos.mp hf1U)
          rw [Nat.cast_zero, zero_div]
          refine ⟨qStar, ⟨lt_of_le_of_lt (by positivity) hqMem.1, hqMem.2⟩, ?_⟩
          refine hqEx.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
          refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
          have hα_half : (1 / 2 : ℝ) * min ((U : ℝ) - (1 : ℕ))
              (min (Real.sqrt (1 : ℕ)) (Real.sqrt ((d : ℝ) - U))) = 1 / 2 := by
            simp only [Nat.cast_one, Real.sqrt_one]
            have h1 : (1 : ℝ) ≤ (U : ℝ) - 1 := by
              have := show (2 : ℝ) ≤ U from Nat.ofNat_le_cast.mpr hU2
              linarith only [this]
            have h2 : (1 : ℝ) ≤ (d : ℝ) - U := by
              have h : ((U + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
              push_cast at h; linarith only [h]
            have hsq2 : 1 ≤ Real.sqrt ((d : ℝ) - U) := by
              rw [Real.le_sqrt (by norm_num) (by linarith only [h2])]; linarith only [h2]
            rw [min_eq_left hsq2, min_eq_right h1]; norm_num
          rw [hα_half]
          have hU1_eq : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_one]
          have hsum : ((U : ℝ) - 1) * (f U - f 0) ≤ (U : ℝ) * (f U - f 1) := by
            rw [hU1_eq] at hsplit; linarith only [hsplit]
          have hinv : ((U : ℝ) - (1 : ℕ)) / (f U - f 1) ≤ ((U : ℝ) - (0 : ℕ)) / (f U - f 0) := by
            simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
            rwa [div_le_div_iff₀ hf1U hf_pos]
          have hinv_sq : (((U : ℝ) - (1 : ℕ)) / (f U - f 1)) ^ 2 ≤
              (((U : ℝ) - (0 : ℕ)) / (f U - f 0)) ^ 2 :=
            pow_le_pow_left₀
              (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : 1 ≤ U))) hf1U.le) hinv 2
          have hconst : (3133475 / 100 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤
              376017 / (intervalBeta d 0 U) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
          rw [Nat.cast_zero, sub_zero] at hinv_sq
          simp only [sub_zero]
          exact mul_le_mul hconst hinv_sq (sq_nonneg _)
            (div_nonneg (by norm_num) (sq_nonneg _))
        · push Not at hsplit
          have hU1_eq : ((U - 1 : ℕ) : ℝ) = (U : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_one]
          have hU1_ge1 : (1 : ℝ) ≤ (U : ℝ) - 1 := by
            have := show (2 : ℝ) ≤ U from Nat.ofNat_le_cast.mpr hU2
            linarith only [this]
          have hf01 : 0 < f 1 - f 0 := by nlinarith only [hfLU, hsplit, hU1_eq, hU1_ge1]
          rw [Nat.cast_zero, zero_div]
          refine ⟨1 / ((d : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
          · calc 1 / ((d : ℝ) + 1) < 1 / (d : ℝ) :=
                  div_lt_div_of_pos_left zero_lt_one hd_pos (by linarith)
              _ ≤ (U : ℝ) / d := div_le_div_of_nonneg_right
                  (by exact_mod_cast (by omega : 1 ≤ U)) hd_pos.le
          · refine (reqTestsUpper_one_div_succ_le hd hn hf_mono hf_mem hε
              (sub_pos.mp hf01)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            simp only [sub_zero]
            have hsum : f U - f 0 ≤ (U : ℝ) * (f 1 - f 0) := by
              rw [hU1_eq] at hsplit; linarith only [hsplit]
            have hinv : ((f 1 - f 0) ^ 2)⁻¹ ≤ ((U : ℝ) / (f U - f 0)) ^ 2 := by
              rw [← one_div, div_pow,
                div_le_div_iff₀ (sq_pos_of_pos hf01) (sq_pos_of_pos hf_pos), one_mul]
              exact (pow_le_pow_left₀ hf_pos.le hsum 2).trans_eq (mul_pow _ _ 2)
            have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d 0 U) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
            rw [div_eq_mul_inv]
            exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
              (div_nonneg (by norm_num) (sq_nonneg _))
  · by_cases hdU : d = U
    · subst hdU
      have hβ1 : (intervalBeta d L d) ^ 2 ≤ 1 := by
        have := hβ_le_one_of_d rfl
        nlinarith only [hβ_pos, this]
      have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      by_cases hLd1 : L = d - 1
      · subst hLd1
        rw [div_self hd_pos.ne']
        refine ⟨(d : ℝ) / ((d : ℝ) + 1), ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        · rw [hd1_eq, div_lt_div_iff₀ hd_pos (by linarith)]
          nlinarith only [hd_pos]
        · refine (reqTestsUpper_div_succ_le hd hn hf_mono hf_mem hε hfLU).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
          refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
          rw [hd1_eq, show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring, one_div]
          have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d (d - 1) d) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
          rw [div_eq_mul_inv, ← inv_pow]
          exact mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
      · have hLd2 : L ≤ d - 2 := by omega
        have hd3 : 3 ≤ d := by omega
        by_cases hsplit : ((d - 1 - L : ℕ) : ℝ) * (f d - f (d - 1)) ≤ f (d - 1) - f L
        · have hfd1 : 0 < f (d - 1) - f L := by
            have h1 : (1 : ℝ) ≤ ((d - 1 - L : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            have h0 : 0 ≤ f d - f (d - 1) := sub_nonneg.mpr (hf_mono (by omega))
            nlinarith only [hfLU, hsplit, h1, h0]
          obtain ⟨qStar, hqMem, hqEx⟩ := exists_reqTestsUpper_le hd3 hn hf_mono hf_mem hε
            (by omega : 1 ≤ L) (by omega : L < d - 1) le_rfl (sub_pos.mp hfd1)
          refine ⟨qStar, ⟨hqMem.1, lt_of_lt_of_le hqMem.2
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd_pos.le)⟩, ?_⟩
          refine hqEx.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
          refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
          have hα_half : (1 / 2 : ℝ) * min (((d - 1 : ℕ) : ℝ) - L)
              (min (Real.sqrt L) (Real.sqrt ((d : ℝ) - (d - 1 : ℕ)))) = 1 / 2 := by
            rw [hd1_eq, show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring, Real.sqrt_one]
            have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 - L := by
              have h : ((L + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
              push_cast at h; linarith only [h]
            have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (by omega)
            have hsqL : 1 ≤ Real.sqrt L := by
              rw [Real.le_sqrt (by norm_num) (by linarith only [hL1])]; linarith only [hL1]
            rw [min_eq_right hsqL, min_eq_right h1]; norm_num
          rw [hα_half]
          have hsub_eq : ((d - 1 - L : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) - L :=
            Nat.cast_sub (by omega : L ≤ d - 1)
          have hsum : (((d - 1 : ℕ) : ℝ) - L) * (f d - f L) ≤
              ((d : ℝ) - L) * (f (d - 1) - f L) := by
            rw [hsub_eq] at hsplit
            rw [hd1_eq] at hsplit ⊢; linarith only [hsplit]
          have hinv : (((d - 1 : ℕ) : ℝ) - L) / (f (d - 1) - f L) ≤
              ((d : ℝ) - L) / (f d - f L) := by
            rwa [div_le_div_iff₀ hfd1 hf_pos]
          have hinv_sq : ((((d - 1 : ℕ) : ℝ) - L) / (f (d - 1) - f L)) ^ 2 ≤
              (((d : ℝ) - L) / (f d - f L)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by
              have h : ((L + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
              push_cast at h; rw [hd1_eq]; linarith only [h]) hfd1.le) hinv 2
          have hconst : (3133475 / 100 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤
              376017 / (intervalBeta d L d) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
          exact mul_le_mul hconst hinv_sq (sq_nonneg _)
            (div_nonneg (by norm_num) (sq_nonneg _))
        · push Not at hsplit
          have hsub_eq : ((d - 1 - L : ℕ) : ℝ) = (d : ℝ) - 1 - L := by
            rw [Nat.cast_sub (by omega : L ≤ d - 1), hd1_eq]
          have hsub_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 - L := by
            have h : ((L + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at h; linarith only [h]
          have hfd_pos : 0 < f d - f (d - 1) := by nlinarith only [hfLU, hsplit, hsub_eq, hsub_ge1]
          rw [div_self hd_pos.ne']
          refine ⟨(d : ℝ) / ((d : ℝ) + 1), ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          · calc (L : ℝ) / d ≤ ((d - 1 : ℕ) : ℝ) / d :=
                  div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd_pos.le
              _ < (d : ℝ) / ((d : ℝ) + 1) := by
                  rw [hd1_eq, div_lt_div_iff₀ hd_pos (by linarith)]
                  nlinarith only [hd_pos]
          · refine (reqTestsUpper_div_succ_le hd hn hf_mono hf_mem hε
              (sub_pos.mp hfd_pos)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            have hsum : f d - f L ≤ ((d : ℝ) - L) * (f d - f (d - 1)) := by
              rw [hsub_eq] at hsplit; linarith only [hsplit]
            have hinv : ((f d - f (d - 1)) ^ 2)⁻¹ ≤ (((d : ℝ) - L) / (f d - f L)) ^ 2 := by
              rw [← one_div, div_pow,
                div_le_div_iff₀ (sq_pos_of_pos hfd_pos) (sq_pos_of_pos hf_pos), one_mul]
              exact (pow_le_pow_left₀ hf_pos.le hsum 2).trans_eq (mul_pow _ _ 2)
            have hconst : (26645 / 100 : ℝ) ≤ 376017 / (intervalBeta d L d) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]; linarith only [hβ1]
            rw [div_eq_mul_inv]
            exact mul_le_mul hconst hinv (inv_nonneg.mpr (sq_nonneg _))
              (div_nonneg (by norm_num) (sq_nonneg _))
    · have hL1 : 1 ≤ L := by omega
      have hUd_sub : U ≤ d - 1 := by omega
      have hd3 : 3 ≤ d := by omega
      obtain ⟨qStar, hqMem, hqEx⟩ :=
        exists_reqTestsUpper_le hd3 hn hf_mono hf_mem hε hL1 hLU hUd_sub hfLU
      refine ⟨qStar, hqMem, hqEx.trans ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
      refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      set α := (1 / 2 : ℝ) * min ((U : ℝ) - L) (min (Real.sqrt L) (Real.sqrt ((d : ℝ) - U)))
      have hα_pos : 0 < α := by
        have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
        have hdU_pos : (0 : ℝ) < (d : ℝ) - U := by
          have h : ((U + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at h; linarith only [h]
        dsimp [α]; exact mul_pos (by norm_num) (lt_min hUL_pos
          (lt_min (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hdU_pos)))
      have hβ_le : intervalBeta d L U ≤ 2 * Real.sqrt 2 * α := by
        rw [intervalBeta_def]
        have hsq2 : 1 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have h1 : (U : ℝ) - L ≤ Real.sqrt 2 * ((U : ℝ) - L) :=
          le_mul_of_one_le_left hUL_pos.le hsq2
        have h2 : Real.sqrt ((L : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt L := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ L from Nat.one_le_cast.mpr hL1])
        have h3 : Real.sqrt (((d - U : ℕ) : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt ((d : ℝ) - U) := by
          rw [← Real.sqrt_mul (by norm_num), Nat.cast_sub hUd]
          have hdU1 : (1 : ℝ) ≤ (d : ℝ) - U := by
            have h : ((U + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at h; linarith only [h]
          exact Real.sqrt_le_sqrt (by linarith only [hdU1])
        have hmin : min ((U : ℝ) - L)
            (min (Real.sqrt ((L : ℝ) + 1)) (Real.sqrt (((d - U : ℕ) : ℝ) + 1))) ≤
            Real.sqrt 2 * min ((U : ℝ) - L) (min (Real.sqrt L) (Real.sqrt ((d : ℝ) - U))) := by
          rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg 2),
            mul_min_of_nonneg _ _ (Real.sqrt_nonneg 2)]
          exact le_min ((min_le_left _ _).trans h1)
            (le_min (((min_le_right _ _).trans (min_le_left _ _)).trans h2)
              (((min_le_right _ _).trans (min_le_right _ _)).trans h3))
        dsimp [α]; linarith only [hmin]
      have hsq_le : (intervalBeta d L U) ^ 2 ≤ 8 * α ^ 2 := by
        calc (intervalBeta d L U) ^ 2 ≤ (2 * Real.sqrt 2 * α) ^ 2 :=
              pow_le_pow_left₀ hβ_pos.le hβ_le 2
          _ = 4 * (Real.sqrt 2) ^ 2 * α ^ 2 := by ring
          _ = 8 * α ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      rw [div_le_div_iff₀ (sq_pos_of_pos hα_pos) (sq_pos_of_pos hβ_pos)]
      have : (3133475 / 100 : ℝ) * (intervalBeta d L U) ^ 2 ≤
          (3133475 / 100 : ℝ) * (8 * α ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      nlinarith only [this, sq_nonneg α]

/-- Existence of a Bernoulli design `q* ∈ (0, 1)` achieving
`Γ̂(q*) ≤ 376017 * H(f) * d * log₂(2n / ε)` (`prop:existence_final`, `eq:existence`). -/
theorem exists_reqTestsUpper_le_sensitivityParam {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) :
    ∃ qStar ∈ Set.Ioo (0 : ℝ) 1,
      reqTestsUpper f n d ε qStar ≤
        376017 * sensitivityParam f d * d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨L, U, hLU, hUd, hfLU, hH⟩ := exists_lt_sensitivityParam_eq hd hf_mono hf_lt
  obtain ⟨qStar, hqMem, hqBound⟩ :=
    exists_reqTestsUpper_le_intervalBeta hn hf_mono hf_mem hε hLU hUd hfLU
  have hqIoo : qStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hd_pos.le) hqMem.1,
      lt_of_lt_of_le hqMem.2 ((div_le_one hd_pos).mpr (Nat.cast_le.mpr hUd))⟩
  refine ⟨qStar, hqIoo, hqBound.trans_eq ?_⟩
  rw [hH]
  ring

end Papers.arxiv_2102_10256
