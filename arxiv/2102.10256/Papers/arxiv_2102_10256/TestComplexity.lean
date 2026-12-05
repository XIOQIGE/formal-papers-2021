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

public import Papers.arxiv_2102_10256.SensitivityExistence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generalized Group Testing: Design-Parameter Range, Robustness, and Complexity

Localization of `q*`, perturbation stability of `Γ(q)`, test-count upper bound, computable
rational grid-search approximation with `O(d⁷ log² d)` bit-operation complexity, and
step-counting Bernoulli decoding with `O(n H(f) d log(n / ε))` complexity under standard Lean
axioms.

## Source correspondence (`arXiv:2102.10256`)
- `lem:q_range` (`lem_q_range.tex`): `optDesignProb_mem_range`.
- `lem:fT_error` (`lem_fT_error.tex`): `reqTests_approx_le`.
- `thm:main`(b), (c), (d) (`main_results.tex`, `proof_of_q_complexity.tex`):
  `reqTests_ceil_le`, `designGridSize`, `designGridProb`, `approxOptDesignProb`,
  `reqTests_approxOptDesignProb_le`, `bitLen`, `approxOptDesignProbRatWithCost`,
  `approxOptDesignProbRat`, `approxOptDesignProbRat_mem_Ioo`,
  `reqTests_approxOptDesignProbRat_le`, `approxOptDesignProbRat_bitCost_le_of_commonDen`,
  `approxOptDesignProbRat_bitCost_le`, `bernoulliDecodeWithSteps`, `bernoulliDecodeWithSteps_fst`,
  `bernoulliDecodeWithSteps_snd`, `bernoulliDecodeWithSteps_snd_le`,
  `bernoulliDecodeWithSteps_complexity_le`, `bernoulliDecodeWithSteps_complexity_approx_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10256

open Set
open scoped BigOperators

noncomputable section

/-! ### Localization of the optimal Bernoulli test-design probability -/

private lemma binom_weights_sum_one (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
  have h := add_pow p (1 - p) m; rw [add_sub_cancel, one_pow] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm
private lemma logb_two_mul_div_pos {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo 0 1) :
    0 < Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_pos (by norm_num) (by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; rw [one_lt_div hε.1]; linarith [hε.2])
private lemma reqTests_nonneg {f : ℕ → ℝ} {n d : ℕ} {ε r : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) : 0 ≤ reqTests f n d ε r := by
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hr,
    reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hr]
  have := logb_two_mul_div_pos hn hε; have := sub_pos.mpr hr.2
  have := itemInclSensitivity_pos hd hf_mono hf_lt hr
  have := minTestSensitivity_pos hd hf_mono hf_mem hf_lt hr; have := hr.1; positivity
private lemma itemInclSensitivity_le_gap {f : ℕ → ℝ} {d : ℕ} {q : ℝ} (hd : 1 ≤ d)
    (hf_mono : Monotone f) (hq : q ∈ Set.Ioo 0 1) :
    itemInclSensitivity f d q ≤ (1 - q) * (f d - f 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [itemInclSensitivity_eq_sum f hd q]; simp only [Nat.add_sub_cancel]
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m + 1 - j) * (f (j + 1) - f j) =
      (1 - q) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * (f (j + 1) - f j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show m + 1 - j = (m - j) + 1 by have := Finset.mem_range.mp hj; omega, pow_succ]; ring
  rw [hsplit]; refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hq.2.le)
  refine (Finset.sum_le_sum (g := fun j ↦ 1 * (f (j + 1) - f j)) fun j hj ↦ ?_).trans_eq
    (by simp only [one_mul]; exact Finset.sum_range_sub f (m + 1))
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hq.1.le k)) (pow_nonneg (sub_nonneg.mpr hq.2.le) (m - k))) hj).trans_eq
      (binom_weights_sum_one m q)) (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))

/-- Localization `q* ∈ (1 / (376017 d³), 1 - 1 / (376017 d³))` (`lem:q_range`). -/
theorem optDesignProb_mem_range {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    optDesignProb f d ∈
      Set.Ioo (1 / (376017 * (d : ℝ) ^ 3)) (1 - 1 / (376017 * (d : ℝ) ^ 3)) := by
  set q := optDesignProb f d; have hq := optDesignProb_mem_Ioo f d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hf_pos : 0 < f d - f 0 := sub_pos.mpr hf_lt
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlog_pos : 0 < Real.logb 2 (2 * (1 : ℝ) / (1 / 2)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  obtain ⟨qStar, hqStar_mem, hqStar_ub⟩ := exists_reqTestsUpper_le_intervalBeta (f := f)
    (n := 1) (d := d) (L := 0) (U := d) (ε := 1 / 2) le_rfl hf_mono hf_mem h12 hd le_rfl hf_lt
  have hβ_one : intervalBeta d 0 d = 1 := by
    rw [intervalBeta_def]; simp only [Nat.cast_zero, zero_add, sub_zero, Nat.sub_self,
      Real.sqrt_one, min_self]; exact min_eq_right (Nat.one_le_cast.mpr hd)
  have hub : reqTestsUpper f 1 d (1 / 2) q ≤
      376017 * (d : ℝ) ^ 3 / (f d - f 0) ^ 2 * Real.logb 2 (2 * (1 : ℝ) / (1 / 2)) :=
    (reqTestsUpper_optDesignProb_le hd le_rfl hf_mono hf_mem hf_lt h12
      (by simpa [Nat.cast_zero, zero_div, div_self hd_pos.ne'] using hqStar_mem)).trans
      (hqStar_ub.trans_eq (by
        rw [hβ_one, show ((d : ℝ) - (0 : ℕ)) = (d : ℝ) by simp, one_pow, div_one, div_pow,
          Nat.cast_one]; ring))
  have hΔ_pos := itemInclSensitivity_pos hd hf_mono hf_lt hq
  have hΔ_sq : (itemInclSensitivity f d q) ^ 2 ≤ (1 - q) ^ 2 * (f d - f 0) ^ 2 :=
    (pow_le_pow_left₀ hΔ_pos.le (itemInclSensitivity_le_gap hd hf_mono hq) 2).trans_eq
      (mul_pow _ _ 2)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hlb : (2704 / 75 : ℝ) / (q * (1 - q) * (f d - f 0) ^ 2) *
      Real.logb 2 (2 * (1 : ℝ) / (1 / 2)) ≤ reqTestsUpper f 1 d (1 / 2) q := by
    rw [reqTestsUpper_eq 1 (1 / 2) hd hf_mono hf_mem hf_lt hq]; simp only [Nat.cast_one]
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
    rw [div_le_div_iff₀ (mul_pos (mul_pos hq.1 h1q_pos) (sq_pos_of_pos hf_pos))
      (mul_pos hq.1 (sq_pos_of_pos hΔ_pos))]
    nlinarith only [mul_le_mul_of_nonneg_left hΔ_sq hq.1.le,
      show (2704 / 75 : ℝ) * (q * ((1 - q) ^ 2 * (f d - f 0) ^ 2)) =
        (2704 / 75 : ℝ) * (1 - q) * (q * (1 - q) * (f d - f 0) ^ 2) by ring]
  have hchain := le_of_mul_le_mul_right (hlb.trans hub) hlog_pos
  have hd3_pos : 0 < 376017 * (d : ℝ) ^ 3 := by positivity
  by_contra hnot
  have hprod_le : q * (1 - q) ≤ 1 / (376017 * (d : ℝ) ^ 3) := by
    rcases not_and_or.mp (fun h ↦ hnot h) with hle | hge <;>
      [have := not_lt.mp hle; have := not_lt.mp hge] <;> nlinarith only [hq.1, hq.2, this]
  rw [div_le_div_iff₀ (mul_pos (mul_pos hq.1 h1q_pos) (sq_pos_of_pos hf_pos))
    (sq_pos_of_pos hf_pos)] at hchain
  nlinarith only [hchain, mul_le_mul_of_nonneg_right ((le_div_iff₀' hd3_pos).mp hprod_le)
    (sq_nonneg (f d - f 0)), sq_pos_of_pos hf_pos]

/-! ### Perturbation stability of `Γ(q)` near `q*` -/

private lemma one_sub_inv_pow_two_mul_sub_one_ge {d : ℕ} (hd : 2 ≤ d) :
    (1 / 8 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ (2 * d - 1) := by
  by_cases hd14 : d < 14
  · interval_cases d <;> norm_num
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd14_real : (14 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr (by omega)
    have hbase : Real.exp (-1) ≤ (1 - 1 / (d : ℝ)) ^ (d - 1) := by
      have := one_sub_inv_pow_ge_exp_neg_one (by omega : 1 ≤ d - 1)
      rwa [show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring] at this
    rw [show 2 * d - 1 = (d - 1) + (d - 1) + 1 by omega, pow_add, pow_add, pow_one]
    have hlin : (13 / 14 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hd_pos]; linarith
    have hexp_neg : (10000000000 / 27182818286 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact (by norm_num : (10000000000 / 27182818286 : ℝ) =
        1 / (27182818286 / 10000000000)).trans_le
        (one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have := mul_le_mul (mul_self_le_mul_self (by norm_num) (hexp_neg.trans hbase))
      hlin (by norm_num) (by positivity); linarith
private lemma one_add_inv_pow_pred_le_exp {d : ℕ} (hd : 1 ≤ d) :
    (1 + 1 / (d : ℝ)) ^ (d - 1) ≤ Real.exp 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (1 / (d : ℝ))] :
      1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ))) (d - 1)).trans ?_
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
  rw [mul_one_div, div_le_one hd_pos]; exact Nat.cast_le.mpr (Nat.sub_le d 1)
private lemma minTestSensitivity_approx_le {f : ℕ → ℝ} {d : ℕ} {q qhat : ℝ} (hd : 1 ≤ d)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) (hqhat : qhat ∈ Set.Ioo 0 1)
    (hq_up : qhat ≤ q * (1 + 1 / (d : ℝ))) (h1q_up : 1 - qhat ≤ (1 - q) * (1 + 1 / (d : ℝ))) :
    minTestSensitivity f d qhat ≤ Real.exp 2 * minTestSensitivity f d q := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (d : ℝ) := by linarith [show (0 : ℝ) < 1 / d by positivity]
  have hexp_sq : (1 + 1 / (d : ℝ)) ^ (d - 1) * (1 + 1 / (d : ℝ)) ^ (d - 1) ≤ Real.exp 2 :=
    (mul_self_le_mul_self (by positivity) (one_add_inv_pow_pred_le_exp hd)).trans_eq
      (by rw [← Real.exp_add]; norm_num)
  have hsum_step : ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) →
      ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * qhat ^ j * (1 - qhat) ^ (d - 1 - j) * g j ≤
      Real.exp 2 * ∑ j ∈ Finset.range d,
        ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - 1 - j) * g j := fun g hg ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ d - 1 := by have := Finset.mem_range.mp hj; omega
    have hq_p : qhat ^ j ≤ q ^ j * (1 + 1 / (d : ℝ)) ^ (d - 1) :=
      (pow_le_pow_left₀ hqhat.1.le hq_up j).trans ((mul_pow _ _ j).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge1 hj_le) (pow_nonneg hq.1.le j)))
    have h1q_p : (1 - qhat) ^ (d - 1 - j) ≤ (1 - q) ^ (d - 1 - j) * (1 + 1 / (d : ℝ)) ^ (d - 1) :=
      (pow_le_pow_left₀ (sub_nonneg.mpr hqhat.2.le) h1q_up _).trans ((mul_pow _ _ _).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge1 (by omega))
          (pow_nonneg (sub_nonneg.mpr hq.2.le) _)))
    have hmon : qhat ^ j * (1 - qhat) ^ (d - 1 - j) ≤
        Real.exp 2 * (q ^ j * (1 - q) ^ (d - 1 - j)) :=
      ((mul_le_mul hq_p h1q_p (pow_nonneg (sub_nonneg.mpr hqhat.2.le) _)
        (mul_nonneg (pow_nonneg hq.1.le _) (by positivity))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hexp_sq
          (mul_nonneg (pow_nonneg hq.1.le j) (pow_nonneg (sub_nonneg.mpr hq.2.le) (d - 1 - j))))
    exact (show _ = ((d - 1).choose j : ℝ) * (qhat ^ j * (1 - qhat) ^ (d - 1 - j)) * g j by
      ring).trans_le ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmon
        (Nat.cast_nonneg _)) (hg j)).trans_eq (by ring))
  have hQ_sub : ∀ p : ℝ, 1 - itemExclPosProbDef f d p =
      ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (d - 1 - j) * (1 - f j) :=
    fun p ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; conv_lhs => rw [← binom_weights_sum_one m p]
      rw [itemExclPosProbDef_def, Nat.add_sub_cancel, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [minTestSensitivity_def, minTestSensitivity_def, mul_min_of_nonneg _ _ (Real.exp_nonneg 2)]
  exact min_le_min (hsum_step (fun j ↦ f (j + 1)) fun j ↦ (hf_mem (j + 1)).1)
    (by rw [hQ_sub qhat, hQ_sub q]; exact hsum_step (fun j ↦ 1 - f j) fun j ↦
      sub_nonneg.mpr (hf_mem j).2)

/-- Perturbation stability `Γ(q̂) ≤ 64 e² Γ(q*)` for `|q̂ - q*| ≤ 1 / (376017 d⁴)`
(`lem:fT_error`). -/
theorem reqTests_approx_le {f : ℕ → ℝ} {n d : ℕ} {ε qhat : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) (hqhat : |qhat - optDesignProb f d| ≤ 1 / (376017 * (d : ℝ) ^ 4)) :
    reqTests f n d ε qhat ≤ 64 * Real.exp 2 * reqTests f n d ε (optDesignProb f d) := by
  set q := optDesignProb f d; set ς := 1 / (376017 * (d : ℝ) ^ 4)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq_rng := optDesignProb_mem_range hd hf_mono hf_mem hf_lt
  have hς_eq : ς * (d : ℝ) = 1 / (376017 * (d : ℝ) ^ 3) := by dsimp [ς]; field_simp [hd_pos.ne']
  have hς_lt_q : ς * (d : ℝ) < q := hς_eq ▸ hq_rng.1
  have hς_lt_1q : ς * (d : ℝ) < 1 - q := hς_eq ▸ (by linarith [hq_rng.2])
  have hς_q : ς ≤ q / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hς_lt_q.le
  have hς_1q : ς ≤ (1 - q) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hς_lt_1q.le
  obtain ⟨hqhat_lo, hqhat_hi⟩ := abs_sub_le_iff.mp hqhat
  have hq := optDesignProb_mem_Ioo f d
  have hq0 : 0 < q := hq.1; have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hς_pos : 0 < ς := by dsimp [ς]; positivity
  have hqhat_Ioo : qhat ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hqhat0 : 0 < qhat := hqhat_Ioo.1; have h1qhat : 0 < 1 - qhat := sub_pos.mpr hqhat_Ioo.2
  have hpmin_le := minTestSensitivity_approx_le hd hf_mem hq hqhat_Ioo
    (by linarith [show q * (1 + 1 / (d : ℝ)) = q + q / d by ring, hς_q, hqhat_lo])
    (by linarith [show (1 - q) * (1 + 1 / (d : ℝ)) = 1 - q + (1 - q) / d by ring, hς_1q, hqhat_hi])
  have hlog_pos := logb_two_mul_div_pos hn hε
  have hratio_le : (1 / 64 : ℝ) * ((q / (1 - q)) * (itemInclSensitivity f d q) ^ 2) ≤
      (qhat / (1 - qhat)) * (itemInclSensitivity f d qhat) ^ 2 := by
    by_cases hd1 : d = 1
    · subst hd1
      have hΔ1 : ∀ p : ℝ, itemInclSensitivity f 1 p = (1 - p) * (f 1 - f 0) := fun p ↦ by
        rw [itemInclSensitivity_eq_sum f le_rfl p, Finset.sum_range_one]; simp
      rw [hΔ1 q, hΔ1 qhat,
        show (q / (1 - q)) * ((1 - q) * (f 1 - f 0)) ^ 2 = (q * (1 - q)) * (f 1 - f 0) ^ 2 by
          field_simp [h1q.ne'],
        show (qhat / (1 - qhat)) * ((1 - qhat) * (f 1 - f 0)) ^ 2 =
          (qhat * (1 - qhat)) * (f 1 - f 0) ^ 2 by field_simp [h1qhat.ne']]
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hopt1 := reqTestsUpper_optDesignProb_le le_rfl le_rfl hf_mono hf_mem hf_lt hhalf hhalf
      rw [reqTestsUpper_eq 1 (1 / 2) le_rfl hf_mono hf_mem hf_lt hq,
        reqTestsUpper_eq 1 (1 / 2) le_rfl hf_mono hf_mem hf_lt hhalf, hΔ1 q, hΔ1 (1 / 2)] at hopt1
      simp only [Nat.cast_one] at hopt1
      have hopt1' := le_of_mul_le_mul_right hopt1 (Real.logb_pos (by norm_num) (by norm_num))
      have hf10 : 0 < f 1 - f 0 := sub_pos.mpr hf_lt
      rw [div_le_div_iff₀ (mul_pos hq0 (sq_pos_of_pos (mul_pos h1q hf10)))
        (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos (by norm_num) hf10)))] at hopt1'
      have hq1q_ge : (1 / 4 : ℝ) ≤ q * (1 - q) :=
        by nlinarith only [hopt1', mul_pos h1q (sq_pos_of_pos hf10)]
      have : (1 / 4 : ℝ) ≤ q := by nlinarith only [hq1q_ge, hq0, h1q]
      have : (1 / 4 : ℝ) ≤ 1 - q := by nlinarith only [hq1q_ge, hq0, h1q]
      rw [show ς = 1 / 376017 by dsimp [ς]; norm_num] at hqhat_lo hqhat_hi
      have hm := mul_le_mul (by linarith : (1 / 8 : ℝ) ≤ qhat)
        (by linarith : (1 / 8 : ℝ) ≤ 1 - qhat) (by norm_num) hqhat0.le
      nlinarith only [hm, show q * (1 - q) ≤ 1 by nlinarith only [hq0, h1q], sq_nonneg (f 1 - f 0)]
    · have hd2 : 2 ≤ d := by omega
      set r := 1 - 1 / (d : ℝ)
      set S : ℝ → ℝ := fun p ↦ ∑ j ∈ Finset.range d,
        ((d - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (d - 1 - j) * (f (j + 1) - f j)
      have hr_pos : 0 < r := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (Nat.ofNat_le_cast.mpr hd2)
        dsimp [r]; linarith
      have hr_le1 : r ≤ 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / d by positivity]
      have hqhat_ge : q * r ≤ qhat := by
        dsimp [r]; linarith [show q * (1 - 1 / (d : ℝ)) = q - q / d by ring, hς_q, hqhat_hi]
      have h1qhat_ge : (1 - q) * r ≤ 1 - qhat := by
        dsimp [r]; linarith [show (1 - q) * (1 - 1 / (d : ℝ)) = 1 - q - (1 - q) / d by ring,
          hς_1q, hqhat_lo]
      have hsum_ge : r ^ (d - 1) * r ^ (d - 1) * S q ≤ S qhat := by
        dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ d - 1 := by have := Finset.mem_range.mp hj; omega
        have hq_p : q ^ j * r ^ (d - 1) ≤ qhat ^ j :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hj_le)
            (pow_nonneg hq0.le j)).trans ((mul_pow q r j).symm.trans_le
            (pow_le_pow_left₀ (by positivity) hqhat_ge j))
        have h1q_p : (1 - q) ^ (d - 1 - j) * r ^ (d - 1) ≤ (1 - qhat) ^ (d - 1 - j) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega))
            (pow_nonneg h1q.le _)).trans ((mul_pow (1 - q) r _).symm.trans_le
            (pow_le_pow_left₀ (by positivity) h1qhat_ge _))
        exact (show _ = ((d - 1).choose j : ℝ) * ((q ^ j * r ^ (d - 1)) *
            ((1 - q) ^ (d - 1 - j) * r ^ (d - 1))) * (f (j + 1) - f j) by ring).trans_le
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hq_p h1q_p (by positivity) (pow_nonneg hqhat0.le j))
            (Nat.cast_nonneg _)) (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))).trans_eq (by ring))
      have hΔ_id : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
          (p / (1 - p)) * (itemInclSensitivity f d p) ^ 2 = p * (1 - p) * (S p) ^ 2 := fun p hp ↦ by
        rw [itemInclSensitivity_eq_sum f hd p, show ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) *
            p ^ j * (1 - p) ^ (d - j) * (f (j + 1) - f j) = (1 - p) * S p by
          dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [show d - j = (d - 1 - j) + 1 by have := Finset.mem_range.mp hj; omega, pow_succ]
          ring]; field_simp [(sub_pos.mpr hp.2).ne']
      rw [hΔ_id q hq, hΔ_id qhat hqhat_Ioo]
      have hsum_nn : 0 ≤ S q := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
          (pow_nonneg h1q.le _)) (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))
      have hsq_ge : (r ^ (d - 1) * r ^ (d - 1)) ^ 2 * (S q) ^ 2 ≤ (S qhat) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by positivity) hsum_nn) hsum_ge 2
      have houter_ge : (q * (1 - q)) * (r * r) ≤ qhat * (1 - qhat) :=
        (mul_le_mul hqhat_ge h1qhat_ge (by positivity) hqhat0.le).trans_eq' (by ring)
      have hr64 : (1 / 64 : ℝ) ≤ (r * r) * (r ^ (d - 1) * r ^ (d - 1)) ^ 2 := by
        rw [← show r ^ (2 * d - 1) * r ^ (2 * d - 1) = (r * r) * (r ^ (d - 1) * r ^ (d - 1)) ^ 2 by
          rw [← pow_add, show (2 * d - 1) + (2 * d - 1) = 2 + 4 * (d - 1) by omega]; ring]
        nlinarith only [one_sub_inv_pow_two_mul_sub_one_ge hd2]
      exact (mul_le_mul_of_nonneg_right hr64 (by positivity)).trans
        ((mul_le_mul houter_ge hsq_ge (by positivity) (by positivity)).trans_eq' (by ring))
  have hupper_le : reqTestsUpper f n d ε qhat ≤ 64 * reqTestsUpper f n d ε q := by
    rw [reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hqhat_Ioo,
      reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
    have hΔ_q := itemInclSensitivity_pos hd hf_mono hf_lt hq
    have hΔ_qhat := itemInclSensitivity_pos hd hf_mono hf_lt hqhat_Ioo
    have hfrac : (1 - qhat) / (qhat * (itemInclSensitivity f d qhat) ^ 2) ≤
        64 * ((1 - q) / (q * (itemInclSensitivity f d q) ^ 2)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hqhat0 (sq_pos_of_pos hΔ_qhat))
        (mul_pos hq0 (sq_pos_of_pos hΔ_q))]
      rw [show (q / (1 - q)) * (itemInclSensitivity f d q) ^ 2 =
          (q * (itemInclSensitivity f d q) ^ 2) / (1 - q) by ring,
        show (qhat / (1 - qhat)) * (itemInclSensitivity f d qhat) ^ 2 =
          (qhat * (itemInclSensitivity f d qhat) ^ 2) / (1 - qhat) by ring,
        ← mul_div_assoc, div_le_div_iff₀ h1q h1qhat] at hratio_le; linarith only [hratio_le]
    exact (show _ = (2704 / 75 : ℝ) * ((1 - qhat) / (qhat * itemInclSensitivity f d qhat ^ 2)) *
      Real.logb 2 (2 * (n : ℝ) / ε) by ring).trans_le ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 2704 / 75))
        hlog_pos.le).trans_eq (by ring))
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hqhat_Ioo,
    reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq]
  have hpmin_q_pos := minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq
  have hup_nn : 0 ≤ reqTestsUpper f n d ε qhat := by
    rw [reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hqhat_Ioo]
    have := itemInclSensitivity_pos hd hf_mono hf_lt hqhat_Ioo; positivity
  exact (mul_le_mul hpmin_le hupper_le hup_nn (by positivity)).trans_eq (by ring)

/-! ### Test-count upper bound, grid-search design, and decoding complexity -/

/-- Test-count upper bound `⌈Γ(q*)⌉ ≤ 376017 P_min(q*) H(f) d log₂(2n / ε) + 1 ≤
376017 H(f) d log₂(2n / ε) + 1` (`thm:main`(b), `eq:thm:T:ub`, `eq:T:ub:Pmin`). -/
theorem reqTests_ceil_le {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) :
    (Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
      376017 * minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d *
        d * Real.logb 2 (2 * (n : ℝ) / ε) + 1 ∧
    (Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
      376017 * sensitivityParam f d * d * Real.logb 2 (2 * (n : ℝ) / ε) + 1 := by
  set q := optDesignProb f d; have hq := optDesignProb_mem_Ioo f d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hlog_pos := logb_two_mul_div_pos hn hε
  obtain ⟨qStar, hqStar_mem, hqStar_le⟩ :=
    exists_reqTestsUpper_le_sensitivityParam hd hn hf_mono hf_mem hf_lt hε
  have hceil := (Nat.ceil_lt_add_one (reqTests_nonneg hd hn hf_mono hf_mem hf_lt hε hq)).le
  have hΓ_le : reqTests f n d ε q ≤
      376017 * minTestSensitivity f d q * sensitivityParam f d *
        d * Real.logb 2 (2 * (n : ℝ) / ε) := by
    rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq]
    exact (mul_le_mul_of_nonneg_left ((reqTestsUpper_optDesignProb_le hd hn hf_mono hf_mem hf_lt
      hε hqStar_mem).trans hqStar_le)
        (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq).le).trans_eq
      (by ring)
  have hH_pos := sensitivityParam_pos hd hf_mono hf_lt
  have hΓ_le' : 376017 * minTestSensitivity f d q * sensitivityParam f d *
      d * Real.logb 2 (2 * (n : ℝ) / ε) ≤
      376017 * sensitivityParam f d * d * Real.logb 2 (2 * (n : ℝ) / ε) :=
    (show _ = minTestSensitivity f d q * (376017 * sensitivityParam f d * d *
      Real.logb 2 (2 * (n : ℝ) / ε)) by ring).trans_le ((mul_le_mul_of_nonneg_right
        (minTestSensitivity_le_one hd hf_mono hf_mem hq) (by positivity)).trans_eq (one_mul _))
  exact ⟨by linarith only [hceil, hΓ_le], by linarith only [hceil, hΓ_le, hΓ_le']⟩

/-- Number of uniform grid candidates `376017 * d ^ 4 - 1` searched to approximate `q*`. -/
@[expose] def designGridSize (d : ℕ) : ℕ := 376017 * d ^ 4 - 1
lemma designGridSize_def (d : ℕ) : designGridSize d = 376017 * d ^ 4 - 1 := rfl
/-- `j`-th grid candidate probability `j / (376017 * d ^ 4)` for `j ∈ {1, ..., 376017 d⁴ - 1}`. -/
@[expose] def designGridProb (d j : ℕ) : ℝ := (j : ℝ) / (376017 * (d : ℝ) ^ 4)
lemma designGridProb_def (d j : ℕ) : designGridProb d j = (j : ℝ) / (376017 * (d : ℝ) ^ 4) := rfl
private lemma designGrid_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (Finset.Icc 1 (designGridSize d)).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := Nat.one_le_pow 4 d hd; rw [designGridSize_def]; omega⟩⟩

/-- Grid-search approximation `q̂_global` minimizing `Γ(j / (376017 d⁴))` over
`j ∈ {1, ..., 376017 d⁴ - 1}` (`thm:main`(c)). -/
@[expose] def approxOptDesignProb (f : ℕ → ℝ) (d : ℕ) : ℝ := by
  classical exact if h : (Finset.Icc 1 (designGridSize d)).Nonempty then
    (designGridProb d (Finset.exists_min_image (Finset.Icc 1 (designGridSize d))
      (fun j ↦ reqTests f 1 d (1 / 2) (designGridProb d j)) h).choose)
  else 1 / 2
lemma approxOptDesignProb_def (f : ℕ → ℝ) (d : ℕ) : approxOptDesignProb f d = by
    classical exact if h : (Finset.Icc 1 (designGridSize d)).Nonempty then
      (designGridProb d (Finset.exists_min_image (Finset.Icc 1 (designGridSize d))
        (fun j ↦ reqTests f 1 d (1 / 2) (designGridProb d j)) h).choose)
    else 1 / 2 := rfl

/-- `approxOptDesignProb f d` always lies in `(0, 1)`. -/
theorem approxOptDesignProb_mem_Ioo (f : ℕ → ℝ) (d : ℕ) :
    approxOptDesignProb f d ∈ Set.Ioo (0 : ℝ) 1 := by
  classical rw [approxOptDesignProb_def]
  by_cases h : (Finset.Icc 1 (designGridSize d)).Nonempty
  · rw [dite_eq_left h]
    obtain ⟨j₀, hj₀⟩ := id h; obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj₀
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hd0 ↦ by
      have : 1 ≤ designGridSize d := hj1.trans hjN; rw [designGridSize_def, hd0] at this; omega)
    obtain ⟨hj_ge1, hj_leN⟩ := Finset.mem_Icc.mp (Finset.exists_min_image
      (Finset.Icc 1 (designGridSize d)) (fun j ↦ reqTests f 1 d (1 / 2) (designGridProb d j))
      h).choose_spec.1
    rw [designGridProb_def]
    refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) (by positivity),
      (div_lt_one (by positivity)).mpr ?_⟩
    have hsz : designGridSize d = 376017 * d ^ 4 - 1 := rfl
    exact_mod_cast (show _ < 376017 * d ^ 4 by omega)
  · rw [dite_eq_right h]; exact ⟨by norm_num, by norm_num⟩

private lemma exists_gridIdx_approx {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ < 376017 * d ^ 4 ∧
      |designGridProb d j₀ - optDesignProb f d| ≤ 1 / (376017 * (d : ℝ) ^ 4) := by
  set q := optDesignProb f d; have hq0 : 0 < q := (optDesignProb_mem_Ioo f d).1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hq_rng := optDesignProb_mem_range hd hf_mono hf_mem hf_lt
  set M : ℝ := 376017 * (d : ℝ) ^ 4; have hM_pos : 0 < M := by dsimp [M]; positivity
  have hMq_gt : (d : ℝ) < M * q := by
    linarith only [mul_lt_mul_of_pos_left hq_rng.1 hM_pos,
      show M * (1 / (376017 * (d : ℝ) ^ 3)) = (d : ℝ) by dsimp [M]; field_simp [hd_pos.ne']]
  have hMq_lt : M * q < M - (d : ℝ) := by
    linarith only [mul_lt_mul_of_pos_left hq_rng.2 hM_pos,
      show M * (1 - 1 / (376017 * (d : ℝ) ^ 3)) = M - (d : ℝ) by dsimp [M]; field_simp [hd_pos.ne']]
  refine ⟨Nat.floor (M * q), Nat.le_floor (by exact_mod_cast le_trans hd_ge1 hMq_gt.le), ?_, ?_⟩
  · rw [Nat.floor_lt (mul_pos hM_pos hq0).le]
    linarith only [hMq_lt,
      show ((376017 * d ^ 4 : ℕ) : ℝ) = M by dsimp [M]; push_cast; ring, hd_ge1]
  · have hfl_le := Nat.floor_le (mul_pos hM_pos hq0).le
    have hfl_lt := Nat.lt_floor_add_one (M * q); rw [designGridProb_def, abs_sub_le_iff]
    refine ⟨by rw [sub_le_iff_le_add, div_le_iff₀ hM_pos, add_mul, one_div_mul_cancel hM_pos.ne']
               linarith only [hfl_le, show M * q = q * M by ring], ?_⟩
    have h2 : (q - 1 / M) * M ≤ (Nat.floor (M * q) : ℝ) := by
      rw [sub_mul, one_div_mul_cancel hM_pos.ne']
      linarith only [hfl_lt, show M * q = q * M by ring]
    linarith only [(le_div_iff₀ hM_pos).mpr h2]

/-- Grid-search approximation achieves `Γ(q̂_global) ≤ 64 e² Γ(q*)` (`thm:main`(c)). -/
theorem reqTests_approxOptDesignProb_le {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo 0 1) :
    reqTests f n d ε (approxOptDesignProb f d) ≤
      64 * Real.exp 2 * reqTests f n d ε (optDesignProb f d) := by
  classical
  obtain ⟨j₀, hj₀_ge1, hj₀_lt, hdist⟩ := exists_gridIdx_approx hd hf_mono hf_mem hf_lt
  have hne := designGrid_nonempty hd
  have hmin_ref : reqTests f 1 d (1 / 2) (approxOptDesignProb f d) ≤
      reqTests f 1 d (1 / 2) (designGridProb d j₀) := by
    rw [approxOptDesignProb_def, dite_eq_left hne]
    exact (Finset.exists_min_image (Finset.Icc 1 (designGridSize d))
      (fun j ↦ reqTests f 1 d (1 / 2) (designGridProb d j)) hne).choose_spec.2 j₀
      (Finset.mem_Icc.mpr ⟨hj₀_ge1, by rw [designGridSize_def]; omega⟩)
  have hlog4_pos : 0 < Real.logb 2 (2 * (1 : ℝ) / (1 / 2)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hlogn_pos := logb_two_mul_div_pos hn hε
  have hscale : ∀ p ∈ Set.Ioo (0 : ℝ) 1, reqTests f n d ε p =
      reqTests f 1 d (1 / 2) p *
        (Real.logb 2 (2 * (n : ℝ) / ε) / Real.logb 2 (2 * (1 : ℝ) / (1 / 2))) := fun p hp ↦ by
    rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hp,
      reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hp,
      reqTests_eq_minTestSensitivity_mul_reqTestsUpper 1 (1 / 2) hd hf_mono hf_mem hf_lt hp,
      reqTestsUpper_eq 1 (1 / 2) hd hf_mono hf_mem hf_lt hp]; simp only [Nat.cast_one]
    set L4 := Real.logb 2 (2 * (1 : ℝ) / (1 / 2)); field_simp [hlog4_pos.ne']
  have hj₀_Ioo : designGridProb d j₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [designGridProb_def]
    exact ⟨div_pos (Nat.cast_pos.mpr (by omega)) (by positivity),
      (div_lt_one (by positivity)).mpr (by exact_mod_cast hj₀_lt)⟩
  exact (show reqTests f n d ε (approxOptDesignProb f d) ≤
      reqTests f n d ε (designGridProb d j₀) by
    rw [hscale _ (approxOptDesignProb_mem_Ioo f d), hscale _ hj₀_Ioo]
    exact mul_le_mul_of_nonneg_right hmin_ref (div_nonneg hlogn_pos.le hlog4_pos.le)).trans
    (reqTests_approx_le hd hn hf_mono hf_mem hf_lt hε hdist)

end

/-! ### Computable rational grid-search algorithm and `O(d⁷ log² d)` bit complexity -/

/-- Binary bit-length `⌊log₂ n⌋ + 1` of a natural number `n` (with `bitLen 0 = 1`). -/
@[expose] def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1
lemma bitLen_def (n : ℕ) : bitLen n = Nat.log 2 n + 1 := rfl
private lemma bitLen_pos (n : ℕ) : 1 ≤ bitLen n := Nat.succ_le_succ (Nat.zero_le _)
private lemma bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1
private lemma bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  by_cases hab : a * b = 0
  · rw [hab, bitLen_def, Nat.log_zero_right]; have := bitLen_pos a; have := bitLen_pos b; omega
  · refine Nat.log_lt_of_lt_pow hab ?_
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self one_lt_two a)
      (Nat.lt_pow_succ_log_self one_lt_two b)
private lemma bitLen_pow_le (a k : ℕ) : bitLen (a ^ k) ≤ k * bitLen a + 1 := by
  induction k with
  | zero => simp [bitLen_def]
  | succ k ih =>
    rw [pow_succ]; have := bitLen_mul_le (a ^ k) a
    exact (show _ ≤ k * bitLen a + 1 + bitLen a by omega).trans_eq (by ring)
private def addBitCost (a b : ℕ) : ℕ := max (bitLen a) (bitLen b) + 1
private def mulBitCost (a b : ℕ) : ℕ := (bitLen a + 1) * (bitLen b + 1)
private abbrev divBitCost := mulBitCost
private def zAddBitCost (a b : ℤ) : ℕ := addBitCost a.natAbs b.natAbs
private def zMulBitCost (a b : ℤ) : ℕ := mulBitCost a.natAbs b.natAbs
private lemma mulBitCost_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    mulBitCost a b ≤ mulBitCost a' b' :=
  Nat.mul_le_mul (Nat.add_le_add_right (bitLen_mono ha) 1)
    (Nat.add_le_add_right (bitLen_mono hb) 1)
private lemma mulBitCost_le_sq {a b K W : ℕ} (ha : a ≤ K) (hb : b ≤ K) (hW : bitLen K + 1 ≤ W) :
    mulBitCost a b ≤ W ^ 2 :=
  (mulBitCost_mono ha hb).trans (by rw [sq]; exact Nat.mul_le_mul hW hW)
private lemma zAddBitCost_le_sq {a b : ℤ} {K W : ℕ} (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K)
    (hW : bitLen K + 1 ≤ W) : zAddBitCost a b ≤ W ^ 2 :=
  (show addBitCost a.natAbs b.natAbs ≤ W by
    simp only [addBitCost]; have := bitLen_mono ha; have := bitLen_mono hb; omega).trans
    (by rw [sq]; exact Nat.le_mul_of_pos_right W (by have := bitLen_pos K; omega))
private def binomRowAux (m : ℕ) : ℕ → ℕ × List ℕ × ℕ
  | 0 => (1, [1], 0)
  | k + 1 => let st := binomRowAux m k; let prod := st.1 * (m - k); let next := prod / (k + 1)
    (next, next :: st.2.1, st.2.2 + mulBitCost st.1 (m - k) + divBitCost prod (k + 1))
private lemma binomRowAux_val (m : ℕ) :
    ∀ k ≤ m, (binomRowAux m k).1 = m.choose k ∧
      (binomRowAux m k).2.1 = (List.range (k + 1)).reverse.map (m.choose ·) := by
  intro k hk; induction k with
  | zero => simp [binomRowAux]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hnext : (binomRowAux m k).1 * (m - k) / (k + 1) = m.choose (k + 1) := by
      rw [h1, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    exact ⟨hnext, by simp only [binomRowAux, hnext, h2, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons]⟩
private lemma binomRowAux_cost_le (m W : ℕ) (hm : m + bitLen m + 2 ≤ W) :
    ∀ k ≤ m, (binomRowAux m k).2.2 ≤ k * (2 * W ^ 2) := by
  intro k hk; induction k with
  | zero => simp [binomRowAux]
  | succ k ih =>
    have h1 := (binomRowAux_val m k (by omega)).1; have hih := ih (by omega)
    have hbc : bitLen (m.choose k) ≤ m + 1 :=
      (bitLen_mono ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose m))).trans_eq
        (by rw [bitLen_def, Nat.log_pow one_lt_two])
    have hbm1 := bitLen_mono (Nat.sub_le m k); have hbm2 := bitLen_mono (by omega : k + 1 ≤ m)
    have hbprod := (bitLen_mul_le (m.choose k) (m - k)).trans (Nat.add_le_add hbc hbm1)
    have : mulBitCost (m.choose k) (m - k) ≤ W ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have : divBitCost (m.choose k * (m - k)) (k + 1) ≤ W ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [binomRowAux, h1]
    exact (show _ ≤ k * (2 * W ^ 2) + 2 * W ^ 2 by omega).trans_eq (by ring)
private def powersAux (base : ℕ) : ℕ → ℕ × List ℕ × ℕ
  | 0 => (1, [1], 0)
  | k + 1 => let st := powersAux base k
    (st.1 * base, (st.1 * base) :: st.2.1, st.2.2 + mulBitCost st.1 base)
private lemma powersAux_val (base : ℕ) :
    ∀ k, (powersAux base k).1 = base ^ k ∧
      (powersAux base k).2.1 = (List.range (k + 1)).reverse.map (base ^ ·) := by
  intro k; induction k with
  | zero => simp [powersAux]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨by simp [powersAux, h1, pow_succ], by
      simp only [powersAux, h1, h2, ← pow_succ, List.range_succ, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons]⟩
private lemma powersAux_cost_le (base k W : ℕ) (hW : k * bitLen base + 2 ≤ W) :
    (powersAux base k).2.2 ≤ k * W ^ 2 := by
  suffices ∀ r ≤ k, (powersAux base r).2.2 ≤ r * W ^ 2 from this k le_rfl
  intro r hr; induction r with
  | zero => simp [powersAux]
  | succ r ih =>
    have h1 := (powersAux_val base r).1; have := bitLen_pow_le base r
    have := Nat.mul_le_mul_right (bitLen base) (by omega : r ≤ k)
    have := Nat.mul_le_mul_right (bitLen base) (by omega : 1 ≤ k)
    have : mulBitCost (base ^ r) base ≤ W ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have := ih (by omega); simp only [powersAux, h1]
    exact (show _ ≤ r * W ^ 2 + W ^ 2 by omega).trans_eq (by ring)
private def commonDenAux (f : ℕ → ℚ) : ℕ → ℕ × ℕ
  | 0 => ((f 0).den, 0)
  | k + 1 => let st := commonDenAux f k; let d' := (f (k + 1)).den
    (Nat.lcm st.1 d',
      st.2 + divBitCost st.1 d' + mulBitCost st.1 d' + divBitCost (st.1 * d') (Nat.gcd st.1 d'))
private lemma commonDenAux_pos (f : ℕ → ℚ) : ∀ d, 0 < (commonDenAux f d).1
  | 0 => (f 0).pos
  | k + 1 => Nat.lcm_pos (commonDenAux_pos f k) (f (k + 1)).pos
private lemma commonDenAux_dvd (f : ℕ → ℚ) : ∀ d k, k ≤ d → (f k).den ∣ (commonDenAux f d).1 := by
  intro d; induction d with
  | zero => intro k hk; obtain rfl : k = 0 := (by omega); exact dvd_rfl
  | succ d ih =>
    intro k hk; by_cases hkd : k ≤ d
    · exact dvd_trans (ih k hkd) (Nat.dvd_lcm_left _ _)
    · obtain rfl : k = d + 1 := (by omega); exact Nat.dvd_lcm_right _ _
private lemma commonDenAux_dvd_of_forall (f : ℕ → ℚ) {d D_f : ℕ}
    (hD : ∀ k ≤ d, (f k).den ∣ D_f) : (commonDenAux f d).1 ∣ D_f := by
  induction d with
  | zero => exact hD 0 le_rfl
  | succ d ih => exact Nat.lcm_dvd (ih fun k hk ↦ hD k (by omega)) (hD (d + 1) le_rfl)
private lemma commonDenAux_cost_le (f : ℕ → ℚ) (d W : ℕ)
    (hW : bitLen (commonDenAux f d).1 + 1 ≤ W) : (commonDenAux f d).2 ≤ d * (4 * W ^ 2) := by
  set D := (commonDenAux f d).1; have hD_pos := commonDenAux_pos f d
  suffices ∀ k ≤ d, (commonDenAux f k).2 ≤ k * (4 * W ^ 2) from this d le_rfl
  intro k hk; induction k with
  | zero => simp [commonDenAux]
  | succ k ih =>
    have := ih (by omega)
    have hst_le : (commonDenAux f k).1 ≤ D := Nat.le_of_dvd hD_pos
      (commonDenAux_dvd_of_forall f fun r hr ↦ commonDenAux_dvd f d r (by omega))
    have hd'_le : (f (k + 1)).den ≤ D :=
      Nat.le_of_dvd hD_pos (commonDenAux_dvd f d (k + 1) (by omega))
    have hg_le := (Nat.gcd_le_left (f (k + 1)).den (commonDenAux_pos f k)).trans hst_le
    have := mulBitCost_le_sq hst_le hd'_le hW
    have : mulBitCost ((commonDenAux f k).1 * (f (k + 1)).den)
        (Nat.gcd (commonDenAux f k).1 (f (k + 1)).den) ≤ 2 * W ^ 2 := by
      have := bitLen_mul_le (commonDenAux f k).1 (f (k + 1)).den
      have := bitLen_mono hst_le; have := bitLen_mono hd'_le; have := bitLen_mono hg_le
      exact (Nat.mul_le_mul (by omega : _ ≤ 2 * W) (by omega : _ ≤ W)).trans_eq (by ring)
    simp only [commonDenAux, divBitCost]
    exact (show _ ≤ k * (4 * W ^ 2) + 4 * W ^ 2 by omega).trans_eq (by ring)
private def scaledNumsAux (f : ℕ → ℚ) (D : ℕ) : ℕ → List ℤ × ℕ
  | 0 => let q := D / (f 0).den
    ([(f 0).num * (q : ℤ)], divBitCost D (f 0).den + zMulBitCost (f 0).num (q : ℤ))
  | k + 1 => let st := scaledNumsAux f D k; let q := D / (f (k + 1)).den
    ((f (k + 1)).num * (q : ℤ) :: st.1,
      st.2 + divBitCost D (f (k + 1)).den + zMulBitCost (f (k + 1)).num (q : ℤ))
private lemma scaledNumsAux_val (f : ℕ → ℚ) (D : ℕ) :
    ∀ k, (scaledNumsAux f D k).1 =
      (List.range (k + 1)).reverse.map (fun r ↦ (f r).num * ((D / (f r).den : ℕ) : ℤ)) := by
  intro k; induction k with
  | zero => simp [scaledNumsAux]
  | succ k ih =>
    simp only [scaledNumsAux, ih, List.range_succ, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons]
private lemma rat_num_natAbs_le_den {q : ℚ} (hq : q ∈ Set.Icc (0 : ℚ) 1) :
    q.num.natAbs ≤ q.den ∧ 0 ≤ q.num := by
  have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
  have h0 : 0 ≤ q.num := by
    have hq0 : (0 : ℚ) ≤ (q.num : ℚ) / (q.den : ℚ) := by rw [Rat.num_div_den]; exact hq.1
    exact_mod_cast (div_nonneg_iff.mp hq0).elim (·.1) fun h ↦ absurd h.2 (not_le.mpr hden_pos)
  have h1 : q.num ≤ (q.den : ℤ) := by
    have hq1 : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by rw [Rat.num_div_den]; exact hq.2
    exact_mod_cast (div_le_one hden_pos).mp hq1
  exact ⟨by omega, h0⟩
private lemma scaledNumsAux_cost_le {f : ℕ → ℚ} {d D W : ℕ}
    (hf_mem : ∀ k ≤ d, f k ∈ Set.Icc (0 : ℚ) 1) (hD_pos : 0 < D)
    (hD_dvd : ∀ k ≤ d, (f k).den ∣ D) (hW : bitLen D + 1 ≤ W) :
    (scaledNumsAux f D d).2 ≤ (d + 1) * (2 * W ^ 2) := by
  have hstep : ∀ k ≤ d, divBitCost D (f k).den +
      zMulBitCost (f k).num ((D / (f k).den : ℕ) : ℤ) ≤ 2 * W ^ 2 := fun k hk ↦ by
    have hdk := Nat.le_of_dvd hD_pos (hD_dvd k hk); have := mulBitCost_le_sq le_rfl hdk hW
    have : zMulBitCost (f k).num ((D / (f k).den : ℕ) : ℤ) ≤ W ^ 2 := by
      rw [zMulBitCost, Int.natAbs_natCast]
      exact mulBitCost_le_sq ((rat_num_natAbs_le_den (hf_mem k hk)).1.trans hdk)
        (Nat.div_le_self D _) hW
    simp only [divBitCost]; omega
  suffices ∀ k ≤ d, (scaledNumsAux f D k).2 ≤ (k + 1) * (2 * W ^ 2) from this d le_rfl
  intro k hk; induction k with
  | zero => simpa [scaledNumsAux] using hstep 0 (by omega)
  | succ k ih =>
    have := ih (by omega); have := hstep (k + 1) hk; simp only [scaledNumsAux]
    exact (show _ ≤ (k + 1) * (2 * W ^ 2) + 2 * W ^ 2 by omega).trans_eq (by ring)
private def evalSumsLoop :
    List ℕ → List ℕ → List ℕ → List ℤ → List ℤ → ℤ → ℤ → ℕ → ℤ × ℤ × ℕ
  | c :: cs, jp :: jps, mp :: mps, aq :: aqs, ap :: aps, accQ, accP, cost =>
    let jm := jp * mp; let w := c * jm; let tQ := (w : ℤ) * aq; let tP := (w : ℤ) * ap
    let stepCost := mulBitCost jp mp + mulBitCost c jm +
      zMulBitCost (w : ℤ) aq + zMulBitCost (w : ℤ) ap + zAddBitCost accQ tQ + zAddBitCost accP tP
    evalSumsLoop cs jps mps aqs aps (accQ + tQ) (accP + tP) (cost + stepCost)
  | _, _, _, _, _, accQ, accP, cost => (accQ, accP, cost)
private lemma evalSumsLoop_map_val {α : Type*} (l : List α) (fc fjp fmp : α → ℕ)
    (faq fap : α → ℤ) (accQ accP : ℤ) (cost : ℕ) :
    (evalSumsLoop (l.map fc) (l.map fjp) (l.map fmp) (l.map faq) (l.map fap)
      accQ accP cost).1 =
      accQ + (l.map fun x ↦ ((fc x * (fjp x * fmp x) : ℕ) : ℤ) * faq x).sum ∧
    (evalSumsLoop (l.map fc) (l.map fjp) (l.map fmp) (l.map faq) (l.map fap)
      accQ accP cost).2.1 =
      accP + (l.map fun x ↦ ((fc x * (fjp x * fmp x) : ℕ) : ℤ) * fap x).sum := by
  induction l generalizing accQ accP cost with
  | nil => simp [evalSumsLoop]
  | cons x xs ih =>
    simp only [List.map_cons, evalSumsLoop, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (accQ + ((fc x * (fjp x * fmp x) : ℕ) : ℤ) * faq x)
      (accP + ((fc x * (fjp x * fmp x) : ℕ) : ℤ) * fap x) _
    exact ⟨by linarith, by linarith⟩
private lemma evalSumsLoop_bound_and_cost (cs jps mps : List ℕ) (aqs aps : List ℤ)
    (accQ accP : ℤ) (cost B D T K W : ℕ) (hW : bitLen K + 1 ≤ W)
    (hB : B ≤ K) (hB2 : B * B ≤ K) (hB3 : B * (B * B) ≤ K) (hD : D ≤ K)
    (hT : B * (B * B) * D ≤ T) (hTK : T ≤ K)
    (hc : ∀ c ∈ cs, c ≤ B) (hjp : ∀ x ∈ jps, x ≤ B) (hmp : ∀ x ∈ mps, x ≤ B)
    (haq : ∀ a ∈ aqs, a.natAbs ≤ D) (hap : ∀ a ∈ aps, a.natAbs ≤ D)
    (haccQ : accQ.natAbs + cs.length * T ≤ K) (haccP : accP.natAbs + cs.length * T ≤ K) :
    let res := evalSumsLoop cs jps mps aqs aps accQ accP cost
    res.1.natAbs ≤ K ∧ res.2.1.natAbs ≤ K ∧ res.2.2 ≤ cost + cs.length * (6 * W ^ 2) := by
  induction cs generalizing jps mps aqs aps accQ accP cost with
  | nil =>
    simp only [evalSumsLoop, List.length_nil, zero_mul, add_zero] at *; exact ⟨haccQ, haccP, le_rfl⟩
  | cons c cs ih =>
    have htriv : accQ.natAbs ≤ K ∧ accP.natAbs ≤ K ∧
        cost ≤ cost + (c :: cs).length * (6 * W ^ 2) := ⟨by omega, by omega, Nat.le_add_right _ _⟩
    rcases jps with _ | ⟨jp, jps⟩; · exact htriv
    rcases mps with _ | ⟨mp, mps⟩; · exact htriv
    rcases aqs with _ | ⟨aq, aqs⟩; · exact htriv
    rcases aps with _ | ⟨ap, aps⟩; · exact htriv
    have hc0 := hc c (List.mem_cons_self ..); have hjp0 := hjp jp (List.mem_cons_self ..)
    have hmp0 := hmp mp (List.mem_cons_self ..); have haq0 := haq aq (List.mem_cons_self ..)
    have hap0 := hap ap (List.mem_cons_self ..)
    have hwB3 : c * (jp * mp) ≤ B * (B * B) := Nat.mul_le_mul hc0 (Nat.mul_le_mul hjp0 hmp0)
    have htm : ∀ a : ℤ, a.natAbs ≤ D →
        (((c * (jp * mp) : ℕ) : ℤ) * a).natAbs ≤ T ∧
          zMulBitCost ((c * (jp * mp) : ℕ) : ℤ) a ≤ W ^ 2 :=
      fun a ha ↦ ⟨by rw [Int.natAbs_mul,
        Int.natAbs_natCast]; exact (Nat.mul_le_mul hwB3 ha).trans hT,
        by rw [zMulBitCost,
          Int.natAbs_natCast]; exact mulBitCost_le_sq (hwB3.trans hB3) (ha.trans hD) hW⟩
    have := mulBitCost_le_sq (hjp0.trans hB) (hmp0.trans hB) hW
    have := mulBitCost_le_sq (hc0.trans hB) ((Nat.mul_le_mul hjp0 hmp0).trans hB2) hW
    have ⟨htQ, _⟩ := htm aq haq0; have ⟨htP, _⟩ := htm ap hap0
    have := zAddBitCost_le_sq (a := accQ) (b := ((c * (jp * mp) : ℕ) : ℤ) * aq)
      (by omega) (htQ.trans hTK) hW
    have := zAddBitCost_le_sq (a := accP) (b := ((c * (jp * mp) : ℕ) : ℤ) * ap)
      (by omega) (htP.trans hTK) hW
    simp only [List.length_cons, Nat.add_mul, one_mul] at haccQ haccP
    obtain ⟨r1, r2, r3⟩ := ih jps mps aqs aps (accQ + ((c * (jp * mp) : ℕ) : ℤ) * aq)
      (accP + ((c * (jp * mp) : ℕ) : ℤ) * ap) _
      (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)) (fun x hx ↦ hjp x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hmp x (List.mem_cons_of_mem _ hx)) (fun x hx ↦ haq x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hap x (List.mem_cons_of_mem _ hx))
      ((Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans (by omega))
      ((Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans (by omega))
    simp only [evalSumsLoop, List.length_cons]
    exact ⟨r1, r2, r3.trans ((show _ ≤ cost + (6 * W ^ 2) + cs.length * (6 * W ^ 2) by
      omega).trans_eq (by ring))⟩
private def evalGridObj (binoms : List ℕ) (aQ aP : List ℤ) (DMpow : ℤ)
    (M d j : ℕ) : ℤ × ℤ × ℕ :=
  let m := M - j; let jSt := powersAux j (d - 1); let mSt := powersAux m (d - 1)
  let sumSt := evalSumsLoop binoms jSt.2.1.reverse mSt.2.1 aQ aP 0 0 0
  let compQ := DMpow - sumSt.1; let diff := sumSt.2.1 - sumSt.1
  let diffSq := diff * diff; let jm := j * m
  let objCost := zAddBitCost DMpow sumSt.1 + zAddBitCost sumSt.2.1 compQ +
    zAddBitCost sumSt.2.1 sumSt.1 + zMulBitCost diff diff + mulBitCost j m +
    zMulBitCost (jm : ℤ) diffSq
  (min sumSt.2.1 compQ, (jm : ℤ) * diffSq, jSt.2.2 + mSt.2.2 + sumSt.2.2 + objCost)
private def gridSearchAux (binoms : List ℕ) (aQ aP : List ℤ) (DMpow : ℤ)
    (M d : ℕ) : ℕ → ℕ × ℤ × ℤ × ℕ
  | 0 => let e := evalGridObj binoms aQ aP DMpow M d 1; (1, e.1, e.2.1, e.2.2)
  | r + 1 =>
    let st := gridSearchAux binoms aQ aP DMpow M d r
    let j := r + 2; let e := evalGridObj binoms aQ aP DMpow M d j
    let lhs := e.1 * st.2.2.1; let rhs := st.2.1 * e.2.1
    let cmpCost := zMulBitCost e.1 st.2.2.1 + zMulBitCost st.2.1 e.2.1 + zAddBitCost lhs rhs
    let better := decide (0 < e.2.1 ∧ (st.2.2.1 ≤ 0 ∨ lhs < rhs))
    (if better then j else st.1, if better then e.1 else st.2.1,
      if better then e.2.1 else st.2.2.1, st.2.2.2 + e.2.2 + cmpCost)

/-- Computable rational grid search on `{j / (376017 d⁴) : 1 ≤ j < 376017 d⁴}` returning
`(qHat, bitCost)`, minimizing `(1 - q) P_min(q) / (q Δ(q)²)` with exact bit cost (`thm:main`(c)). -/
def approxOptDesignProbRatWithCost (f : ℕ → ℚ) (d : ℕ) : ℚ × ℕ :=
  if _hd : 1 ≤ d then
    let M := 376017 * d ^ 4; let binSt := binomRowAux (d - 1) (d - 1)
    let denSt := commonDenAux f d; let D := denSt.1
    let numSt := scaledNumsAux f D d; let aAll := numSt.1.reverse
    let mPowSt := powersAux M (d - 1); let DMpow : ℤ := ((D * mPowSt.1 : ℕ) : ℤ)
    let setupCost := binSt.2.2 + denSt.2 + numSt.2 + mPowSt.2.2 + mulBitCost D mPowSt.1
    let searchSt := gridSearchAux binSt.2.1.reverse (aAll.take d) aAll.tail DMpow M d (M - 2)
    ((searchSt.1 : ℚ) / (M : ℚ), setupCost + searchSt.2.2.2)
  else (1 / 2, 0)
/-- Computable rational grid-search approximation `q̂_global ∈ (0, 1) ∩ ℚ` (`thm:main`(c)). -/
@[expose] def approxOptDesignProbRat (f : ℕ → ℚ) (d : ℕ) : ℚ :=
  (approxOptDesignProbRatWithCost f d).1
lemma approxOptDesignProbRat_def (f : ℕ → ℚ) (d : ℕ) :
    approxOptDesignProbRat f d = (approxOptDesignProbRatWithCost f d).1 := rfl
private lemma gridSearchAux_index_mem (binoms : List ℕ) (aQ aP : List ℤ) (DMpow : ℤ)
    (M d : ℕ) : ∀ r, 1 ≤ (gridSearchAux binoms aQ aP DMpow M d r).1 ∧
      (gridSearchAux binoms aQ aP DMpow M d r).1 ≤ r + 1 := fun r ↦ by
  induction r with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ r ih => simp only [gridSearchAux]; split_ifs <;> omega
/-- `approxOptDesignProbRat f d` always lies strictly in `(0, 1)`. -/
theorem approxOptDesignProbRat_mem_Ioo (f : ℕ → ℚ) (d : ℕ) :
    (approxOptDesignProbRat f d : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [approxOptDesignProbRat_def, approxOptDesignProbRatWithCost]; split_ifs with hd
  · set M := 376017 * d ^ 4
    have hM2 : 2 ≤ M := by have := Nat.one_le_pow 4 d hd; dsimp [M]; omega
    have hidx := gridSearchAux_index_mem (binomRowAux (d - 1) (d - 1)).2.1.reverse
      ((scaledNumsAux f (commonDenAux f d).1 d).1.reverse.take d)
      ((scaledNumsAux f (commonDenAux f d).1 d).1.reverse.tail)
      (((commonDenAux f d).1 * (powersAux M (d - 1)).1 : ℕ) : ℤ) M d (M - 2)
    have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact ⟨div_pos (Nat.cast_pos.mpr (by omega)) hpos,
      (div_lt_one hpos).mpr (Nat.cast_lt.mpr (by omega))⟩
  · push_cast; exact ⟨by norm_num, by norm_num⟩
private lemma list_sum_map_range_eq_finset_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]
private lemma grid_lists_eq (f : ℕ → ℚ) {d : ℕ} (hd : 1 ≤ d) (M j : ℕ) :
    let D := (commonDenAux f d).1
    let aFn : ℕ → ℤ := fun k ↦ (f k).num * ((D / (f k).den : ℕ) : ℤ)
    let aAll := (scaledNumsAux f D d).1.reverse
    (binomRowAux (d - 1) (d - 1)).2.1.reverse = (List.range d).map ((d - 1).choose ·) ∧
    (powersAux j (d - 1)).2.1.reverse = (List.range d).map (j ^ ·) ∧
    (powersAux (M - j) (d - 1)).2.1 = (List.range d).map (fun k ↦ (M - j) ^ (d - 1 - k)) ∧
    aAll.take d = (List.range d).map aFn ∧
    aAll.tail = (List.range d).map (fun k ↦ aFn (k + 1)) := by
  intro D aFn aAll
  have haAll : aAll = (List.range (d + 1)).map aFn := by
    dsimp [aAll]; rw [scaledNumsAux_val f D d, ← List.map_reverse, List.reverse_reverse]
  have hrev : ∀ (m : ℕ) (g : ℕ → ℕ),
      (List.range (m + 1)).reverse.map g = (List.range (m + 1)).map (fun k ↦ g (m - k)) := fun m g ↦
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
        Nat.add_sub_cancel]
  exact ⟨by rw [(binomRowAux_val (d - 1) (d - 1) le_rfl).2, ← List.map_reverse,
      List.reverse_reverse, Nat.sub_add_cancel hd],
    by rw [(powersAux_val j (d - 1)).2, ← List.map_reverse, List.reverse_reverse,
      Nat.sub_add_cancel hd],
    by rw [(powersAux_val (M - j) (d - 1)).2, hrev, Nat.sub_add_cancel hd],
    by rw [haAll, List.range_succ, List.map_append, List.take_left' (by simp)],
    by rw [haAll, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl⟩

private lemma evalGridObj_eq_real {f : ℕ → ℚ} {d j : ℕ} (hd : 1 ≤ d)
    (hj1 : 1 ≤ j) (hjM : j < 376017 * d ^ 4) :
    let M := 376017 * d ^ 4; let D := (commonDenAux f d).1
    let binoms := (binomRowAux (d - 1) (d - 1)).2.1.reverse
    let aAll := (scaledNumsAux f D d).1.reverse
    let DMpow : ℤ := ((D * (powersAux M (d - 1)).1 : ℕ) : ℤ)
    let e := evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j
    let fR : ℕ → ℝ := fun x ↦ (f x : ℝ); let q : ℝ := designGridProb d j
    let K : ℝ := (D : ℝ) * (M : ℝ) ^ (d - 1)
    (e.1 : ℝ) = K * minTestSensitivity fR d q ∧
    (e.2.1 : ℝ) = (M : ℝ) ^ 2 * K ^ 2 * (q * (itemInclSensitivity fR d q) ^ 2 / (1 - q)) := by
  intro M D binoms aAll DMpow e fR q K
  have hM_pos : (0 : ℝ) < M :=
    Nat.cast_pos.mpr (by have := Nat.one_le_pow 4 d hd; dsimp [M]; omega)
  have hK_pos : 0 < K := mul_pos (Nat.cast_pos.mpr (commonDenAux_pos f d)) (pow_pos hM_pos _)
  obtain ⟨hbin, hjp, hmp, haQ, haP⟩ := grid_lists_eq f hd M j
  set aFn : ℕ → ℤ := fun k ↦ (f k).num * ((D / (f k).den : ℕ) : ℤ)
  have hsum := evalSumsLoop_map_val (List.range d) ((d - 1).choose ·) (j ^ ·)
    (fun k ↦ (M - j) ^ (d - 1 - k)) aFn (fun k ↦ aFn (k + 1)) 0 0 0
  rw [zero_add, zero_add, list_sum_map_range_eq_finset_sum,
    list_sum_map_range_eq_finset_sum] at hsum
  set sumSt := evalSumsLoop binoms (powersAux j (d - 1)).2.1.reverse
    (powersAux (M - j) (d - 1)).2.1 (aAll.take d) aAll.tail 0 0 0
  have hq_eq : q = (j : ℝ) / (M : ℝ) := by dsimp [q, M]; rw [designGridProb_def]; push_cast; rfl
  have h1q : 1 - q = ((M - j : ℕ) : ℝ) / (M : ℝ) := by
    rw [hq_eq, Nat.cast_sub hjM.le]; field_simp [hM_pos.ne']; dsimp [M]
  have hsum_cast : ∀ s ≤ 1, ((∑ k ∈ Finset.range d, (((d - 1).choose k *
        (j ^ k * (M - j) ^ (d - 1 - k)) : ℕ) : ℤ) * aFn (k + s) : ℤ) : ℝ) =
      K * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℝ) * q ^ k * (1 - q) ^ (d - 1 - k) *
        fR (k + s) := fun s hs ↦ by
    rw [Finset.mul_sum, Int.cast_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k < d := Finset.mem_range.mp hk
    have hmul : ((D / (f (k + s)).den : ℕ) : ℝ) * ((f (k + s)).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (commonDenAux_dvd f d (k + s) (by omega))
    have hfk : (aFn (k + s) : ℝ) = (D : ℝ) * fR (k + s) := by
      dsimp only [aFn, fR]
      rw [Int.cast_mul, Int.cast_natCast, ← (by exact_mod_cast Rat.num_div_den (f (k + s)) :
        ((f (k + s)).num : ℝ) / ((f (k + s)).den : ℝ) = (f (k + s) : ℝ))]
      field_simp [Nat.cast_ne_zero.mpr (f (k + s)).pos.ne']; rw [mul_assoc, hmul]
    rw [Int.cast_mul, Int.cast_natCast, h1q, hq_eq, div_pow, div_pow, hfk]
    have hMp : (M : ℝ) ^ k * (M : ℝ) ^ (d - 1 - k) = (M : ℝ) ^ (d - 1) := by
      rw [← pow_add, show k + (d - 1 - k) = d - 1 by omega]
    dsimp [K]; push_cast; field_simp [hM_pos.ne']; rw [← hMp]; ring
  have hsum_st : sumSt.1 = ∑ k ∈ Finset.range d, (((d - 1).choose k *
        (j ^ k * (M - j) ^ (d - 1 - k)) : ℕ) : ℤ) * aFn (k + 0) ∧
      sumSt.2.1 = ∑ k ∈ Finset.range d, (((d - 1).choose k *
        (j ^ k * (M - j) ^ (d - 1 - k)) : ℕ) : ℤ) * aFn (k + 1) := by
    dsimp only [sumSt, binoms, aAll]; rw [hbin, hjp, hmp, haQ, haP]; exact ⟨by simpa using hsum.1,
      hsum.2⟩
  have hsQ_eq : (sumSt.1 : ℝ) = K * itemExclPosProbDef fR d q := by
    rw [hsum_st.1, itemExclPosProbDef_def]; simpa using hsum_cast 0 (by omega)
  have hsP_eq : (sumSt.2.1 : ℝ) = K * itemInclPosProbDef fR d q := by
    rw [hsum_st.2, itemInclPosProbDef_def]; exact hsum_cast 1 le_rfl
  have hDM : (DMpow : ℝ) = K := by
    dsimp [DMpow, K]; rw [(powersAux_val M (d - 1)).1]; push_cast; rfl
  have hΔ_eq : itemInclSensitivity fR d q =
      (1 - q) * (itemInclPosProbDef fR d q - itemExclPosProbDef fR d q) := by
    rw [itemInclSensitivity_eq_sum fR hd q, itemInclPosProbDef_def, itemExclPosProbDef_def,
      ← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show d - k = (d - 1 - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
  refine ⟨?_, ?_⟩
  · change ((min sumSt.2.1 (DMpow - sumSt.1) : ℤ) : ℝ) = K * minTestSensitivity fR d q
    rw [Int.cast_min, Int.cast_sub, hDM, hsP_eq, hsQ_eq, minTestSensitivity_def,
      mul_min_of_nonneg _ _ hK_pos.le]; congr 1; ring
  · change ((((j * (M - j) : ℕ) : ℤ) * ((sumSt.2.1 - sumSt.1) * (sumSt.2.1 - sumSt.1)) : ℤ) : ℝ)
        = (M : ℝ) ^ 2 * K ^ 2 * (q * (itemInclSensitivity fR d q) ^ 2 / (1 - q))
    push_cast; rw [hsP_eq, hsQ_eq, hΔ_eq, h1q, hq_eq]
    field_simp [hM_pos.ne', (Nat.cast_ne_zero.mpr (by omega) : ((M - j : ℕ) : ℝ) ≠ 0)]
private lemma gridSearchAux_min {binoms : List ℕ} {aQ aP : List ℤ} {DMpow : ℤ} {M d : ℕ}
    {r : ℕ} (hpos : ∀ j, 1 ≤ j → j ≤ r + 1 → 0 < (evalGridObj binoms aQ aP DMpow M d j).2.1) :
    let st := gridSearchAux binoms aQ aP DMpow M d r
    (st.2.1, st.2.2.1) = ((evalGridObj binoms aQ aP DMpow M d st.1).1,
        (evalGridObj binoms aQ aP DMpow M d st.1).2.1) ∧ 0 < st.2.2.1 ∧
    ∀ j, 1 ≤ j → j ≤ r + 1 →
      st.2.1 * (evalGridObj binoms aQ aP DMpow M d j).2.1 ≤
        (evalGridObj binoms aQ aP DMpow M d j).1 * st.2.2.1 := by
  induction r with
  | zero => exact ⟨rfl, hpos 1 le_rfl le_rfl, fun j _ _ ↦ by
      obtain rfl : j = 1 := (by omega); exact le_rfl⟩
  | succ r ih =>
    obtain ⟨heq, hden_pos, hmin⟩ := ih fun j hj1 hj2 ↦ hpos j hj1 (by omega)
    dsimp only [gridSearchAux]; set st := gridSearchAux binoms aQ aP DMpow M d r
    set e := evalGridObj binoms aQ aP DMpow M d (r + 2)
    have he_pos : 0 < e.2.1 := hpos (r + 2) (by omega) le_rfl
    by_cases hlt : e.1 * st.2.2.1 < st.2.1 * e.2.1
    · simp only [decide_eq_true (And.intro he_pos (Or.inr hlt)), ↓reduceIte]
      refine ⟨rfl, he_pos, fun j hj1 hj2 ↦ ?_⟩
      exact if hjl : j = r + 2 then hjl ▸ le_rfl else
        le_of_mul_le_mul_right (by have := hmin j hj1 (by omega); have := hpos j hj1 hj2; nlinarith)
          hden_pos
    · simp only [decide_eq_false (by omega : ¬(0 < e.2.1 ∧ (st.2.2.1 ≤ 0 ∨ e.1 * st.2.2.1 <
        st.2.1 * e.2.1))), Bool.false_eq_true, ↓reduceIte]
      exact ⟨heq, hden_pos, fun j hj1 hj2 ↦
        if hjl : j = r + 2 then hjl ▸ not_lt.mp hlt else hmin j hj1 (by omega)⟩

/-- The computable rational grid-search approximation achieves
`Γ(q̂_global) ≤ 64 e² Γ(q*)` (`thm:main`(c)). -/
theorem reqTests_approxOptDesignProbRat_le {f : ℕ → ℚ} {n d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℚ) 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    reqTests (fun x ↦ (f x : ℝ)) n d ε (approxOptDesignProbRat f d : ℝ) ≤
      64 * Real.exp 2 *
        reqTests (fun x ↦ (f x : ℝ)) n d ε (optDesignProb (fun x ↦ (f x : ℝ)) d) := by
  set fR : ℕ → ℝ := fun x ↦ (f x : ℝ)
  have hfR_mono : Monotone fR := fun x y hxy ↦ Rat.cast_le.mpr (hf_mono hxy)
  have hfR_mem : ∀ x, fR x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨Rat.cast_nonneg.mpr (hf_mem x).1, by simpa using Rat.cast_le (K := ℝ).mpr (hf_mem x).2⟩
  have hfR_lt : fR 0 < fR d := Rat.cast_lt.mpr hf_lt
  set M : ℕ := 376017 * d ^ 4
  have hM2 : 2 ≤ M := by have := Nat.one_le_pow 4 d hd; dsimp [M]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMc : (M : ℝ) = 376017 * (d : ℝ) ^ 4 := by dsimp [M]; push_cast; ring
  set D := (commonDenAux f d).1; set binoms := (binomRowAux (d - 1) (d - 1)).2.1.reverse
  set aAll := (scaledNumsAux f D d).1.reverse
  set DMpow : ℤ := ((D * (powersAux M (d - 1)).1 : ℕ) : ℤ)
  have hK_pos : 0 < (D : ℝ) * (M : ℝ) ^ (d - 1) :=
    mul_pos (Nat.cast_pos.mpr (commonDenAux_pos f d)) (pow_pos hM_pos _)
  have hgrid_Ioo : ∀ j, 1 ≤ j → j < M → designGridProb d j ∈ Set.Ioo (0 : ℝ) 1 := fun j hj1 hjM ↦
    by rw [designGridProb_def, ← hMc]; exact ⟨div_pos (Nat.cast_pos.mpr (by omega)) hM_pos,
      (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hjM)⟩
  have hden_pos : ∀ j, 1 ≤ j → j ≤ (M - 2) + 1 →
      0 < (evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j).2.1 := fun j hj1 hjM ↦ by
    have hjM' : j < M := (by omega); have hqIoo := hgrid_Ioo j hj1 hjM'
    exact_mod_cast (show (0 : ℝ) < (evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j).2.1 by
      rw [(evalGridObj_eq_real (f := f) hd hj1 hjM').2]
      have := itemInclSensitivity_pos hd hfR_mono hfR_lt hqIoo
      have := sub_pos.mpr hqIoo.2; have := hqIoo.1; positivity)
  obtain ⟨hst_eq, hst_pos, hst_min⟩ := gridSearchAux_min hden_pos
  set st := gridSearchAux binoms (aAll.take d) aAll.tail DMpow M d (M - 2)
  have hst_idx : 1 ≤ st.1 ∧ st.1 < M := by
    have hmem : 1 ≤ st.1 ∧ st.1 ≤ M - 2 + 1 := gridSearchAux_index_mem _ _ _ _ M d (M - 2)
    exact ⟨hmem.1, by omega⟩
  have hrat_eq : (approxOptDesignProbRat f d : ℝ) = designGridProb d st.1 := by
    rw [approxOptDesignProbRat_def, approxOptDesignProbRatWithCost, dite_eq_left hd,
      designGridProb_def]; push_cast; rfl
  obtain ⟨j₀, hj₀_ge1, hj₀_lt, hdist⟩ := exists_gridIdx_approx hd hfR_mono hfR_mem hfR_lt
  have hratio_le : minTestSensitivity fR d (designGridProb d st.1) /
        (designGridProb d st.1 * (itemInclSensitivity fR d (designGridProb d st.1)) ^ 2 /
          (1 - designGridProb d st.1)) ≤
      minTestSensitivity fR d (designGridProb d j₀) /
        (designGridProb d j₀ * (itemInclSensitivity fR d (designGridProb d j₀)) ^ 2 /
          (1 - designGridProb d j₀)) := by
    have hdiv_le : (st.2.1 : ℝ) / (st.2.2.1 : ℝ) ≤
        ((evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j₀).1 : ℝ) /
          ((evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j₀).2.1 : ℝ) :=
      (div_le_div_iff₀ (by exact_mod_cast hst_pos)
        (by exact_mod_cast hden_pos j₀ hj₀_ge1 (by omega))).mpr
        (by exact_mod_cast hst_min j₀ hj₀_ge1 (by omega))
    rw [congrArg (fun x : ℤ ↦ (x : ℝ)) (congrArg Prod.fst hst_eq),
      congrArg (fun x : ℤ ↦ (x : ℝ)) (congrArg Prod.snd hst_eq),
      (evalGridObj_eq_real (f := f) hd hst_idx.1 hst_idx.2).1,
      (evalGridObj_eq_real (f := f) hd hst_idx.1 hst_idx.2).2,
      (evalGridObj_eq_real (f := f) hd hj₀_ge1 hj₀_lt).1,
      (evalGridObj_eq_real (f := f) hd hj₀_ge1 hj₀_lt).2] at hdiv_le
    set Cfac : ℝ := (M : ℝ) ^ 2 * ((D : ℝ) * (M : ℝ) ^ (d - 1))
    have hsimp : ∀ a b : ℝ, ((D : ℝ) * (M : ℝ) ^ (d - 1) * a) /
        ((M : ℝ) ^ 2 * ((D : ℝ) * (M : ℝ) ^ (d - 1)) ^ 2 * b) = Cfac⁻¹ * (a / b) := fun a b ↦ by
      dsimp [Cfac]; field_simp [hM_pos.ne', hK_pos.ne']
    rw [hsimp, hsimp] at hdiv_le
    exact le_of_mul_le_mul_left hdiv_le (inv_pos.mpr (mul_pos (sq_pos_of_pos hM_pos) hK_pos))
  have hlog_pos := logb_two_mul_div_pos hn hε
  have hreq_eq : ∀ j, 1 ≤ j → j < M → reqTests fR n d ε (designGridProb d j) =
      (2704 / 75 : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) *
        (minTestSensitivity fR d (designGridProb d j) /
          (designGridProb d j * (itemInclSensitivity fR d (designGridProb d j)) ^ 2 /
            (1 - designGridProb d j))) := fun j hj1 hjM ↦ by
    have hqIoo := hgrid_Ioo j hj1 hjM
    rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hfR_mono hfR_mem hfR_lt hqIoo,
      reqTestsUpper_eq n ε hd hfR_mono hfR_mem hfR_lt hqIoo]
    field_simp [hqIoo.1.ne', (sub_pos.mpr hqIoo.2).ne',
      (itemInclSensitivity_pos hd hfR_mono hfR_lt hqIoo).ne']
  exact (show reqTests fR n d ε (approxOptDesignProbRat f d : ℝ) ≤
      reqTests fR n d ε (designGridProb d j₀) by
    rw [hrat_eq, hreq_eq st.1 hst_idx.1 hst_idx.2, hreq_eq j₀ hj₀_ge1 hj₀_lt]
    exact mul_le_mul_of_nonneg_left hratio_le (by positivity)).trans
    (reqTests_approx_le hd hn hfR_mono hfR_mem hfR_lt hε hdist)

private lemma evalGridObj_bound_and_cost {f : ℕ → ℚ} {d j : ℕ} (hd : 2 ≤ d)
    (hf_mem : ∀ k ≤ d, f k ∈ Set.Icc (0 : ℚ) 1) (hjM : j < 376017 * d ^ 4) :
    let M := 376017 * d ^ 4; let D := (commonDenAux f d).1
    let W := d * bitLen M + bitLen D + 2
    let binoms := (binomRowAux (d - 1) (d - 1)).2.1.reverse
    let aAll := (scaledNumsAux f D d).1.reverse
    let DMpow : ℤ := ((D * (powersAux M (d - 1)).1 : ℕ) : ℤ)
    let e := evalGridObj binoms (aAll.take d) aAll.tail DMpow M d j
    bitLen e.1.natAbs + 1 ≤ 5 * W ∧ bitLen e.2.1.natAbs + 1 ≤ 12 * W ∧
      e.2.2 ≤ 201 * d * W ^ 2 := by
  intro M D W binoms aAll DMpow e
  have hd1 : 1 ≤ d := (by omega); have hD1 : 1 ≤ D := commonDenAux_pos f d
  have hM2 : 2 ≤ M := by have := Nat.one_le_pow 4 d hd1; dsimp [M]; omega
  have hM1 : 1 ≤ M := by omega
  set B : ℕ := M ^ d; set T : ℕ := D * M ^ (3 * d); set K : ℕ := (d + 1) * T
  have hB3_eq : B * (B * B) = M ^ (3 * d) := by
    dsimp [B]; rw [← pow_add, ← pow_add, show d + (d + d) = 3 * d by ring]
  have hTK : T ≤ K := Nat.le_mul_of_pos_left _ (by omega)
  have hM3K : M ^ (3 * d) ≤ K := (Nat.le_mul_of_pos_left _ hD1).trans hTK
  have hLM_le : bitLen M + 1 ≤ W := by
    have : 1 * bitLen M ≤ d * bitLen M := Nat.mul_le_mul_right _ hd1; dsimp [W]; omega
  have hbK : bitLen K + 1 ≤ 4 * W := by
    have := bitLen_mono (show d + 1 ≤ M by
      have : d ≤ d ^ 4 := le_self_pow₀ hd1 (by norm_num); dsimp [M]; omega)
    have := bitLen_pow_le M (3 * d); have := bitLen_mul_le D (M ^ (3 * d))
    have := bitLen_mul_le (d + 1) T; have : (3 * d) * bitLen M = 3 * (d * bitLen M) := by ring
    have : 1 * bitLen M ≤ d * bitLen M := Nat.mul_le_mul_right _ hd1; dsimp [K, T, W] at *; omega
  have hb2K : bitLen (2 * K) + 1 ≤ 5 * W := by
    have := bitLen_mul_le 2 K; have : bitLen 2 = 2 := (by decide); dsimp [W]; omega
  have hbin_len : binoms.length = d := by
    dsimp [binoms]; rw [(binomRowAux_val (d - 1) (d - 1) le_rfl).2]; simp; omega
  have hbin_le : ∀ c ∈ binoms, c ≤ B := fun c hc ↦ by
    dsimp [binoms] at hc; rw [(binomRowAux_val (d - 1) (d - 1) le_rfl).2] at hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    have hkd : k ≤ d - 1 := by simp only [List.mem_reverse, List.mem_range] at hk; omega
    exact (((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr
      (by omega))).trans_eq (Nat.sum_range_choose (d - 1))).trans
      (Nat.pow_le_pow_left hM2 _)).trans (Nat.pow_le_pow_right hM1 (by omega))
  have hpow_le : ∀ b ≤ M, ∀ x ∈ (powersAux b (d - 1)).2.1, x ≤ B := fun b hb x hx ↦ by
    rw [(powersAux_val b (d - 1)).2] at hx; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkd : k ≤ d := by simp only [List.mem_reverse, List.mem_range] at hk; omega
    exact (Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right hM1 hkd)
  have haAll_le : ∀ a ∈ aAll, a.natAbs ≤ D := fun a ha ↦ by
    dsimp [aAll] at ha; rw [scaledNumsAux_val] at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    have hrd : r ≤ d := by simp only [List.mem_reverse, List.mem_range] at hr; omega
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ (rat_num_natAbs_le_den (hf_mem r hrd)).1).trans_eq
      (Nat.mul_div_cancel' (commonDenAux_dvd f d r hrd))
  set sumSt := evalSumsLoop binoms (powersAux j (d - 1)).2.1.reverse
    (powersAux (M - j) (d - 1)).2.1 (aAll.take d) aAll.tail 0 0 0
  obtain ⟨hsQ, hsP, hsum_cost⟩ := evalSumsLoop_bound_and_cost binoms
    (powersAux j (d - 1)).2.1.reverse (powersAux (M - j) (d - 1)).2.1 (aAll.take d) aAll.tail
    0 0 0 B D T K (4 * W) hbK ((Nat.pow_le_pow_right hM1 (by omega : d ≤ 3 * d)).trans hM3K)
    (by rw [show B * B = M ^ (2 * d) by dsimp [B]; rw [← pow_add, two_mul]]
        exact (Nat.pow_le_pow_right hM1 (by omega : 2 * d ≤ 3 * d)).trans hM3K)
    (hB3_eq ▸ hM3K) ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hM1)).trans hTK)
    (by rw [hB3_eq, mul_comm]) hTK hbin_le
    (fun x hx ↦ hpow_le j hjM.le x (List.mem_reverse.mp hx)) (hpow_le (M - j) (Nat.sub_le M j))
    (fun a ha ↦ haAll_le a (List.mem_of_mem_take ha))
    (fun a ha ↦ haAll_le a (List.mem_of_mem_tail ha))
    (by rw [Int.natAbs_zero, zero_add, hbin_len]; exact Nat.mul_le_mul_right T (Nat.le_succ d))
    (by rw [Int.natAbs_zero, zero_add, hbin_len]; exact Nat.mul_le_mul_right T (Nat.le_succ d))
  have hsQ' : sumSt.1.natAbs ≤ K := hsQ; have hsP' : sumSt.2.1.natAbs ≤ K := hsP
  have hsum_c : sumSt.2.2 ≤ 96 * d * W ^ 2 := by
    rw [hbin_len, zero_add] at hsum_cost; exact hsum_cost.trans_eq (by ring)
  have hDM_le : DMpow.natAbs ≤ K := by
    dsimp only [DMpow]; rw [(powersAux_val M (d - 1)).1, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hM1 (by omega : d - 1 ≤ 3 * d))).trans hTK
  have hcomp_le : (DMpow - sumSt.1).natAbs ≤ 2 * K :=
    (Int.natAbs_sub_le DMpow sumSt.1).trans (by omega)
  set diff : ℤ := sumSt.2.1 - sumSt.1
  have hdiff_le : diff.natAbs ≤ 2 * K := (Int.natAbs_sub_le sumSt.2.1 sumSt.1).trans (by omega)
  have hb_e1 : bitLen (min sumSt.2.1 (DMpow - sumSt.1)).natAbs + 1 ≤ 5 * W :=
    (Nat.add_le_add_right (bitLen_mono (by
      rcases min_cases sumSt.2.1 (DMpow - sumSt.1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega))
      1).trans hb2K
  have hb_diffSq : bitLen (diff * diff).natAbs + 1 ≤ 10 * W := by
    rw [Int.natAbs_mul]; have := bitLen_mul_le diff.natAbs diff.natAbs
    have := bitLen_mono hdiff_le; omega
  have hb_jm : bitLen (j * (M - j)) + 1 ≤ 2 * W := by
    have := bitLen_mul_le j (M - j); have := bitLen_mono (show j ≤ M from hjM.le)
    have := bitLen_mono (Nat.sub_le M j); omega
  have hb_den : bitLen (((j * (M - j) : ℕ) : ℤ) * (diff * diff)).natAbs + 1 ≤ 12 * W := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := bitLen_mul_le (j * (M - j)) (diff * diff).natAbs; omega
  have hpow_cost : ∀ b ≤ M, (powersAux b (d - 1)).2.2 ≤ d * W ^ 2 := fun b hb ↦
    (powersAux_cost_le b (d - 1) W (by
      have := Nat.mul_le_mul (Nat.sub_le d 1) (bitLen_mono hb); dsimp [W]; omega)).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le d 1))
  have hobj : zAddBitCost DMpow sumSt.1 + zAddBitCost sumSt.2.1 (DMpow - sumSt.1) +
      zAddBitCost sumSt.2.1 sumSt.1 + zMulBitCost diff diff + mulBitCost j (M - j) +
      zMulBitCost ((j * (M - j) : ℕ) : ℤ) (diff * diff) ≤ 103 * d * W ^ 2 := by
    have := (zAddBitCost_le_sq hDM_le hsQ' hbK).trans_eq (by ring : (4 * W) ^ 2 = 16 * W ^ 2)
    have := (zAddBitCost_le_sq (by omega : sumSt.2.1.natAbs ≤ 2 * K) hcomp_le hb2K).trans_eq
      (by ring : (5 * W) ^ 2 = 25 * W ^ 2)
    have := (zAddBitCost_le_sq hsP' hsQ' hbK).trans_eq (by ring : (4 * W) ^ 2 = 16 * W ^ 2)
    have : zMulBitCost diff diff ≤ 25 * W ^ 2 :=
      (mulBitCost_le_sq hdiff_le hdiff_le hb2K).trans_eq (by ring : (5 * W) ^ 2 = 25 * W ^ 2)
    have : mulBitCost j (M - j) ≤ W ^ 2 := (mulBitCost_mono hjM.le (Nat.sub_le M j)).trans
      (by rw [sq]; exact Nat.mul_le_mul hLM_le hLM_le)
    have : zMulBitCost ((j * (M - j) : ℕ) : ℤ) (diff * diff) ≤ 20 * W ^ 2 := by
      rw [zMulBitCost, mulBitCost, Int.natAbs_natCast]
      exact (Nat.mul_le_mul hb_jm hb_diffSq).trans_eq (by ring)
    exact (show _ ≤ 103 * W ^ 2 by omega).trans (by
      simpa using Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_left 103 hd1))
  exact ⟨hb_e1, hb_den, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hpow_cost j hjM.le)
    (hpow_cost (M - j) (Nat.sub_le M j))) hsum_c) hobj).trans_eq (by ring)⟩
private lemma gridSearchAux_cost_le {f : ℕ → ℚ} {d : ℕ} (hd : 2 ≤ d)
    (hf_mem : ∀ k ≤ d, f k ∈ Set.Icc (0 : ℚ) 1) :
    let M := 376017 * d ^ 4; let D := (commonDenAux f d).1
    let W := d * bitLen M + bitLen D + 2
    let binoms := (binomRowAux (d - 1) (d - 1)).2.1.reverse
    let aAll := (scaledNumsAux f D d).1.reverse
    let DMpow : ℤ := ((D * (powersAux M (d - 1)).1 : ℕ) : ℤ)
    ∀ r, r + 1 < M →
      let st := gridSearchAux binoms (aAll.take d) aAll.tail DMpow M d r
      bitLen st.2.1.natAbs + 1 ≤ 5 * W ∧ bitLen st.2.2.1.natAbs + 1 ≤ 12 * W ∧
        st.2.2.2 ≤ (r + 1) * (340 * d * W ^ 2) := by
  intro M D W binoms aAll DMpow r hr
  have hd1 : 1 ≤ d := (by omega); have hW1 : 1 ≤ W := by dsimp [W]; omega
  induction r with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := evalGridObj_bound_and_cost hd hf_mem (by omega : 1 < M)
    exact ⟨h1, h2, h3.trans (by
      rw [zero_add, one_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d (by omega)))⟩
  | succ r ih =>
    obtain ⟨hs1, hs2, hs3⟩ := ih (by omega)
    obtain ⟨he1, he2, he3⟩ := evalGridObj_bound_and_cost hd hf_mem hr
    set st := gridSearchAux binoms (aAll.take d) aAll.tail DMpow M d r
    set e := evalGridObj binoms (aAll.take d) aAll.tail DMpow M d (r + 2)
    have he1' : bitLen e.1.natAbs + 1 ≤ 5 * W := he1
    have he2' : bitLen e.2.1.natAbs + 1 ≤ 12 * W := he2
    have he3' : e.2.2 ≤ 201 * d * W ^ 2 := he3
    have hcmp : zMulBitCost e.1 st.2.2.1 + zMulBitCost st.2.1 e.2.1 +
        zAddBitCost (e.1 * st.2.2.1) (st.2.1 * e.2.1) ≤ 139 * d * W ^ 2 := by
      have : zMulBitCost e.1 st.2.2.1 ≤ 60 * W ^ 2 := (Nat.mul_le_mul he1' hs2).trans_eq (by ring)
      have : zMulBitCost st.2.1 e.2.1 ≤ 60 * W ^ 2 := (Nat.mul_le_mul hs1 he2').trans_eq (by ring)
      have : zAddBitCost (e.1 * st.2.2.1) (st.2.1 * e.2.1) ≤ 18 * W ^ 2 := by
        have := bitLen_mul_le e.1.natAbs st.2.2.1.natAbs
        have := bitLen_mul_le st.2.1.natAbs e.2.1.natAbs
        have : bitLen (e.1 * st.2.2.1).natAbs ≤ 17 * W := by rw [Int.natAbs_mul]; omega
        have : bitLen (st.2.1 * e.2.1).natAbs ≤ 17 * W := by rw [Int.natAbs_mul]; omega
        exact (show addBitCost _ _ ≤ 18 * W by simp only [addBitCost]; omega).trans
          (Nat.mul_le_mul_left 18 (by rw [sq]; exact Nat.le_mul_of_pos_right W hW1))
      exact (show _ ≤ 139 * W ^ 2 by omega).trans (by
        simpa using Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_left 139 hd1))
    dsimp only [gridSearchAux]
    exact ⟨by split_ifs <;> assumption, by split_ifs <;> assumption,
      (Nat.add_le_add (Nat.add_le_add hs3 he3') hcmp).trans_eq (by ring)⟩
private lemma natLog_le_logb {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) ≤ Real.logb 2 d ∧ (Nat.log 2 d : ℝ) ≤ Real.logb 2 d := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 d := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0) : (2 : ℝ) ^ Nat.log 2 d ≤ d)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle; exact ⟨hlog1, hle⟩

/-- Parametric bit-operation complexity bound for `approxOptDesignProbRatWithCost`: whenever
`f 0, ..., f d ∈ [0, 1]` share a positive common denominator `D_f` with `bitLen D_f ≤ B`, the
accumulated bit cost is at most `127845780 * d⁵ * (29 d log₂ d + B)²` (`thm:main`(c)). -/
theorem approxOptDesignProbRat_bitCost_le_of_commonDen {f : ℕ → ℚ} {d B : ℕ} (hd : 2 ≤ d)
    (hf_mem : ∀ k ≤ d, f k ∈ Set.Icc (0 : ℚ) 1)
    (hD : ∃ D_f : ℕ, 0 < D_f ∧ (∀ k ≤ d, (f k).den ∣ D_f) ∧ bitLen D_f ≤ B) :
    ((approxOptDesignProbRatWithCost f d).2 : ℝ) ≤
      127845780 * (d : ℝ) ^ 5 * (29 * (d : ℝ) * Real.logb 2 d + (B : ℝ)) ^ 2 := by
  have hd1 : 1 ≤ d := (by omega)
  set M := 376017 * d ^ 4; set D := (commonDenAux f d).1; set W := d * bitLen M + bitLen D + 2
  have hM_ge2 : 2 ≤ M := by have := Nat.one_le_pow 4 d hd1; dsimp [M]; omega
  have hW_D : bitLen D + 1 ≤ W := by dsimp [W]; omega
  have hW_bin : (d - 1) + bitLen (d - 1) + 2 ≤ W := by
    have := bitLen_mono (show d - 1 ≤ M by
      have : d ≤ d ^ 4 := le_self_pow₀ hd1 (by norm_num); dsimp [M]; omega)
    have := Nat.add_le_add_right (Nat.mul_le_mul_left (d - 1) (bitLen_pos M)) (bitLen M)
    have : (d - 1) * bitLen M + bitLen M = d * bitLen M := by
      cases d with | zero => omega | succ m => simp [Nat.add_mul]
    have := bitLen_pos D; dsimp [W]; omega
  have hnat_cost : (approxOptDesignProbRatWithCost f d).2 ≤ M * (340 * d * W ^ 2) := by
    have h1 : (binomRowAux (d - 1) (d - 1)).2.2 ≤ 2 * d * W ^ 2 :=
      (binomRowAux_cost_le (d - 1) W hW_bin (d - 1) le_rfl).trans
        ((Nat.mul_le_mul_right _ (Nat.sub_le d 1)).trans_eq (by ring))
    have h2 : (commonDenAux f d).2 ≤ 4 * d * W ^ 2 :=
      (commonDenAux_cost_le f d W hW_D).trans_eq (by ring)
    have h3 : (scaledNumsAux f D d).2 ≤ 4 * d * W ^ 2 :=
      (scaledNumsAux_cost_le hf_mem (commonDenAux_pos f d) (commonDenAux_dvd f d) hW_D).trans
        ((Nat.mul_le_mul_right _ (by omega : d + 1 ≤ 2 * d)).trans_eq (by ring))
    have h4 : (powersAux M (d - 1)).2.2 ≤ d * W ^ 2 :=
      (powersAux_cost_le M (d - 1) W (by
        have := Nat.mul_le_mul_right (bitLen M) (Nat.sub_le d 1); dsimp [W]; omega)).trans
        (Nat.mul_le_mul_right _ (Nat.sub_le d 1))
    have h5 : mulBitCost D (powersAux M (d - 1)).1 ≤ d * W ^ 2 := by
      rw [(powersAux_val M (d - 1)).1]
      have hbMp : bitLen (M ^ (d - 1)) + 1 ≤ W := by
        have := bitLen_pow_le M (d - 1); have := Nat.mul_le_mul_right (bitLen M) (Nat.sub_le d 1)
        dsimp [W]; omega
      exact (show mulBitCost D (M ^ (d - 1)) ≤ W ^ 2 by
        rw [sq]; exact Nat.mul_le_mul hW_D hbMp).trans (Nat.le_mul_of_pos_left _ hd1)
    have h6 := (gridSearchAux_cost_le hd hf_mem (M - 2) (by omega)).2.2
    rw [show M - 2 + 1 = M - 1 by omega] at h6; change _ ≤ (M - 1) * (340 * d * W ^ 2) at h6
    rw [approxOptDesignProbRatWithCost, dite_eq_left hd1]
    have hsetup : (binomRowAux (d - 1) (d - 1)).2.2 + (commonDenAux f d).2 +
        (scaledNumsAux f D d).2 + (powersAux M (d - 1)).2.2 +
        mulBitCost D (powersAux M (d - 1)).1 ≤ 340 * d * W ^ 2 :=
      ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4)
        h5).trans_eq (by ring)).trans
        ((Nat.mul_le_mul_right (d * W ^ 2) (by omega : 12 ≤ 340)).trans_eq (by ring))
    exact (Nat.add_le_add hsetup h6).trans_eq (by
      cases hM : M with | zero => omega | succ m => simp [Nat.add_mul, add_comm])
  obtain ⟨D_f, hDf_pos, hDf_dvd, hDf_bit⟩ := hD
  have hbD_le := (bitLen_mono (Nat.le_of_dvd hDf_pos (commonDenAux_dvd_of_forall f hDf_dvd))).trans
    hDf_bit
  obtain ⟨hlog1, hnatlog⟩ := natLog_le_logb hd
  have hbM : (bitLen M : ℝ) ≤ 27 * Real.logb 2 d := by
    have hd4 : bitLen (d ^ 4) ≤ 4 * bitLen d := by
      have := bitLen_mul_le d d; rw [show d ^ 4 = (d * d) * (d * d) by ring]
      exact (bitLen_mul_le (d * d) (d * d)).trans (by omega)
    have h1 : bitLen M ≤ 19 + 4 * (Nat.log 2 d + 1) := by
      have : bitLen 376017 ≤ 19 := (by decide); have := bitLen_mul_le 376017 (d ^ 4)
      have : bitLen d = Nat.log 2 d + 1 := rfl; dsimp [M]; omega
    linarith [(by exact_mod_cast h1 : (bitLen M : ℝ) ≤ 19 + 4 * ((Nat.log 2 d : ℝ) + 1))]
  have hW_real : (W : ℝ) ≤ 29 * (d : ℝ) * Real.logb 2 d + (B : ℝ) := by
    have : (bitLen D : ℝ) ≤ B := Nat.cast_le.mpr hbD_le; have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have := mul_le_mul_of_nonneg_left hbM (Nat.cast_nonneg d)
    have : (2 : ℝ) ≤ 2 * (d : ℝ) * Real.logb 2 d := by nlinarith
    dsimp [W]; push_cast; linarith
  exact ((by exact_mod_cast hnat_cost : ((approxOptDesignProbRatWithCost f d).2 : ℝ) ≤
    (M : ℝ) * (340 * (d : ℝ) * (W : ℝ) ^ 2)).trans (show _ ≤ (M : ℝ) * (340 * (d : ℝ) *
      (29 * (d : ℝ) * Real.logb 2 d + (B : ℝ)) ^ 2) by gcongr)).trans_eq
    (by dsimp [M]; push_cast; ring)

/-- `O(d⁷ log² d)` bit-operation complexity of the computable rational grid-search algorithm
whenever each `f k` (`0 ≤ k ≤ d`) has denominator bit-length at most `⌊log₂ d⌋ + 1`
(`thm:main`(c)). -/
theorem approxOptDesignProbRat_bitCost_le {f : ℕ → ℚ} {d : ℕ} (hd : 2 ≤ d)
    (hf_mem : ∀ k ≤ d, f k ∈ Set.Icc (0 : ℚ) 1)
    (hf_den : ∀ k ≤ d, bitLen (f k).den ≤ Nat.log 2 d + 1) :
    ((approxOptDesignProbRatWithCost f d).2 : ℝ) ≤
      139224054420 * (d : ℝ) ^ 7 * (Real.logb 2 d) ^ 2 := by
  set D_f : ℕ := ∏ k ∈ Finset.range (d + 1), (f k).den
  have hDf_bit : bitLen D_f ≤ 2 * d * (Nat.log 2 d + 1) := by
    have hpb : ∀ m ≤ d + 1, bitLen (∏ k ∈ Finset.range m, (f k).den) ≤
        m * (Nat.log 2 d + 1) + 1 := fun m hm ↦ by
      induction m with
      | zero => simp [bitLen_def]
      | succ m ih =>
        rw [Finset.prod_range_succ]
        have := bitLen_mul_le (∏ k ∈ Finset.range m, (f k).den) (f m).den
        have := ih (by omega); have := hf_den m (by omega)
        exact (show _ ≤ m * (Nat.log 2 d + 1) + 1 + (Nat.log 2 d + 1) by omega).trans_eq (by ring)
    have : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le one_lt_two (by omega)
    have := Nat.mul_le_mul_right (Nat.log 2 d + 1) (by omega : d + 1 + 1 ≤ 2 * d)
    have : (d + 1) * (Nat.log 2 d + 1) + (Nat.log 2 d + 1) =
      (d + 1 + 1) * (Nat.log 2 d + 1) := by ring
    exact (hpb (d + 1) le_rfl).trans (by omega)
  have hgen := approxOptDesignProbRat_bitCost_le_of_commonDen hd hf_mem
    ⟨D_f, Finset.prod_pos fun k _ ↦ (f k).pos,
      fun k hk ↦ Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega)), hDf_bit⟩
  obtain ⟨hlog1, hnatlog⟩ := natLog_le_logb hd
  have hinner : 29 * (d : ℝ) * Real.logb 2 d + ((2 * d * (Nat.log 2 d + 1) : ℕ) : ℝ) ≤
      33 * (d : ℝ) * Real.logb 2 d := by
    push_cast; have := mul_le_mul_of_nonneg_left
      (by linarith : (Nat.log 2 d : ℝ) + 1 ≤ 2 * Real.logb 2 d) (Nat.cast_nonneg d); linarith
  exact (hgen.trans (show _ ≤ 127845780 * (d : ℝ) ^ 5 * (33 * (d : ℝ) * Real.logb 2 d) ^ 2 by
    gcongr)).trans_eq (by ring)

/-! ### Step-counting Bernoulli decoder and `O(n H(f) d log(n / ε))` complexity -/

private def countItemTestsWithSteps {n T : ℕ} (useIncl : Bool)
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) (i : Fin n) : ℕ × ℕ × ℕ :=
  Fin.foldl T (fun acc t ↦ let hit := if useIncl then M t i else !M t i
    (if hit then acc.1 + 1 else acc.1, if hit && Y t then acc.2.1 + 1 else acc.2.1, acc.2.2 + 2))
    (0, 0, 0)
private lemma countItemTestsWithSteps_spec {n T : ℕ} (useIncl : Bool)
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) (i : Fin n) :
    (countItemTestsWithSteps useIncl M Y i).1 =
      (Finset.univ.filter fun t : Fin T ↦ (if useIncl then M t i else !M t i) = true).card ∧
    (countItemTestsWithSteps useIncl M Y i).2.1 = (Finset.univ.filter fun t : Fin T ↦
      ((if useIncl then M t i else !M t i) && Y t) = true).card ∧
    (countItemTestsWithSteps useIncl M Y i).2.2 = 2 * T := by
  have hgen : ∀ (k : ℕ) (p q : Fin k → Bool),
      let res := Fin.foldl k (fun acc (t : Fin k) ↦
        (if p t then acc.1 + 1 else acc.1,
          if p t && q t then acc.2.1 + 1 else acc.2.1, acc.2.2 + 2)) (0, 0, 0)
      res.1 = (Finset.univ.filter fun t : Fin k ↦ p t = true).card ∧
      res.2.1 = (Finset.univ.filter fun t : Fin k ↦ (p t && q t) = true).card ∧
      res.2.2 = 2 * k := fun k ↦ by
    induction k with
    | zero => intro p q; simp [Fin.foldl_zero]
    | succ k ih =>
      intro p q; obtain ⟨h1, h2, h3⟩ := ih (fun t ↦ p t.castSucc) (fun t ↦ q t.castSucc)
      have hc : ∀ r : Fin (k + 1) → Bool, (Finset.univ.filter fun t ↦ r t = true).card =
          (Finset.univ.filter fun t : Fin k ↦ r t.castSucc = true).card +
            if r (Fin.last k) then 1 else 0 := fun r ↦ by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      exact ⟨by simp only [Fin.foldl_succ_last, h1, hc p]; cases p (Fin.last k) <;> simp,
        by simp only [Fin.foldl_succ_last, h2, hc (fun t ↦ p t && q t)]
           cases (p (Fin.last k) && q (Fin.last k)) <;> simp,
        by simp only [Fin.foldl_succ_last, h3]; omega⟩
  exact hgen T (fun t ↦ if useIncl then M t i else !M t i) Y
private def decodeLoopWithSteps {n T : ℕ} (useIncl : Bool) (decideItem : ℕ → ℕ → Bool)
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : Finset (Fin n) × ℕ :=
  Fin.foldl n (fun acc i ↦ let res := countItemTestsWithSteps useIncl M Y i
    (if decideItem res.1 res.2.1 then insert i acc.1 else acc.1, acc.2 + res.2.2 + 1)) (∅, 0)
private lemma decodeLoopWithSteps_spec {n T : ℕ} (useIncl : Bool) (decideItem : ℕ → ℕ → Bool)
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    (decodeLoopWithSteps useIncl decideItem M Y).1 = Finset.univ.filter (fun i : Fin n ↦
      decideItem (countItemTestsWithSteps useIncl M Y i).1
        (countItemTestsWithSteps useIncl M Y i).2.1 = true) ∧
    (decodeLoopWithSteps useIncl decideItem M Y).2 = 2 * n * T + n := by
  have hfold : ∀ (m : ℕ) (pred : Fin m → Bool) (step k : ℕ) (hk : k ≤ m),
      let res := Fin.foldl k (fun acc (j : Fin k) ↦
        let i : Fin m := ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩
        (if pred i then insert i acc.1 else acc.1, acc.2 + step + 1)) (∅, 0)
      res.1 = Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ pred i = true) ∧
      res.2 = k * step + k := fun m pred step k hk ↦ by
    induction k with
    | zero => exact ⟨by ext i; simp [Fin.foldl_zero], by simp [Fin.foldl_zero]⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, by rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc]; rw [h2]; ring⟩
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc]; rw [h1]; ext i
      by_cases hp : pred ⟨k, hk⟩ = true
      · simp only [Fin.val_last, hp, ↓reduceIte, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self k, heq ▸ hp⟩)
            fun ⟨hlt, hpi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hpi⟩,
          fun ⟨hlt, hpi⟩ ↦ if hik : i.1 = k then Or.inl (Fin.ext hik) else Or.inr ⟨by omega, hpi⟩⟩
      · simp only [Fin.val_last, hp, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hlt, hpi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hpi⟩, fun ⟨hlt, hpi⟩ ↦
          ⟨by have : i.1 ≠ k := fun heq ↦ hp ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hpi); omega, hpi⟩⟩
  rw [show decodeLoopWithSteps useIncl decideItem M Y = Fin.foldl n (fun acc (j : Fin n) ↦
      let i : Fin n := ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩
      (if decideItem (countItemTestsWithSteps useIncl M Y i).1
          (countItemTestsWithSteps useIncl M Y i).2.1
        then insert i acc.1 else acc.1, acc.2 + 2 * T + 1)) (∅, 0) by
    dsimp [decodeLoopWithSteps]; congr 1; funext acc i
    simp [(countItemTestsWithSteps_spec useIncl M Y i).2.2]]
  obtain ⟨h1, h2⟩ := hfold n (fun i ↦ decideItem (countItemTestsWithSteps useIncl M Y i).1
    (countItemTestsWithSteps useIncl M Y i).2.1) (2 * T) n le_rfl
  exact ⟨by rw [h1]; ext i; simp, by rw [h2]; ring⟩

/-- Step-counting Bernoulli decoder that explicitly loops over all `n` items and `T` tests,
accumulating `(m_i, m_i^+)` when `q ≤ 1 / 2` (Rule 1) or `(s_i, s_i^+)` when `q > 1 / 2` (Rule 2),
and returning `(decodedSet, steps)` (`thm:main`(d)). -/
noncomputable def bernoulliDecodeWithSteps (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {n T : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) : Finset (Fin n) × ℕ := by
  classical exact if q ≤ 1 / 2 then
    decodeLoopWithSteps true (fun cnt pos ↦
      decide ((itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 < (pos : ℝ) / cnt)) M Y
  else decodeLoopWithSteps false (fun cnt pos ↦
      decide ((pos : ℝ) / cnt ≤ (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2)) M Y

/-- `bernoulliDecodeWithSteps` decodes identically to `bernoulliDecode` (`thm:main`(d)). -/
theorem bernoulliDecodeWithSteps_fst (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {n T : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    (bernoulliDecodeWithSteps f d q M Y).1 = bernoulliDecode f d q M Y := by
  classical rw [bernoulliDecodeWithSteps, bernoulliDecode_def]; split_ifs with hq
  · rw [(decodeLoopWithSteps_spec true _ M Y).1, decodeRule1_def]; ext i
    have h := countItemTestsWithSteps_spec true M Y i
    simp [itemInclTests_def, itemInclPosTests_def, h.1, h.2.1]
  · rw [(decodeLoopWithSteps_spec false _ M Y).1, decodeRule2_def]; ext i
    have h := countItemTestsWithSteps_spec false M Y i
    simp [itemExclTests_def, itemExclPosTests_def, h.1, h.2.1]
/-- Exact elementary step count `2 * n * T + n` of `bernoulliDecodeWithSteps` (`thm:main`(d)). -/
theorem bernoulliDecodeWithSteps_snd (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {n T : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    (bernoulliDecodeWithSteps f d q M Y).2 = 2 * n * T + n := by
  classical rw [bernoulliDecodeWithSteps]; split_ifs <;> exact (decodeLoopWithSteps_spec _ _ M Y).2
/-- Upper bound `steps ≤ 2 * n * T + n` on `bernoulliDecodeWithSteps` (`thm:main`(d)). -/
theorem bernoulliDecodeWithSteps_snd_le (f : ℕ → ℝ) (d : ℕ) (q : ℝ) {n T : ℕ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) :
    (bernoulliDecodeWithSteps f d q M Y).2 ≤ 2 * n * T + n :=
  (bernoulliDecodeWithSteps_snd f d q M Y).le
private lemma decode_complexity_of_reqTests_le {f : ℕ → ℝ} {n d : ℕ} {ε p q C : ℝ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo 0 1) (hp : p ∈ Set.Ioo 0 1) (hC : 0 ≤ C)
    (hreq : reqTests f n d ε p ≤ C * reqTests f n d ε (optDesignProb f d))
    (M : Matrix (Fin (Nat.ceil (reqTests f n d ε p))) (Fin n) Bool)
    (Y : Fin (Nat.ceil (reqTests f n d ε p)) → Bool) :
    ((bernoulliDecodeWithSteps f d q M Y).2 : ℝ) ≤
      (1504068 * C + 3) * (n : ℝ) * sensitivityParam f d * (d : ℝ) *
        Real.logb 2 ((n : ℝ) / ε) := by
  rw [bernoulliDecodeWithSteps_snd]; push_cast
  have hceil := (Nat.ceil_lt_add_one
    (reqTests_nonneg (n := n) hd (by omega) hf_mono hf_mem hf_lt hε hp)).le
  obtain ⟨qStar, hqStar_mem, hqStar_le⟩ :=
    exists_reqTestsUpper_le_sensitivityParam hd (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε
  have hopt_le := (reqTests_le_reqTestsUpper hd (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε
    (optDesignProb_mem_Ioo f d)).trans ((reqTestsUpper_optDesignProb_le hd (by omega : 1 ≤ n)
      hf_mono hf_mem hf_lt hε hqStar_mem).trans hqStar_le)
  have hH1 : 1 ≤ sensitivityParam f d := by
    obtain ⟨L, U, hLU, hUd, hfLU, hEq⟩ := exists_lt_sensitivityParam_eq hd hf_mono hf_lt
    rw [hEq]; have hβ_pos := intervalBeta_pos hLU hUd
    have hgap_pos : 0 < f U - f L := sub_pos.mpr hfLU
    have hβ_le : intervalBeta d L U ≤ (U : ℝ) - L := min_le_left _ _
    have : f U - f L ≤ 1 := by
      have := hf_mono hUd; have := hf_mono (Nat.zero_le L); linarith [(hf_mem 0).1, (hf_mem d).2]
    simpa using pow_le_pow_left₀ zero_le_one (show 1 ≤ 1 / intervalBeta d L U *
      (((U : ℝ) - L) / (f U - f L)) by
      rw [one_div, inv_mul_eq_div, div_div, one_le_div (mul_pos hgap_pos hβ_pos)]; nlinarith) 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.logb 2 ((n : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ hε.1]; nlinarith [hε.2])
  have hlog2 : Real.logb 2 (2 * (n : ℝ) / ε) ≤ 2 * Real.logb 2 ((n : ℝ) / ε) := by
    rw [mul_div_assoc, Real.logb_mul (by norm_num) (div_ne_zero (by linarith) hε.1.ne'),
      Real.logb_self_eq_one (by norm_num)]; linarith
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hprod1 : 1 ≤ sensitivityParam f d * (d : ℝ) * Real.logb 2 ((n : ℝ) / ε) := by
    have : 1 ≤ sensitivityParam f d * (d : ℝ) := (by nlinarith); nlinarith
  have hopt_le2 : reqTests f n d ε (optDesignProb f d) ≤
      752034 * sensitivityParam f d * (d : ℝ) * Real.logb 2 ((n : ℝ) / ε) := by
    have := mul_le_mul_of_nonneg_left hlog2
      (show (0 : ℝ) ≤ 376017 * sensitivityParam f d * (d : ℝ) by positivity); linarith
  have hT_le : (Nat.ceil (reqTests f n d ε p) : ℝ) ≤
      (752034 * C + 1) * sensitivityParam f d * (d : ℝ) * Real.logb 2 ((n : ℝ) / ε) := by
    have := mul_le_mul_of_nonneg_left hopt_le2 hC; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith

/-- Decoding complexity `O(n H(f) d log₂(n / ε))` at `T = ⌈Γ(q*)⌉` (`thm:main`(d)). -/
theorem bernoulliDecodeWithSteps_complexity_le {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo 0 1)
    (M : Matrix (Fin (Nat.ceil (reqTests f n d ε (optDesignProb f d)))) (Fin n) Bool)
    (Y : Fin (Nat.ceil (reqTests f n d ε (optDesignProb f d))) → Bool) :
    ((bernoulliDecodeWithSteps f d q M Y).2 : ℝ) ≤
      1504071 * (n : ℝ) * sensitivityParam f d * (d : ℝ) * Real.logb 2 ((n : ℝ) / ε) :=
  (decode_complexity_of_reqTests_le (q := q) (C := 1) hd hn hf_mono hf_mem hf_lt hε
      (optDesignProb_mem_Ioo f d) zero_le_one (by rw [one_mul]) M Y).trans_eq (by ring)
/-- Decoding complexity `O(n H(f) d log₂(n / ε))` at `T = ⌈Γ(q̂_global)⌉` (`thm:main`(c)–(d)). -/
theorem bernoulliDecodeWithSteps_complexity_approx_le {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo 0 1)
    (M : Matrix (Fin (Nat.ceil (reqTests f n d ε (approxOptDesignProb f d)))) (Fin n) Bool)
    (Y : Fin (Nat.ceil (reqTests f n d ε (approxOptDesignProb f d))) → Bool) :
    ((bernoulliDecodeWithSteps f d q M Y).2 : ℝ) ≤
      770082819 * (n : ℝ) * sensitivityParam f d * (d : ℝ) * Real.logb 2 ((n : ℝ) / ε) := by
  have hexp2 : Real.exp 2 ≤ 8 := by
    have := pow_le_pow_left₀ (Real.exp_nonneg 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 27182818286 / 10000000000) 2
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [sq, ← Real.exp_add]; norm_num]; linarith
  exact (decode_complexity_of_reqTests_le (q := q) (C := 512) hd hn hf_mono hf_mem hf_lt hε
    (approxOptDesignProb_mem_Ioo f d) (by norm_num)
    ((reqTests_approxOptDesignProb_le hd (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (reqTests_nonneg hd (by omega) hf_mono hf_mem hf_lt hε (optDesignProb_mem_Ioo f d))))
    M Y).trans_eq (by ring)

end Papers.arxiv_2102_10256
