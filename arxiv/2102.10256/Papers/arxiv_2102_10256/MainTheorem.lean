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

public import Papers.arxiv_2102_10256.Defs
public import Papers.arxiv_2102_10256.SensitivityBound
public import Papers.arxiv_2102_10256.DecodingError
public import Papers.arxiv_2102_10256.TestComplexity

/-!
# Generalized Group Testing: Combined Main Achievability Theorem and Remarks

Formalizes the four-part main achievability theorem (`thm:main`), its computable rational
design-parameter approximation (`thm:main`(c)), and the universal and power-linear test-count upper
bounds (`remark:ub`).

## Main declarations

- **Combined achievability theorem (`thm:main`)**: `thm_main`, `thm_main_computable_design`.
- **Test-count upper bounds (`remark:ub`)**: `remark_ub_general`, `remark_ub_powerLinear`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{thm:main}`,
  `\label{thm1:item2}` (`main_results.tex:59-78`): `thm_main`, `thm_main_computable_design`.
- `\label{remark:ub}` (`main_results.tex:86-89`): `remark_ub_general`, `remark_ub_powerLinear`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal

/-! ### Combined four-part achievability theorem (`thm:main`) and `remark:ub` -/

/-- **Theorem `thm:main` (`main_results.tex:59-78`)**: combined four-part performance guarantee
for the non-adaptive Bernoulli group-testing design and decoder:
(a) decoding error probability is at most `ε` whenever `T ≥ Γ(q)`;
(b) optimal design probability `q*` satisfies
    `⌈Γ(q*)⌉ ≤ 376017 P_min(q*) H(f) d log₂(2n / ε) + 1 ≤ 376017 H(f) d log₂(2n / ε) + 1`;
(c) grid search finds `q̂ ∈ (0, 1)` with `Γ(q̂) ≤ 64 e² Γ(q*)`;
(d) the step-counting decoder `bernoulliDecodeWithSteps` agrees with `bernoulliDecode` and
    executes at most `1504071 n H(f) d log₂(n / ε)` operations at `T = ⌈Γ(q*)⌉`. -/
theorem thm_main {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ {T : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1),
      reqTests f n d ε q ≤ (T : ℝ) →
        (bernoulliDesignMeasure f hf_mem n d T hdn.le q (Ioo_subset_Icc_self hq)).real
          {ω | bernoulliDecode f d q ω.2.1 ω.2.2 ≠ ω.1} ≤ ε) ∧
    ((Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
        376017 * minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d * (d : ℝ) *
          Real.logb 2 (2 * (n : ℝ) / ε) + 1 ∧
      376017 * minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d * (d : ℝ) *
          Real.logb 2 (2 * (n : ℝ) / ε) + 1 ≤
        376017 * sensitivityParam f d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1) ∧
    (approxOptDesignProb f d ∈ Set.Ioo (0 : ℝ) 1 ∧
      reqTests f n d ε (approxOptDesignProb f d) ≤
        64 * Real.exp 2 * reqTests f n d ε (optDesignProb f d)) ∧
    (∀ (q : ℝ)
      (M : Matrix (Fin (Nat.ceil (reqTests f n d ε (optDesignProb f d)))) (Fin n) Bool)
      (Y : Fin (Nat.ceil (reqTests f n d ε (optDesignProb f d))) → Bool),
        (bernoulliDecodeWithSteps f d q M Y).1 = bernoulliDecode f d q M Y ∧
        ((bernoulliDecodeWithSteps f d q M Y).2 : ℝ) ≤
          1504071 * (n : ℝ) * sensitivityParam f d * (d : ℝ) *
            Real.logb 2 ((n : ℝ) / ε)) := by
  have hn : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hb1, _⟩ := reqTests_ceil_le hd hn hf_mono hf_mem hf_lt hε
  have hq := optDesignProb_mem_Ioo f d
  have hpmin_le1 : minTestSensitivity f d (optDesignProb f d) ≤ 1 :=
    minTestSensitivity_le_one hd hf_mono hf_mem hq
  have hH_nn : 0 ≤ sensitivityParam f d :=
    (sensitivityParam_pos hd hf_mono hf_lt).le
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num)
    ((one_le_div hε.1).mpr (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith [hε.2]))
  have hmid : 376017 * minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d *
      (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1 ≤
      376017 * sensitivityParam f d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpmin_le1 (by norm_num : (0 : ℝ) ≤ 376017))
          hH_nn)
        (Nat.cast_nonneg d))
      hlog_nn
    linarith [show 376017 * (1 : ℝ) * sensitivityParam f d * (d : ℝ) *
      Real.logb 2 (2 * (n : ℝ) / ε) =
      376017 * sensitivityParam f d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) by ring]
  refine ⟨fun {T q} hq hT ↦ bernoulliDecode_error_le hd hdn.le hf_mono hf_mem hf_lt hε hq hT,
    ⟨hb1, hmid⟩,
    ⟨approxOptDesignProb_mem_Ioo f d,
      reqTests_approxOptDesignProb_le hd hn hf_mono hf_mem hf_lt hε⟩,
    fun q M Y ↦ ⟨bernoulliDecodeWithSteps_fst f d q M Y,
      bernoulliDecodeWithSteps_complexity_le hd hn2 hf_mono hf_mem hf_lt hε M Y⟩⟩

/-- Computable rational design-parameter approximation for `thm:main`(c) (`main_results.tex:73-74`):
for rational monotone `f : ℕ → ℚ` taking values in `[0, 1]` with `f 0 < f d` and denominator
bit-length at most `⌊log₂ d⌋ + 1` on `{0, ..., d}` (`2 ≤ d`, `1 ≤ n`, `ε ∈ (0, 1)`),
`approxOptDesignProbRatWithCost f d` computes `q̂ ∈ (0, 1)` with `Γ(q̂) ≤ 64 e² Γ(q*)` in at most
`139224054420 d⁷ (log₂ d)²` bit operations. -/
theorem thm_main_computable_design {f : ℕ → ℚ} {n d : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℚ) 1) (hf_lt : f 0 < f d)
    (hf_den : ∀ k ≤ d, bitLen (f k).den ≤ Nat.log 2 d + 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (approxOptDesignProbRat f d : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      reqTests (fun x ↦ (f x : ℝ)) n d ε (approxOptDesignProbRat f d : ℝ) ≤
        64 * Real.exp 2 *
          reqTests (fun x ↦ (f x : ℝ)) n d ε (optDesignProb (fun x ↦ (f x : ℝ)) d) ∧
      ((approxOptDesignProbRatWithCost f d).2 : ℝ) ≤
        139224054420 * (d : ℝ) ^ 7 * (Real.logb 2 d) ^ 2 :=
  ⟨approxOptDesignProbRat_mem_Ioo f d,
    reqTests_approxOptDesignProbRat_le (by omega) hn hf_mono hf_mem hf_lt hε,
    approxOptDesignProbRat_bitCost_le hd (fun k _ ↦ hf_mem k) hf_den⟩

private lemma logb_two_mul_div_le_two_mul {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ Real.logb 2 ((n : ℝ) / ε) ∧ 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) ∧
      Real.logb 2 (2 * (n : ℝ) / ε) ≤ 2 * Real.logb 2 ((n : ℝ) / ε) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / ε := (le_div_iff₀ hε.1).mpr (by nlinarith [hε.2])
  have hlog1 : 1 ≤ Real.logb 2 ((n : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2_le
  have hsplit : Real.logb 2 (2 * (n : ℝ) / ε) = 1 + Real.logb 2 ((n : ℝ) / ε) := by
    rw [mul_div_assoc, Real.logb_mul (by norm_num) (div_ne_zero (by linarith) hε.1.ne'),
      Real.logb_self_eq_one (by norm_num)]
  exact ⟨hlog1, by linarith, by linarith⟩

/-- **Remark `remark:ub` (`main_results.tex:86-89`, general bound)**: combining `thm:main`(b) with
`lem:sensi:para:bound` yields the universal `O(d² (log₂ log₂ d + 2)² log₂(n / ε))` upper bound on
the required number of tests. -/
theorem remark_ub_general {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
      12032545 / (f d - f 0) ^ 2 * (d : ℝ) ^ 2 *
        (Real.logb 2 (Real.logb 2 d) + 2) ^ 2 * Real.logb 2 ((n : ℝ) / ε) := by
  have hub := (reqTests_ceil_le (by omega : 1 ≤ d) (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε).2
  have hH := (sensitivityParam_bound hd hf_mono hf_lt).2
  obtain ⟨hlog1, hlog0, hlog2⟩ := logb_two_mul_div_le_two_mul hn hε
  have hlogd1 : 1 ≤ Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)) := Real.logb_nonneg (by norm_num) hlogd1
  have hinv_ge1 : 1 ≤ 1 / (f d - f 0) ^ 2 := (one_le_div (sq_pos_of_pos (sub_pos.mpr hf_lt))).mpr
    (by nlinarith [(hf_mem 0).1, (hf_mem d).2, hf_lt])
  have h1_le : 1 ≤ 1 / (f d - f 0) ^ 2 * (d : ℝ) ^ 2 *
      (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * Real.logb 2 ((n : ℝ) / ε) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hinv_ge1 (by nlinarith)) (by nlinarith)) hlog1
  have hmul : 376017 * sensitivityParam f d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) ≤
      12032544 / (f d - f 0) ^ 2 * (d : ℝ) ^ 2 *
        (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * Real.logb 2 ((n : ℝ) / ε) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
      (Nat.cast_nonneg d)) hlog2 hlog0 (by positivity)).trans_eq (by ring)
  linarith [show (12032544 / (f d - f 0) ^ 2 + 1 / (f d - f 0) ^ 2) * (d : ℝ) ^ 2 *
      (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * Real.logb 2 ((n : ℝ) / ε) =
    12032545 / (f d - f 0) ^ 2 * (d : ℝ) ^ 2 *
      (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * Real.logb 2 ((n : ℝ) / ε) by ring]

/-- **Remark `remark:ub` (`main_results.tex:86-89`, Example `ex:dwf` bound)**: for the power-linear
test function `f(x) = min(x / d^w, 1)` (`w ∈ [0, 1]`), the required number of tests scales as
`O(d^{1+w} log₂(n / ε))`. -/
theorem remark_ub_powerLinear {n d : ℕ} {w ε : ℝ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (Nat.ceil (reqTests (powerLinearTestFn d w) n d ε
        (optDesignProb (powerLinearTestFn d w) d)) : ℝ) ≤
      20304919 * (d : ℝ) ^ (1 + w) * Real.logb 2 ((n : ℝ) / ε) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hf_mono := monotone_powerLinearTestFn hd hw.1
  have hf_mem := powerLinearTestFn_mem_Icc hd hw.1
  have hf_lt : powerLinearTestFn d w 0 < powerLinearTestFn d w d := by
    have h0 : powerLinearTestFn d w 0 = 0 := by
      rw [powerLinearTestFn_of_le (by exact_mod_cast (Real.rpow_pos_of_pos hd_pos w).le)]; simp
    have hdw_le : (d : ℝ) ^ w ≤ (d : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd_ge1 hw.2
    have h1 : powerLinearTestFn d w d = 1 := by
      by_cases h : (d : ℝ) ≤ (d : ℝ) ^ w
      · rw [powerLinearTestFn_of_le h, le_antisymm hdw_le h, div_self hd_pos.ne']
      · exact powerLinearTestFn_of_lt (not_le.mp h)
    linarith
  have hub := (reqTests_ceil_le hd (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε).2
  have hH := sensitivityParam_powerLinearTestFn_le_general hd hw
  obtain ⟨hlog1, hlog0, hlog2⟩ := logb_two_mul_div_le_two_mul hn hε
  have hrpow : (d : ℝ) ^ w * (d : ℝ) = (d : ℝ) ^ (1 + w) := by
    rw [Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
  have h1_le : (1 : ℝ) ≤ (d : ℝ) ^ (1 + w) := Real.one_le_rpow hd_ge1 (by linarith [hw.1])
  have hstep : 376017 * sensitivityParam (powerLinearTestFn d w) d * (d : ℝ) *
      Real.logb 2 (2 * (n : ℝ) / ε) ≤
      20304918 * (d : ℝ) ^ (1 + w) * Real.logb 2 ((n : ℝ) / ε) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
      hd_pos.le) hlog2 hlog0 (by positivity)).trans_eq (by rw [← hrpow]; ring)
  nlinarith

end Papers.arxiv_2102_10256
