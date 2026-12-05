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
public import Papers.arxiv_2102_10256.SensitivityExistence
public import Papers.arxiv_2102_10256.TestComplexity
public import Papers.arxiv_2102_10256.Matching

/-!
# Generalized Group Testing: Special Models and Noisy Measurement Regime

Evaluates `H(f)`, `h(f)`, and sparse-regime sample-complexity scaling for classical, threshold,
linear, and noisy measurement functions (`coro:special:cases` and `coro:noisy:function`).

## Main declarations

- **Classical, threshold, and linear test functions (`coro:special:cases`)**:
  `sensitivityParam_classicalTestFn`, `concentrationParam_classicalTestFn`, `coro_classical`,
  `sensitivityParam_thresholdTestFn`, `concentrationParam_thresholdTestFn`, `coro_threshold`,
  `sensitivityParam_linearTestFn_le`, `sensitivityParam_linearTestFn_le_four`,
  `concentrationParam_linearTestFn_eq`, `le_concentrationParam_linearTestFn`, `coro_linear`.
- **Noisy measurement regime (`coro:noisy:function`)**: `matchingFactor_bounds`,
  `concentrationParam_classicalNoisyTestFn_le`, `coro_noisy_sampleComplexity`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{coro:special:cases}`,
  `\label{coro_linear}` (`main_results.tex:152-176`, `proof_coros.tex:1-143`):
  `coro_classical`, `coro_threshold`, `coro_linear`.
- `\label{coro:noisy:function}` (`main_results.tex:207-210`, `proof_coros.tex:144-164`):
  `matchingFactor_bounds`, `concentrationParam_classicalNoisyTestFn_le`,
  `coro_noisy_sampleComplexity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_10256

/-! ### Elementary binomial, exponential, and sparse-regime helpers -/

private lemma hypergeometricWeight_zero_toReal {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n - d) :
    (TauCeti.Probability.hypergeometricWeight n d χ 0).toReal =
      ∏ i ∈ Finset.range χ, (((n - d - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
  have hχn : χ ≤ n := by omega
  rw [TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le χ), Nat.choose_zero_right,
    Nat.sub_zero, Nat.cast_one, one_mul, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.prod_div_distrib]
  have hfac_pos : (0 : ℝ) < (χ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos χ)
  have h1 : (((n - d).choose χ : ℕ) : ℝ) * (χ.factorial : ℝ) =
      ∏ i ∈ Finset.range χ, ((n - d - i : ℕ) : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose (n - d) χ
    rw [Nat.descFactorial_eq_prod_range, mul_comm] at this; exact_mod_cast this.symm
  have h2 : ((n.choose χ : ℕ) : ℝ) * (χ.factorial : ℝ) =
      ∏ i ∈ Finset.range χ, ((n - i : ℕ) : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n χ
    rw [Nat.descFactorial_eq_prod_range, mul_comm] at this; exact_mod_cast this.symm
  rw [← h1, ← h2, mul_div_mul_right _ _ hfac_pos.ne']

private lemma div_pow_le_choose {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) ^ d ≤ (n.choose d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hprod : ∏ _i ∈ Finset.range d, ((n : ℝ) / (d : ℝ)) ≤
      ∏ i ∈ Finset.range d, (((n - i : ℕ) : ℝ) / ((d - i : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hdi_pos : (0 : ℝ) < ((d - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd_pos hdi_pos, Nat.cast_sub (by omega : i ≤ n),
      Nat.cast_sub (by omega : i ≤ d)]
    have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith
  have hnum : ∏ i ∈ Finset.range d, ((n - i : ℕ) : ℝ) = (n.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range n d).symm
  have hden : ∏ i ∈ Finset.range d, ((d - i : ℕ) : ℝ) = (d.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range d d).symm
  have hden_pos : (0 : ℝ) < (d.descFactorial d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
  rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib, hnum, hden,
    le_div_iff₀ hden_pos] at hprod
  have hch : (n.descFactorial d : ℝ) = (n.choose d : ℝ) * (d.descFactorial d : ℝ) := by
    rw [Nat.descFactorial_self, mul_comm]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
  rw [hch] at hprod; exact le_of_mul_le_mul_right hprod hden_pos

private lemma logb_choose_ge_mul_logb_div {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤ Real.logb 2 (n.choose d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))
      = Real.logb 2 (((n : ℝ) / (d : ℝ)) ^ d) := (Real.logb_pow 2 ((n : ℝ) / (d : ℝ)) d).symm
    _ ≤ Real.logb 2 (n.choose d) :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos (div_pos hn_pos hd_pos) d)
          (div_pow_le_choose hd1 hdn)

private lemma mul_one_sub_pow_le_one {d : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (d : ℝ) * q * (1 - q) ^ d ≤ 1 := by
  by_cases hdq : (d : ℝ) * q ≤ 1
  · have hpow : (1 - q) ^ d ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq.2.le) (by linarith [hq.1])
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hq.1.le]
  · push Not at hdq
    have hpow : (1 - q) ^ d ≤ Real.exp (-(d : ℝ) * q) := by
      calc (1 - q) ^ d ≤ (Real.exp (-q)) ^ d :=
            pow_le_pow_left₀ (sub_nonneg.mpr hq.2.le) (by linarith [Real.add_one_le_exp (-q)]) d
        _ = Real.exp (-(d : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul : (d : ℝ) * q * Real.exp (-(d : ℝ) * q) ≤ 1 := by
      rw [show -(d : ℝ) * q = -((d : ℝ) * q) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp ((d : ℝ) * q)]
    nlinarith [Real.exp_pos (-(d : ℝ) * q)]

private lemma itemInclSensitivity_step_zero {f : ℕ → ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hconst : ∀ k, 1 ≤ k → f (k + 1) = f k) (q : ℝ) :
    itemInclSensitivity f d q = (f 1 - f 0) * (1 - q) ^ d := by
  rw [itemInclSensitivity_eq_sum f hd1 q]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd1; rw [hm, Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range m, ((m + 1 - 1).choose (k + 1) : ℝ) * q ^ (k + 1) *
      (1 - q) ^ (m + 1 - (k + 1)) * (f (k + 1 + 1) - f (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hconst (k + 1) (by omega)]
  rw [hz]; simp; ring

private lemma sparse_regime_logb_bounds {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        d < n ∧
        (1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n ≤
          (1 - ε) * Real.logb 2 (n.choose d) - 1 ∧
        Real.logb 2 (2 * (n : ℝ) / ε) ≤ (Real.logb 2 (2 / ε) + 1) * Real.logb 2 n := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2; have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hprod_pos : 0 < (1 - ε) * (1 - θ) := mul_pos h1ε h1θ
  let B : ℝ := (2 : ℝ) ^ (2 / ((1 - ε) * (1 - θ)))
  refine ⟨max 4 (Nat.ceil B + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  dsimp only; intro hd1
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd_pos : (0 : ℝ) < Nat.floor ((n : ℝ) ^ θ) := Nat.cast_pos.mpr hd1
  have hd_le_rpow : (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ (n : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le θ)
  have hdn : Nat.floor ((n : ℝ) ^ θ) < n := Nat.cast_lt.mp
    (hd_le_rpow.trans_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hθ.2))
  have hlogn_ge1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog_div : (1 - θ) * Real.logb 2 n ≤
      Real.logb 2 ((n : ℝ) / (Nat.floor ((n : ℝ) ^ θ) : ℝ)) := by
    rw [Real.logb_div hn_pos.ne' hd_pos.ne']
    have hlogd_le : Real.logb 2 (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ θ * Real.logb 2 n :=
      (Real.logb_le_logb_of_le (by norm_num) hd_pos hd_le_rpow).trans_eq
        (Real.logb_rpow_eq_mul_logb_of_pos hn_pos)
    linarith
  have hlogn_large : 2 ≤ (1 - ε) * (1 - θ) * Real.logb 2 n := by
    have hB_le_n : B ≤ (n : ℝ) := by
      have : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil B]
    have hlogB : 2 / ((1 - ε) * (1 - θ)) ≤ Real.logb 2 n :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) hB_le_n)
    have := mul_le_mul_of_nonneg_left hlogB hprod_pos.le
    rwa [mul_div_cancel₀ _ hprod_pos.ne'] at this
  have hd_ge1 : (1 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ θ) : ℝ) := Nat.one_le_cast.mpr hd1
  refine ⟨hdn, ?_, ?_⟩
  · have hch := logb_choose_ge_mul_logb_div hd1 hdn.le
    have h1 : (1 - ε) * (1 - θ) * (Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.logb 2 n ≤
        (1 - ε) * Real.logb 2 (n.choose (Nat.floor ((n : ℝ) ^ θ))) := by
      calc (1 - ε) * (1 - θ) * (Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.logb 2 n
          = (1 - ε) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * ((1 - θ) * Real.logb 2 n)) := by ring
        _ ≤ (1 - ε) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) *
              Real.logb 2 ((n : ℝ) / (Nat.floor ((n : ℝ) ^ θ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div hd_pos.le) h1ε.le
        _ ≤ (1 - ε) * Real.logb 2 (n.choose (Nat.floor ((n : ℝ) ^ θ))) :=
            mul_le_mul_of_nonneg_left hch h1ε.le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd_ge1 (by positivity : 0 ≤ (1 / 2) * (1 - ε) * (1 - θ)))
      (by linarith : 0 ≤ Real.logb 2 n)
    linarith [show (1 / 2) * (1 - ε) * (1 - θ) * 1 * Real.logb 2 n =
      (1 / 2) * (1 - ε) * (1 - θ) * Real.logb 2 n by ring]
  · rw [show 2 * (n : ℝ) / ε = (2 / ε) * (n : ℝ) by ring,
      Real.logb_mul (div_ne_zero (by norm_num) hε.1.ne') hn_pos.ne']
    have hlog2e_pos : 0 ≤ Real.logb 2 (2 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε.1]; linarith [hε.2])
    nlinarith

private lemma sparse_theta_of_param_bounds {F : ℕ → ℕ → ℝ} {θ ε H_c : ℝ} {p : ℕ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hHc : 1 ≤ H_c)
    (hF_mono : ∀ d : ℕ, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x : ℕ, 1 ≤ d → F d x ∈ Set.Icc 0 1)
    (hF_lt : ∀ d : ℕ, 1 ≤ d → F d 0 < F d d)
    (hH_ub : ∀ d : ℕ, 1 ≤ d → sensitivityParam (F d) d ≤ H_c * (d : ℝ) ^ p)
    (hh_lb : ∀ n d : ℕ, 1 ≤ d → d < n → (d : ℝ) ^ p ≤ concentrationParam (F d) n d) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        c₁ * (d : ℝ) ^ (p + 1) * Real.logb 2 n ≤
          (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
        (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
          c₂ * (d : ℝ) ^ (p + 1) * Real.logb 2 n := by
  obtain ⟨N₀, hN4, hsp⟩ := sparse_regime_logb_bounds hθ hε
  have hloge : 0 < Real.logb 2 (Real.exp 1) := by
    simp only [Real.logb, Real.log_exp]; exact div_pos zero_lt_one (Real.log_pos (by norm_num))
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  refine ⟨(1 / Real.logb 2 (Real.exp 1)) * ((1 / 2) * (1 - ε) * (1 - θ)),
    376017 * H_c * (Real.logb 2 (2 / ε) + 1) + 1, N₀, by positivity, ?_, fun n hn ↦ ?_⟩
  · have hle1 : 1 / Real.logb 2 (Real.exp 1) ≤ 2 := by
      simp only [Real.logb, Real.log_exp, one_div_div]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2e : 0 ≤ Real.logb 2 (2 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε.1]; linarith [hε.2])
    have hprod_le1 : (1 - ε) * (1 - θ) ≤ 1 := by nlinarith [hθ.1, hε.1, h1ε, h1θ]
    have hhalf : (1 / 2 : ℝ) * (1 - ε) * (1 - θ) ≤ 1 / 2 := by linarith
    have hlhs : (1 / Real.logb 2 (Real.exp 1)) * ((1 / 2) * (1 - ε) * (1 - θ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans (by linarith)
    have hrhs : 1 ≤ 376017 * H_c * (Real.logb 2 (2 / ε) + 1) + 1 := by nlinarith
    linarith
  · dsimp only; intro hd1
    obtain ⟨hdn, hlb_log, hub_log⟩ := hsp n hn hd1
    set d := Nat.floor ((n : ℝ) ^ θ)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hlogn_ge1 : 1 ≤ Real.logb 2 n := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ n))
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ (1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n := by positivity
      have hconc_nn : 0 ≤ concentrationParam (F d) n d :=
        (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ p).trans (hh_lb n d hd1 hdn)
      calc ((1 / Real.logb 2 (Real.exp 1)) * ((1 / 2) * (1 - ε) * (1 - θ))) *
              (d : ℝ) ^ (p + 1) * Real.logb 2 n
          = ((1 / Real.logb 2 (Real.exp 1)) * (d : ℝ) ^ p) *
              ((1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n) := by rw [pow_succ]; ring
        _ ≤ ((1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d) *
              ((1 - ε) * Real.logb 2 (n.choose d) - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hh_lb n d hd1 hdn) (by positivity))
              hlb_log hnonneg (mul_nonneg (by positivity) hconc_nn)
    · have hub := (reqTests_ceil_le hd1 (by omega : 1 ≤ n)
        (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1) hε).2
      have hlog_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num) (by
        rw [le_div_iff₀ hε.1]; have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
        linarith [hε.2])
      have hstep1 : 376017 * sensitivityParam (F d) d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) ≤
          376017 * (H_c * (d : ℝ) ^ p) * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hH_ub d hd1) (by norm_num)) (Nat.cast_nonneg d)) hlog_nn
      have h1_le : (1 : ℝ) ≤ (d : ℝ) ^ (p + 1) * Real.logb 2 n := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ (p + 1) := one_le_pow₀ hd_ge1; nlinarith
      have hid : 376017 * (H_c * (d : ℝ) ^ p) * (d : ℝ) *
          ((Real.logb 2 (2 / ε) + 1) * Real.logb 2 n) =
          376017 * H_c * (Real.logb 2 (2 / ε) + 1) * ((d : ℝ) ^ (p + 1) * Real.logb 2 n) := by
        rw [pow_succ]; ring
      nlinarith [mul_le_mul_of_nonneg_left hub_log
        (by positivity : 0 ≤ 376017 * (H_c * (d : ℝ) ^ p) * (d : ℝ))]

private lemma unit_param_finite_bounds {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hH : sensitivityParam f d = 1) (hh : concentrationParam f n d = 1) :
    (1 / Real.logb 2 (Real.exp 1)) * ((1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1) ≤
      (1 / Real.logb 2 (Real.exp 1)) * concentrationParam f n d *
        ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
    (Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
      376017 * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1 := by
  refine ⟨?_, ?_⟩
  · rw [hh, mul_one]
    have hloge : 0 < Real.logb 2 (Real.exp 1) := by
      simp only [Real.logb, Real.log_exp]; exact div_pos zero_lt_one (Real.log_pos (by norm_num))
    have hch := logb_choose_ge_mul_logb_div hd1 hdn.le
    have h1ε : 0 ≤ 1 - ε := (sub_pos.mpr hε.2).le
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · have h := (reqTests_ceil_le hd1 (by omega : 1 ≤ n) hf_mono hf_mem hf_lt hε).2
    rwa [hH, mul_one] at h

/-! ### Corollary `coro:special:cases`: classical, threshold, and linear test functions -/

/-- Exact sensitivity parameter `H(classicalTestFn) = 1` (`coro:special:cases`(a)). -/
theorem sensitivityParam_classicalTestFn {d : ℕ} (hd : 1 ≤ d) :
    sensitivityParam classicalTestFn d = 1 := by
  refine le_antisymm ?_ ?_
  · have h := sensitivityParam_le_of_lt (f := classicalTestFn) (d := d) (L := 0) (U := 1)
      zero_lt_one hd (by simp)
    have hβ : intervalBeta d 0 1 = 1 := by simp [intervalBeta_def]
    rw [hβ] at h; exact h.trans_eq (by simp)
  · simpa [classicalTestFn_of_one_le hd] using inv_sq_gap_le_sensitivityParam
      (f := classicalTestFn) hd monotone_classicalTestFn (by simp [classicalTestFn_of_one_le hd])

/-- Exact concentration parameter `h(classicalTestFn) = 1` (`coro:special:cases`(a)). -/
theorem concentrationParam_classicalTestFn {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    concentrationParam classicalTestFn n d = 1 := by
  have hf_lt : classicalTestFn 0 < classicalTestFn d := by simp [classicalTestFn_of_one_le hd1]
  refine le_antisymm ?_
    (one_le_concentrationParam hd1 hdn monotone_classicalTestFn classicalTestFn_mem_Icc hf_lt)
  set w0 := (TauCeti.Probability.hypergeometricWeight n d 1 0).toReal
  set w1 := (TauCeti.Probability.hypergeometricWeight n d 1 1).toReal
  have hw0_pos : 0 < w0 := ENNReal.toReal_pos
    ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d 1 0).mpr (by omega))
    (TauCeti.Probability.hypergeometricWeight_ne_top n d 1 0 (by omega))
  have hw1_pos : 0 < w1 := ENNReal.toReal_pos
    ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d 1 1).mpr (by omega))
    (TauCeti.Probability.hypergeometricWeight_ne_top n d 1 1 (by omega))
  have hsum_w : w0 + w1 = 1 := by
    have hs := TauCeti.Probability.sum_hypergeometricWeight (N := n) (K := d) (n := 1)
      hdn.le (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
    have hto := congrArg ENNReal.toReal hs
    rwa [ENNReal.toReal_add (TauCeti.Probability.hypergeometricWeight_ne_top n d 1 0 (by omega))
      (TauCeti.Probability.hypergeometricWeight_ne_top n d 1 1 (by omega)),
      ENNReal.toReal_one] at hto
  have hmean : hypergeomTestMean classicalTestFn n d 1 = w1 := by
    rw [hypergeomTestMean_eq_integral classicalTestFn 1 hdn.le,
      TauCeti.Probability.integral_hypergeometricMeasure classicalTestFn hdn.le,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [w1]
  have hvar : hypergeomTestVar classicalTestFn n d 1 = w0 * w1 := by
    rw [hypergeomTestVar_eq_sum_sq_sub hdn.le (by omega), hmean,
      ← hypergeomTestMean_def (fun a ↦ (classicalTestFn a) ^ 2),
      hypergeomTestMean_eq_integral _ 1 hdn.le,
      TauCeti.Probability.integral_hypergeometricMeasure _ hdn.le,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [classicalTestFn_zero, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
      smul_eq_mul, mul_zero, classicalTestFn_succ, one_pow, mul_one, zero_add]
    change w1 - w1 ^ 2 = w0 * w1; nlinarith
  have hvar_pos : 0 < hypergeomTestVar classicalTestFn n d 1 := by rw [hvar]; positivity
  have hle := concentrationParam_le_of_var_pos hd1 hdn monotone_classicalTestFn
    classicalTestFn_mem_Icc hf_lt (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hvar_pos
  rw [hmean, hvar, show 1 - w1 = w0 by linarith, mul_comm w1 w0, div_self (by positivity)] at hle
  exact hle

/-- **Corollary `coro:special:cases`(a)**: exact parameters `H = h = 1`, finite sample-complexity
bounds, and sparse-regime `Θ(d log n)` scaling for classical group testing. -/
theorem coro_classical {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ {n d : ℕ}, 1 ≤ d → d < n →
      sensitivityParam classicalTestFn d = 1 ∧ concentrationParam classicalTestFn n d = 1 ∧
      (1 / Real.logb 2 (Real.exp 1)) * ((1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1) ≤
        (1 / Real.logb 2 (Real.exp 1)) * concentrationParam classicalTestFn n d *
          ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
      (Nat.ceil (reqTests classicalTestFn n d ε (optDesignProb classicalTestFn d)) : ℝ) ≤
        376017 * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1) ∧
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        c₁ * (d : ℝ) * Real.logb 2 n ≤
          (1 / Real.logb 2 (Real.exp 1)) * concentrationParam classicalTestFn n d *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
        (Nat.ceil (reqTests classicalTestFn n d ε (optDesignProb classicalTestFn d)) : ℝ) ≤
          c₂ * (d : ℝ) * Real.logb 2 n := by
  refine ⟨fun {n d} hd1 hdn ↦ ⟨sensitivityParam_classicalTestFn hd1,
    concentrationParam_classicalTestFn hd1 hdn,
    unit_param_finite_bounds hd1 hdn hε monotone_classicalTestFn classicalTestFn_mem_Icc
      (by simp [classicalTestFn_of_one_le hd1]) (sensitivityParam_classicalTestFn hd1)
      (concentrationParam_classicalTestFn hd1 hdn)⟩, ?_⟩
  obtain ⟨c₁, c₂, N₀, hc1, hc12, hsp⟩ := sparse_theta_of_param_bounds (F := fun _ ↦ classicalTestFn)
    (H_c := 1) (p := 0) hθ hε le_rfl (fun _ _ ↦ monotone_classicalTestFn)
    (fun _ x _ ↦ classicalTestFn_mem_Icc x) (fun d hd ↦ by simp [classicalTestFn_of_one_le hd])
    (fun d hd ↦ by rw [sensitivityParam_classicalTestFn hd]; simp)
    (fun n d hd1 hdn ↦ by rw [concentrationParam_classicalTestFn hd1 hdn]; simp)
  exact ⟨c₁, c₂, N₀, hc1, hc12, fun n hn hd1 ↦ by simpa using hsp n hn hd1⟩

/-- Exact sensitivity parameter `H(thresholdTestFn l) = 1` for `l < d` (`coro:special:cases`(b)). -/
theorem sensitivityParam_thresholdTestFn {l d : ℕ} (hld : l < d) :
    sensitivityParam (thresholdTestFn l) d = 1 := by
  refine le_antisymm ?_ ?_
  · have h := sensitivityParam_le_of_lt (f := thresholdTestFn l) (d := d) (L := l) (U := l + 1)
      (Nat.lt_succ_self l) hld (by simp)
    have hβ : intervalBeta d l (l + 1) = 1 := by
      rw [intervalBeta_def]
      have h1 : ((l + 1 : ℕ) : ℝ) - (l : ℝ) = 1 := by push_cast; ring
      have h2 : 1 ≤ Real.sqrt ((l : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [show (0 : ℝ) ≤ l by positivity]
      have h3 : 1 ≤ Real.sqrt (((d - (l + 1) : ℕ) : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [show (0 : ℝ) ≤ ((d - (l + 1) : ℕ) : ℝ) by positivity]
      rw [h1, min_eq_left (le_min h2 h3)]
    rw [hβ, show ((l + 1 : ℕ) : ℝ) - (l : ℝ) = 1 by push_cast; ring] at h; simpa using h
  · simpa [hld] using inv_sq_gap_le_sensitivityParam (f := thresholdTestFn l) (d := d) (by omega)
      (monotone_thresholdTestFn l) (by simp [hld])

/-- Exact concentration parameter `h(thresholdTestFn l) = 1` for `l < d < n`
(`coro:special:cases`(b)). -/
theorem concentrationParam_thresholdTestFn {n d l : ℕ} (hld : l < d) (hdn : d < n) :
    concentrationParam (thresholdTestFn l) n d = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hf_lt : thresholdTestFn l 0 < thresholdTestFn l d := by simp [hld]
  refine le_antisymm ?_
    (one_le_concentrationParam hd1 hdn (monotone_thresholdTestFn l)
      (thresholdTestFn_mem_Icc l) hf_lt)
  let χ : ℕ := l + 1
  set p := (TauCeti.Probability.hypergeometricWeight n d χ χ).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos
    ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ χ).mpr (by dsimp [χ]; omega))
    (TauCeti.Probability.hypergeometricWeight_ne_top n d χ χ (by dsimp [χ]; omega))
  let a₀ : ℕ := χ - min χ (n - d)
  have ha₀_pos : 0 < (TauCeti.Probability.hypergeometricWeight n d χ a₀).toReal :=
    ENNReal.toReal_pos
      ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ a₀).mpr
        (by dsimp [χ, a₀]; omega))
      (TauCeti.Probability.hypergeometricWeight_ne_top n d χ a₀ (by dsimp [χ]; omega))
  have hp_lt1 : p < 1 := by
    have hsum := TauCeti.Probability.sum_hypergeometricWeight (N := n) (K := d) (n := χ)
      hdn.le (by dsimp [χ]; omega)
    have hto := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_sum (fun a _ ↦
        TauCeti.Probability.hypergeometricWeight_ne_top n d χ a (by dsimp [χ]; omega)),
      ENNReal.toReal_one] at hto
    have hpair : ({a₀, χ} : Finset ℕ) ⊆ Finset.range (χ + 1) := fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ha ⊢
      dsimp [χ, a₀] at *; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a ↦ (TauCeti.Probability.hypergeometricWeight n d χ a).toReal)
      hpair (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair (by dsimp [χ, a₀]; omega : a₀ ≠ χ), hto] at hle; linarith
  have hsum_eval : ∀ g : ℕ → ℝ, (∀ a ∈ Finset.range (χ + 1), a ≠ χ → g a = 0) →
      hypergeomTestMean g n d χ = p * g χ := by
    intro g hg0
    rw [hypergeomTestMean_eq_integral g χ hdn.le,
      TauCeti.Probability.integral_hypergeometricMeasure g hdn.le, Finset.sum_range_succ]
    have hz : ∑ a ∈ Finset.range χ,
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal • g a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hlt : a < χ := Finset.mem_range.mp ha
        simp [hg0 a (Finset.mem_range.mpr (by omega)) (by omega)]
    rw [hz, zero_add, smul_eq_mul]
  have hmean : hypergeomTestMean (thresholdTestFn l) n d χ = p := by
    simpa [thresholdTestFn_of_lt (by dsimp [χ]; omega : l < χ)] using
      hsum_eval (thresholdTestFn l) fun a ha hne ↦ by
        have haχ := Finset.mem_range.mp ha
        exact thresholdTestFn_of_le (by dsimp [χ] at haχ hne; omega)
  have hvar : hypergeomTestVar (thresholdTestFn l) n d χ = p * (1 - p) := by
    rw [hypergeomTestVar_eq_sum_sq_sub hdn.le (by dsimp [χ]; omega), hmean,
      ← hypergeomTestMean_def (fun a ↦ (thresholdTestFn l a) ^ 2)]
    have hsq := hsum_eval (fun a ↦ (thresholdTestFn l a) ^ 2) fun a ha hne ↦ by
      have haχ := Finset.mem_range.mp ha
      have : thresholdTestFn l a = 0 := thresholdTestFn_of_le (by dsimp [χ] at haχ hne; omega)
      simp [this]
    simp only [thresholdTestFn_of_lt (by dsimp [χ]; omega : l < χ), one_pow, mul_one] at hsq
    rw [hsq]; ring
  have hvar_pos : 0 < hypergeomTestVar (thresholdTestFn l) n d χ := by
    rw [hvar]; exact mul_pos hp_pos (sub_pos.mpr hp_lt1)
  have hle := concentrationParam_le_of_var_pos hd1 hdn (monotone_thresholdTestFn l)
    (thresholdTestFn_mem_Icc l) hf_lt
    (Finset.mem_Icc.mpr ⟨by dsimp [χ]; omega, by dsimp [χ]; omega⟩) hvar_pos
  rw [hmean, hvar, div_self (mul_pos hp_pos (sub_pos.mpr hp_lt1)).ne'] at hle; exact hle

/-- **Corollary `coro:special:cases`(b)**: exact parameters `H = h = 1`, finite sample-complexity
bounds, and sparse-regime `Θ(d log n)` scaling for threshold group testing. -/
theorem coro_threshold {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ {n d l : ℕ}, l < d → d < n →
      sensitivityParam (thresholdTestFn l) d = 1 ∧ concentrationParam (thresholdTestFn l) n d = 1 ∧
      (1 / Real.logb 2 (Real.exp 1)) * ((1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1) ≤
        (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (thresholdTestFn l) n d *
          ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
      (Nat.ceil (reqTests (thresholdTestFn l) n d ε (optDesignProb (thresholdTestFn l) d)) : ℝ) ≤
        376017 * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1) ∧
    ∀ (l : ℕ → ℕ), (∀ d, 1 ≤ d → l d < d) →
      ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * (d : ℝ) * Real.logb 2 n ≤
            (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (thresholdTestFn (l d)) n d *
              ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
          (Nat.ceil (reqTests (thresholdTestFn (l d)) n d ε
            (optDesignProb (thresholdTestFn (l d)) d)) : ℝ) ≤
            c₂ * (d : ℝ) * Real.logb 2 n := by
  refine ⟨fun {n d l} hld hdn ↦ ⟨sensitivityParam_thresholdTestFn hld,
    concentrationParam_thresholdTestFn hld hdn,
    unit_param_finite_bounds (by omega) hdn hε (monotone_thresholdTestFn l)
      (thresholdTestFn_mem_Icc l) (by simp [hld]) (sensitivityParam_thresholdTestFn hld)
      (concentrationParam_thresholdTestFn hld hdn)⟩, fun l hl ↦ ?_⟩
  obtain ⟨c₁, c₂, N₀, hc1, hc12, hsp⟩ := sparse_theta_of_param_bounds
    (F := fun d ↦ thresholdTestFn (l d)) (H_c := 1) (p := 0) hθ hε le_rfl
    (fun d _ ↦ monotone_thresholdTestFn (l d)) (fun d x _ ↦ thresholdTestFn_mem_Icc (l d) x)
    (fun d hd ↦ by simp [hl d hd])
    (fun d hd ↦ by rw [sensitivityParam_thresholdTestFn (hl d hd)]; simp)
    (fun n d hd1 hdn ↦ by rw [concentrationParam_thresholdTestFn (hl d hd1) hdn]; simp)
  exact ⟨c₁, c₂, N₀, hc1, hc12, fun n hn hd1 ↦ by simpa using hsp n hn hd1⟩

/-- Sharp sensitivity upper bound `H(linearTestFn d) ≤ 3 d` for `3 ≤ d`
(`coro:special:cases`(c)). -/
theorem sensitivityParam_linearTestFn_le {d : ℕ} (hd : 3 ≤ d) :
    sensitivityParam (linearTestFn d) d ≤ 3 * (d : ℝ) := by
  let L : ℕ := d / 3; let U : ℕ := (2 * d + 2) / 3
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hLU : L < U := by dsimp [L, U]; omega
  have hUd : U ≤ d := by dsimp [L, U]; omega
  have hUL_ge : (d : ℝ) / 3 ≤ (U : ℝ) - (L : ℝ) := by
    have h2 : ((d : ℕ) : ℝ) ≤ ((3 * U - 3 * L : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by dsimp [L, U]; omega)
    rw [Nat.cast_sub (by omega)] at h2; push_cast at h2; linarith
  have hL1_ge : (d : ℝ) / 3 ≤ (L : ℝ) + 1 := by
    have : (d : ℝ) ≤ 3 * ((L : ℝ) + 1) := by exact_mod_cast (by dsimp [L]; omega : d ≤ 3 * (L + 1))
    linarith
  have hdU1_ge : (d : ℝ) / 3 ≤ ((d - U : ℕ) : ℝ) + 1 := by
    have : (d : ℝ) ≤ 3 * (((d - U : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by dsimp [U]; omega : d ≤ 3 * ((d - U) + 1))
    linarith
  have hfL : linearTestFn d L = (L : ℝ) / (d : ℝ) := linearTestFn_of_le (by omega)
  have hfU : linearTestFn d U = (U : ℝ) / (d : ℝ) := linearTestFn_of_le hUd
  have hf_lt : linearTestFn d L < linearTestFn d U := by
    rw [hfL, hfU]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hLU) hd_pos
  have hβ_pos := intervalBeta_pos hLU hUd
  have hβ_sq : (d : ℝ) / 3 ≤ (intervalBeta d L U) ^ 2 := by
    rw [intervalBeta_def]
    by_cases h1 : (U : ℝ) - (L : ℝ) ≤
        min (Real.sqrt ((L : ℝ) + 1)) (Real.sqrt (((d - U : ℕ) : ℝ) + 1))
    · rw [min_eq_left h1]; have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; nlinarith
    · push Not at h1; rw [min_eq_right h1.le]
      by_cases h2 : Real.sqrt ((L : ℝ) + 1) ≤ Real.sqrt (((d - U : ℕ) : ℝ) + 1)
      · rw [min_eq_left h2, Real.sq_sqrt (by positivity)]; exact hL1_ge
      · push Not at h2; rw [min_eq_right h2.le, Real.sq_sqrt (by positivity)]; exact hdU1_ge
  have hmain := sensitivityParam_le_of_lt (f := linearTestFn d) (d := d) hLU hUd hf_lt
  have hUL_ne : (U : ℝ) - (L : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hLU)).ne'
  have hquot : 1 / intervalBeta d L U *
      (((U : ℝ) - (L : ℝ)) / (linearTestFn d U - linearTestFn d L)) =
      (d : ℝ) / intervalBeta d L U := by
    rw [hfU, hfL]; field_simp [hUL_ne, hd_pos.ne', hβ_pos.ne']
  rw [hquot] at hmain
  calc sensitivityParam (linearTestFn d) d
      ≤ ((d : ℝ) / intervalBeta d L U) ^ 2 := hmain
    _ = (d : ℝ) ^ 2 / (intervalBeta d L U) ^ 2 := div_pow _ _ _
    _ ≤ (d : ℝ) ^ 2 / ((d : ℝ) / 3) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hβ_sq
    _ = 3 * (d : ℝ) := by field_simp [hd_pos.ne']

/-- Uniform sensitivity upper bound `H(linearTestFn d) ≤ 4 d` for all `1 ≤ d`
(`coro:special:cases`(c)). -/
theorem sensitivityParam_linearTestFn_le_four {d : ℕ} (hd : 1 ≤ d) :
    sensitivityParam (linearTestFn d) d ≤ 4 * (d : ℝ) := by
  by_cases hd3 : 3 ≤ d
  · exact (sensitivityParam_linearTestFn_le hd3).trans
      (by linarith [show (0 : ℝ) ≤ d by positivity])
  · have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl
    · rw [sensitivityParam_one (f := linearTestFn 1) (by simp)]; norm_num [linearTestFn_of_le]
    · have h2 := sensitivityParam_le_of_lt (f := linearTestFn 2) (d := 2) (L := 0) (U := 2)
        (by norm_num) le_rfl (by simp)
      have hβ : intervalBeta 2 0 2 = 1 := by rw [intervalBeta_def]; simp
      rw [hβ] at h2; norm_num [linearTestFn_of_le] at h2 ⊢; linarith

/-- Exact concentration parameter `h(linearTestFn d) = d (n - 1) / (n - d)`
(`coro:special:cases`(c)). -/
theorem concentrationParam_linearTestFn_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    concentrationParam (linearTestFn d) n d = (d : ℝ) * ((n - 1 : ℕ) : ℝ) / ((n - d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean : ∀ χ : ℕ, χ ≤ n → hypergeomTestMean (linearTestFn d) n d χ = (χ : ℝ) / (n : ℝ) := by
    intro χ hχ; rw [hypergeomTestMean_def]
    have hcongr : ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * linearTestFn d a =
        (1 / (d : ℝ)) * ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (a : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [linearTestFn_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]; ring
    rw [hcongr, hypergeom_mean_id hdn.le hχ (by omega)]; field_simp [hd_pos.ne', hn_pos.ne']
  have hvar : ∀ χ : ℕ, χ ≤ n → hypergeomTestVar (linearTestFn d) n d χ =
      (χ : ℝ) * ((n - χ : ℕ) : ℝ) / (n : ℝ) ^ 2 *
        (((n - d : ℕ) : ℝ) / ((d : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    intro χ hχ; rw [hypergeomTestVar_def, hmean χ hχ]
    have hcongr : ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
          (linearTestFn d a - (χ : ℝ) / (n : ℝ)) ^ 2 =
        (1 / (d : ℝ) ^ 2) * ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
            ((a : ℝ) - (χ : ℝ) * (d : ℝ) / (n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [linearTestFn_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
      have : (a : ℝ) / (d : ℝ) - (χ : ℝ) / (n : ℝ) =
          ((a : ℝ) - (χ : ℝ) * (d : ℝ) / (n : ℝ)) / (d : ℝ) := by field_simp [hd_pos.ne']
      rw [this]; ring
    rw [hcongr, hypergeom_var_id hdn.le hχ (by omega)]
    field_simp [hd_pos.ne', hn_pos.ne', hn1_pos.ne']
  set χStar := optPoolSize (linearTestFn d) n d
  obtain ⟨hχ1, hχn1⟩ :=
    Finset.mem_Icc.mp (optPoolSize_mem_Icc (linearTestFn d) d (by omega : 1 < n))
  have hχn : χStar ≤ n := by omega
  have hχ_pos : (0 : ℝ) < χStar := Nat.cast_pos.mpr hχ1
  have hnχ_pos : (0 : ℝ) < ((n - χStar : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_sub : 1 - (χStar : ℝ) / (n : ℝ) = ((n - χStar : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hχn]; field_simp [hn_pos.ne']
  rw [concentrationParam_eq_optPoolSize, hmean χStar hχn, hvar χStar hχn, h1_sub]
  field_simp [hd_pos.ne', hn_pos.ne', hn1_pos.ne', hnd_pos.ne', hχ_pos.ne', hnχ_pos.ne']

/-- Lower bound `d ≤ h(linearTestFn d)` for `1 ≤ d < n` (`coro:special:cases`(c)). -/
theorem le_concentrationParam_linearTestFn {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (d : ℝ) ≤ concentrationParam (linearTestFn d) n d := by
  rw [concentrationParam_linearTestFn_eq hd1 hdn, mul_div_assoc]
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact le_mul_of_one_le_right (Nat.cast_nonneg d)
    ((one_le_div hnd_pos).mpr (Nat.cast_le.mpr (by omega)))

/-- **Corollary `coro:special:cases`(c)**: `H ≤ 4d` (`≤ 3d` for `d ≥ 3`), `h = d(n-1)/(n-d) ≥ d`,
finite sample-complexity bounds, and sparse-regime `Θ(d² log n)` scaling for linear group
testing. -/
theorem coro_linear {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ {n d : ℕ}, 1 ≤ d → d < n →
      sensitivityParam (linearTestFn d) d ≤ 4 * (d : ℝ) ∧
      (d : ℝ) ≤ concentrationParam (linearTestFn d) n d ∧
      (1 ≤ (1 - ε) * Real.logb 2 (n.choose d) →
        (1 / Real.logb 2 (Real.exp 1)) * (d : ℝ) *
            ((1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1) ≤
          (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (linearTestFn d) n d *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1)) ∧
      (Nat.ceil (reqTests (linearTestFn d) n d ε (optDesignProb (linearTestFn d) d)) : ℝ) ≤
        376017 * (4 * (d : ℝ) ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) + 1) ∧
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        c₁ * (d : ℝ) ^ 2 * Real.logb 2 n ≤
          (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (linearTestFn d) n d *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
        (Nat.ceil (reqTests (linearTestFn d) n d ε (optDesignProb (linearTestFn d) d)) : ℝ) ≤
          c₂ * (d : ℝ) ^ 2 * Real.logb 2 n := by
  refine ⟨fun {n d} hd1 hdn ↦ ?_, ?_⟩
  · refine ⟨sensitivityParam_linearTestFn_le_four hd1,
      le_concentrationParam_linearTestFn hd1 hdn, fun hpos ↦ ?_, ?_⟩
    · have hloge : 0 < 1 / Real.logb 2 (Real.exp 1) := by
        have : 0 < Real.logb 2 (Real.exp 1) := by
          simp only [Real.logb, Real.log_exp]
          exact div_pos zero_lt_one (Real.log_pos (by norm_num))
        positivity
      have hch := logb_choose_ge_mul_logb_div hd1 hdn.le
      have h1ε : 0 ≤ 1 - ε := (sub_pos.mpr hε.2).le
      have hconc := le_concentrationParam_linearTestFn hd1 hdn
      have hlog_ge : (1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1 ≤
          (1 - ε) * Real.logb 2 (n.choose d) - 1 := by nlinarith
      calc (1 / Real.logb 2 (Real.exp 1)) * (d : ℝ) *
              ((1 - ε) * (d : ℝ) * Real.logb 2 ((n : ℝ) / d) - 1)
            ≤ (1 / Real.logb 2 (Real.exp 1)) * (d : ℝ) *
                ((1 - ε) * Real.logb 2 (n.choose d) - 1) :=
              mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hloge.le (Nat.cast_nonneg d))
          _ ≤ (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (linearTestFn d) n d *
                ((1 - ε) * Real.logb 2 (n.choose d) - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconc hloge.le) (by linarith)
    · have h := (reqTests_ceil_le hd1 (by omega : 1 ≤ n) (monotone_linearTestFn hd1)
        (linearTestFn_mem_Icc hd1)
        (by rw [linearTestFn_of_le (Nat.zero_le d), linearTestFn_of_le le_rfl,
              Nat.cast_zero, zero_div]; positivity) hε).2
      have hH := sensitivityParam_linearTestFn_le_four hd1
      have hlog : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num) (by
        rw [le_div_iff₀ hε.1]; have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
        linarith [hε.2])
      have hmul : 376017 * sensitivityParam (linearTestFn d) d * (d : ℝ) ≤
          376017 * (4 * (d : ℝ) ^ 2) := by
        calc 376017 * sensitivityParam (linearTestFn d) d * (d : ℝ)
            ≤ 376017 * (4 * (d : ℝ)) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
                (Nat.cast_nonneg d)
          _ = 376017 * (4 * (d : ℝ) ^ 2) := by ring
      nlinarith
  · obtain ⟨c₁, c₂, N₀, hc1, hc12, hsp⟩ := sparse_theta_of_param_bounds (F := linearTestFn)
      (H_c := 4) (p := 1) hθ hε (by norm_num) (fun d hd ↦ monotone_linearTestFn hd)
      (fun d x hd ↦ linearTestFn_mem_Icc hd x)
      (fun d hd ↦ by
        rw [linearTestFn_of_le (Nat.zero_le d), linearTestFn_of_le le_rfl,
          Nat.cast_zero, zero_div]; positivity)
      (fun d hd ↦ by rw [pow_one]; exact sensitivityParam_linearTestFn_le_four hd)
      (fun n d hd1 hdn ↦ by rw [pow_one]; exact le_concentrationParam_linearTestFn hd1 hdn)
    exact ⟨c₁, c₂, N₀, hc1, hc12, fun n hn hd1 ↦ by simpa using hsp n hn hd1⟩

/-! ### Corollary `coro:noisy:function`: matching factor bounds and noisy sample complexity -/

/-- Exact two-sided bounds on the matching ratio `P_min(q*) / (μ(χ*)(1 - μ(χ*)))`
(`eq:factor:Pmin_mu:lb:up`, `coro:noisy:function`). -/
theorem matchingFactor_bounds {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (_hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_noisy : IsNoisyTestFn f d) :
    min (f 0) (1 - f d) / (f d * (1 - f 0)) ≤
        minTestSensitivity f d (optDesignProb f d) /
          (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d))) ∧
      minTestSensitivity f d (optDesignProb f d) /
        (hypergeomTestMean f n d (optPoolSize f n d) *
          (1 - hypergeomTestMean f n d (optPoolSize f n d))) ≤
        min (f d) (1 - f 0) / (f 0 * (1 - f d)) := by
  obtain ⟨hf0, hf0d, hfd1⟩ := hf_noisy
  have hq := optDesignProb_mem_Ioo f d
  have hpmin_lo := min_le_minTestSensitivity hd1 hf_mono hf0d hq
  have hpmin_hi := minTestSensitivity_le_min hd1 hf_mono hq
  have hχ_le : optPoolSize f n d ≤ n := by
    have := (Finset.mem_Icc.mp (optPoolSize_mem_Icc f d (by omega : 1 < n))).2; omega
  have hμ_lo := le_hypergeomTestMean (f := f) hdn.le hχ_le hf_mono
  have hμ_hi := hypergeomTestMean_le (f := f) hdn.le hχ_le hf_mono
  have hprod_lo : f 0 * (1 - f d) ≤ hypergeomTestMean f n d (optPoolSize f n d) *
      (1 - hypergeomTestMean f n d (optPoolSize f n d)) := by nlinarith
  have hprod_hi : hypergeomTestMean f n d (optPoolSize f n d) *
      (1 - hypergeomTestMean f n d (optPoolSize f n d)) ≤ f d * (1 - f 0) := by nlinarith
  have hprod_lo_pos : 0 < f 0 * (1 - f d) := mul_pos hf0 (sub_pos.mpr hfd1)
  have hprod_mid_pos : 0 < hypergeomTestMean f n d (optPoolSize f n d) *
      (1 - hypergeomTestMean f n d (optPoolSize f n d)) := lt_of_lt_of_le hprod_lo_pos hprod_lo
  have hmin_lo_nn : 0 ≤ min (f 0) (1 - f d) := le_min hf0.le (sub_pos.mpr hfd1).le
  refine ⟨?_, ?_⟩
  · calc min (f 0) (1 - f d) / (f d * (1 - f 0))
        ≤ min (f 0) (1 - f d) / (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d))) :=
          div_le_div_of_nonneg_left hmin_lo_nn hprod_mid_pos hprod_hi
      _ ≤ minTestSensitivity f d (optDesignProb f d) /
            (hypergeomTestMean f n d (optPoolSize f n d) *
              (1 - hypergeomTestMean f n d (optPoolSize f n d))) :=
          div_le_div_of_nonneg_right hpmin_lo hprod_mid_pos.le
  · calc minTestSensitivity f d (optDesignProb f d) /
          (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d)))
        ≤ min (f d) (1 - f 0) / (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d))) :=
          div_le_div_of_nonneg_right hpmin_hi hprod_mid_pos.le
      _ ≤ min (f d) (1 - f 0) / (f 0 * (1 - f d)) :=
          div_le_div_of_nonneg_left (hmin_lo_nn.trans (hpmin_lo.trans hpmin_hi))
            hprod_lo_pos hprod_lo

/-- Constant upper bound on `h(classicalNoisyTestFn a b)` for `0 < a < b < 1` and `4 d ≤ n`. -/
theorem concentrationParam_classicalNoisyTestFn_le {a b : ℝ} {n d : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hd1 : 1 ≤ d) (h4d : 4 * d ≤ n) :
    concentrationParam (classicalNoisyTestFn a b) n d ≤ 20 * (b * (1 - a)) / (b - a) ^ 2 := by
  have hf_mono := monotone_classicalNoisyTestFn hab.le
  have hf_mem := classicalNoisyTestFn_mem_Icc ha.le hab.le hb.le
  have hf_lt : classicalNoisyTestFn a b 0 < classicalNoisyTestFn a b d := by
    simp [classicalNoisyTestFn_of_ne_zero a b (by omega : d ≠ 0), hab]
  let χ : ℕ := n / (4 * d)
  have hχ1 : 1 ≤ χ := Nat.div_pos h4d (by omega)
  have hχ_le_nd : χ ≤ n - d := by
    have : χ ≤ n / 4 := Nat.div_le_div_left (by omega : 4 ≤ 4 * d) (by omega); omega
  have hχn : χ ≤ n := by omega
  set w0 := (TauCeti.Probability.hypergeometricWeight n d χ 0).toReal
  have hw0_prod : w0 = ∏ i ∈ Finset.range χ, (((n - d - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) :=
    hypergeometricWeight_zero_toReal (by omega) hχ_le_nd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hw0_ge : (1 / 2 : ℝ) ≤ w0 := by
    have hterm : ∏ _i ∈ Finset.range χ, (1 - 2 * (d : ℝ) / (n : ℝ)) ≤ w0 := by
      rw [hw0_prod]
      have hf0 : ∀ i ∈ Finset.range χ, (0 : ℝ) ≤ 1 - 2 * (d : ℝ) / (n : ℝ) := fun _ _ ↦ by
        have : 2 * (d : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 2 * d ≤ n))
        linarith
      refine Finset.prod_le_prod₀ hf0 fun i hi ↦ ?_
      have hiχ : i < χ := Finset.mem_range.mp hi
      have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      rw [← Nat.sub_add_eq, Nat.cast_sub (by omega : d + i ≤ n), Nat.cast_sub (by omega : i ≤ n),
        Nat.cast_add, le_div_iff₀ hni_pos]
      have hni_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (i : ℝ) := by
        have h2i : 2 * i ≤ n := by
          have h1 : i ≤ χ := le_of_lt hiχ
          have h2 : χ * (4 * d) ≤ n := Nat.div_mul_le_self n (4 * d)
          calc 2 * i ≤ 2 * χ := by omega
            _ ≤ 4 * (χ * d) := by nlinarith
            _ = χ * (4 * d) := by ring
            _ ≤ n := h2
        have : ((2 * i : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2i; push_cast at this; linarith
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
      have h1 : 1 - 2 * (d : ℝ) / (n : ℝ) ≤ 1 - (d : ℝ) / ((n : ℝ) - (i : ℝ)) := by
        have : (d : ℝ) / ((n : ℝ) - (i : ℝ)) ≤ 2 * (d : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hni_pos hn_pos]; nlinarith
        linarith
      calc (1 - 2 * (d : ℝ) / (n : ℝ)) * ((n : ℝ) - (i : ℝ))
          ≤ (1 - (d : ℝ) / ((n : ℝ) - (i : ℝ))) * ((n : ℝ) - (i : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hni_pos.le
        _ = (n : ℝ) - ((d : ℝ) + (i : ℝ)) := by field_simp [hni_pos.ne']; ring
    rw [Finset.prod_const, Finset.card_range] at hterm
    have hbase : -2 ≤ -(2 * (d : ℝ) / (n : ℝ)) := by
      have : 2 * (d : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 2 * d ≤ n))
      linarith
    have hχd : (χ : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      have hmul : (χ : ℝ) * (4 * (d : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (4 * d)
      rw [← mul_div_assoc, div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hpow1 := one_add_mul_le_pow hbase χ
    rw [show 1 + -(2 * (d : ℝ) / (n : ℝ)) = 1 - 2 * (d : ℝ) / (n : ℝ) by ring] at hpow1; nlinarith
  have hw0_le : w0 ≤ 9 / 10 := by
    have hterm : w0 ≤ ∏ _i ∈ Finset.range χ, (1 - (d : ℝ) / (n : ℝ)) := by
      rw [hw0_prod]
      refine Finset.prod_le_prod₀
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun i hi ↦ ?_
      have hiχ : i < χ := Finset.mem_range.mp hi
      have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      rw [← Nat.sub_add_eq, Nat.cast_sub (by omega : d + i ≤ n), Nat.cast_sub (by omega : i ≤ n),
        Nat.cast_add, div_le_iff₀ hni_pos]
      have h1 : 1 - (d : ℝ) / ((n : ℝ) - (i : ℝ)) ≤ 1 - (d : ℝ) / (n : ℝ) := by
        have : (d : ℝ) / (n : ℝ) ≤ (d : ℝ) / ((n : ℝ) - (i : ℝ)) :=
          div_le_div_of_nonneg_left hd_pos.le hni_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])
        linarith
      calc (n : ℝ) - ((d : ℝ) + (i : ℝ))
          = (1 - (d : ℝ) / ((n : ℝ) - (i : ℝ))) * ((n : ℝ) - (i : ℝ)) := by
            field_simp [hni_pos.ne']; ring
        _ ≤ (1 - (d : ℝ) / (n : ℝ)) * ((n : ℝ) - (i : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hni_pos.le
    rw [Finset.prod_const, Finset.card_range] at hterm
    have hdn_le1 : (d : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : d ≤ n))
    have hexp1 : 1 - (d : ℝ) / (n : ℝ) ≤ Real.exp (-(d : ℝ) / (n : ℝ)) := by
      have := Real.add_one_le_exp (-(d : ℝ) / (n : ℝ))
      linarith [show 1 - (d : ℝ) / (n : ℝ) = -(d : ℝ) / (n : ℝ) + 1 by ring]
    have hpow : (1 - (d : ℝ) / (n : ℝ)) ^ χ ≤ Real.exp (-(χ : ℝ) * ((d : ℝ) / (n : ℝ))) := by
      calc (1 - (d : ℝ) / (n : ℝ)) ^ χ ≤ (Real.exp (-(d : ℝ) / (n : ℝ))) ^ χ :=
            pow_le_pow_left₀ (sub_nonneg.mpr hdn_le1) hexp1 χ
        _ = Real.exp (-(χ : ℝ) * ((d : ℝ) / (n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_bound : Real.exp (-(χ : ℝ) * ((d : ℝ) / (n : ℝ))) ≤ Real.exp (-1 / 8) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : (n : ℝ) ≤ 8 * (d : ℝ) * (χ : ℝ) := by
        have : n < (χ + 1) * (4 * d) := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
        have h1 : (1 : ℝ) ≤ (χ : ℝ) := Nat.one_le_cast.mpr hχ1
        have hcast : (n : ℝ) < ((χ : ℝ) + 1) * (4 * (d : ℝ)) := by exact_mod_cast this
        nlinarith
      rw [neg_mul, neg_div, neg_le_neg_iff, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    have hexp18 : Real.exp (-1 / 8) ≤ 9 / 10 := by
      have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg, ← one_div]
      calc 1 / Real.exp (1 / 8) ≤ 1 / (9 / 8) := one_div_le_one_div_of_le (by norm_num) h1
        _ ≤ 9 / 10 := by norm_num
    linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n d χ) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure (by omega) hχn
  have hint_ind : ∫ k, (if k = 0 then (1 : ℝ) else 0)
      ∂(TauCeti.Probability.hypergeometricMeasure n d χ) = w0 := by
    rw [TauCeti.Probability.integral_hypergeometricMeasure _ (by omega), Finset.sum_range_succ']
    have hz : ∑ k ∈ Finset.range χ,
        (TauCeti.Probability.hypergeometricWeight n d χ (k + 1)).toReal •
          (if k + 1 = 0 then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hz]; simp [w0]
  have hmean : hypergeomTestMean (classicalNoisyTestFn a b) n d χ = b - (b - a) * w0 := by
    rw [hypergeomTestMean_eq_integral _ χ (by omega)]
    have hfun : classicalNoisyTestFn a b =
        fun k : ℕ ↦ b - (b - a) * (if k = 0 then (1 : ℝ) else 0) := by ext k; cases k <;> simp
    rw [hfun, integral_sub (integrable_const b)
        ((TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hint_ind]
  have hvar : hypergeomTestVar (classicalNoisyTestFn a b) n d χ =
      (b - a) ^ 2 * (w0 * (1 - w0)) := by
    rw [hypergeomTestVar_eq_sum_sq_sub (by omega) hχn, hmean,
      ← hypergeomTestMean_def (fun k ↦ (classicalNoisyTestFn a b k) ^ 2),
      hypergeomTestMean_eq_integral _ χ (by omega)]
    have hfun2 : (fun k : ℕ ↦ (classicalNoisyTestFn a b k) ^ 2) =
        fun k : ℕ ↦ b ^ 2 - (b ^ 2 - a ^ 2) * (if k = 0 then (1 : ℝ) else 0) := by
      ext k; cases k <;> simp
    rw [hfun2, integral_sub (integrable_const (b ^ 2))
        ((TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hint_ind]; ring
  have hw01 : 0 < 1 - w0 := by linarith
  have hvar_pos : 0 < hypergeomTestVar (classicalNoisyTestFn a b) n d χ := by rw [hvar]; positivity
  have hconc := concentrationParam_le_of_var_pos hd1 (by omega) hf_mono hf_mem hf_lt
    (Finset.mem_Icc.mpr ⟨hχ1, by omega⟩) hvar_pos
  have hnum_le : hypergeomTestMean (classicalNoisyTestFn a b) n d χ *
      (1 - hypergeomTestMean (classicalNoisyTestFn a b) n d χ) ≤ b * (1 - a) := by
    have h1 := le_hypergeomTestMean (n := n) (d := d) (χ := χ) (by omega) hχn hf_mono
    have h2 := hypergeomTestMean_le (n := n) (d := d) (χ := χ) (by omega) hχn hf_mono
    simp only [classicalNoisyTestFn_zero,
      classicalNoisyTestFn_of_ne_zero a b (by omega : d ≠ 0)] at h1 h2; nlinarith
  have hden_pos : 0 < (1 / 20 : ℝ) * (b - a) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hba_pos)
  have hden_ge : (1 / 20 : ℝ) * (b - a) ^ 2 ≤
      hypergeomTestVar (classicalNoisyTestFn a b) n d χ := by
    rw [hvar]; have : (1 / 20 : ℝ) ≤ w0 * (1 - w0) := by nlinarith
    nlinarith [sq_pos_of_pos hba_pos]
  have hb0 : 0 < b := by linarith
  have h1a : 0 < 1 - a := by linarith
  calc concentrationParam (classicalNoisyTestFn a b) n d
      ≤ hypergeomTestMean (classicalNoisyTestFn a b) n d χ *
          (1 - hypergeomTestMean (classicalNoisyTestFn a b) n d χ) /
          hypergeomTestVar (classicalNoisyTestFn a b) n d χ := hconc
    _ ≤ (b * (1 - a)) / ((1 / 20 : ℝ) * (b - a) ^ 2) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = 20 * (b * (1 - a)) / (b - a) ^ 2 := by field_simp [hba_pos.ne']

/-- Sparse-regime `Θ(d log n)` sample complexity for noisy group testing
(`coro:noisy:function`). -/
theorem coro_noisy_sampleComplexity {a b θ ε : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        c₁ * (d : ℝ) * Real.logb 2 n ≤
          (1 / Real.logb 2 (Real.exp 1)) *
            concentrationParam (classicalNoisyTestFn a b) n d *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1) ∧
        (Nat.ceil (reqTests (classicalNoisyTestFn a b) n d ε
          (optDesignProb (classicalNoisyTestFn a b) d)) : ℝ) ≤
          c₂ * (d : ℝ) * Real.logb 2 n := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hinv_ge1 : 1 ≤ 1 / (b - a) ^ 2 := (one_le_div (sq_pos_of_pos hba)).mpr (by nlinarith)
  have hf_lt : ∀ d : ℕ, 1 ≤ d → classicalNoisyTestFn a b 0 < classicalNoisyTestFn a b d :=
    fun d hd ↦ by simp [classicalNoisyTestFn_of_ne_zero a b (by omega : d ≠ 0), hab]
  have hH_ub : ∀ d : ℕ, 1 ≤ d →
      sensitivityParam (classicalNoisyTestFn a b) d ≤ 1 / (b - a) ^ 2 := by
    intro d hd
    have h0 := sensitivityParam_le_of_lt (f := classicalNoisyTestFn a b) (d := d)
      (L := 0) (U := 1) zero_lt_one hd (by simp [hab])
    have hβ : intervalBeta d 0 1 = 1 := by simp [intervalBeta_def]
    rw [hβ] at h0; simpa [one_div, inv_pow] using h0
  obtain ⟨c₁, c₂, N₀, hc1, hc12, hsp⟩ := sparse_theta_of_param_bounds
    (F := fun _ ↦ classicalNoisyTestFn a b) (H_c := 1 / (b - a) ^ 2) (p := 0) hθ hε hinv_ge1
    (fun _ _ ↦ monotone_classicalNoisyTestFn hab.le)
    (fun _ x _ ↦ classicalNoisyTestFn_mem_Icc ha.le hab.le hb.le x) hf_lt
    (fun d hd ↦ by rw [pow_zero, mul_one]; exact hH_ub d hd)
    (fun n d hd1 hdn ↦ by
      rw [pow_zero]
      exact one_le_concentrationParam hd1 hdn (monotone_classicalNoisyTestFn hab.le)
        (classicalNoisyTestFn_mem_Icc ha.le hab.le hb.le) (hf_lt d hd1))
  exact ⟨c₁, c₂, N₀, hc1, hc12, fun n hn hd1 ↦ by simpa using hsp n hn hd1⟩

/-- **Corollary `coro:noisy:function` (`main_results.tex:207-210`, `proof_coros.tex:144-163`)**:
In the sparse regime `d = ⌊n^θ⌋` (`θ ∈ [0, 1)`), for any uniformly noisy monotone measurement
family `F : ℕ → ℕ → ℝ` (satisfying `0 < a ≤ F d 0 < F d d ≤ b < 1` for constants `a, b`
independent of `d`, i.e., `f(0), 1 - f(d) ∈ Θ(1)`), the achievability upper bound `⌈Γ(q*)⌉` and the
converse lower bound `T_conv` match up to a constant multiplicative factor. -/
theorem coro_noisy_function {F : ℕ → ℕ → ℝ} {a b θ ε : ℝ} (ha : 0 < a) (hb : b < 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hF_mono : ∀ d, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1)
    (hF_lo : ∀ d, 1 ≤ d → a ≤ F d 0) (hF_lt : ∀ d, 1 ≤ d → F d 0 < F d d)
    (hF_hi : ∀ d, 1 ≤ d → F d d ≤ b) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        let T_conv := (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d *
          ((1 - ε) * Real.logb 2 (n.choose d) - 1)
        0 < T_conv ∧
        (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤ C * T_conv := by
  obtain ⟨C, _, N₀, hC, _, hmatch⟩ := thm_match_sparse hθ hε hF_mono hF_mem hF_lt
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have hK_pos : 0 < 1 / (a * (1 - b)) := by positivity
  refine ⟨C * (1 / (a * (1 - b))), max N₀ 2, mul_pos hC hK_pos, fun n hn ↦ ?_⟩
  intro d hd1 T_conv
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hdn : d < n := Nat.cast_lt.mp
    ((Nat.floor_le (Real.rpow_nonneg hn_pos.le θ)).trans_lt
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hθ.2))
  obtain ⟨hTpos, hratio, _⟩ := hmatch n (le_trans (le_max_left _ _) hn) hd1
  have hnoisy : IsNoisyTestFn (F d) d :=
    ⟨lt_of_lt_of_le ha (hF_lo d hd1), hF_lt d hd1, lt_of_le_of_lt (hF_hi d hd1) hb⟩
  have hfac := (matchingFactor_bounds hd1 hdn (hF_mono d hd1) (hF_mem d · hd1) hnoisy).2
  have hnum_le : min (F d d) (1 - F d 0) ≤ 1 :=
    (min_le_left _ _).trans (hF_mem d d hd1).2
  have hden_ge : a * (1 - b) ≤ F d 0 * (1 - F d d) :=
    mul_le_mul (hF_lo d hd1) (sub_le_sub_left (hF_hi d hd1) 1) h1b.le
      (le_trans ha.le (hF_lo d hd1))
  have hfac_le : minTestSensitivity (F d) d (optDesignProb (F d) d) /
      (hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
        (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d))) ≤ 1 / (a * (1 - b)) :=
    hfac.trans (div_le_div₀ zero_le_one hnum_le (mul_pos ha h1b) hden_ge)
  refine ⟨hTpos, hratio.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le hC.le) hTpos.le

end Papers.arxiv_2102_10256
