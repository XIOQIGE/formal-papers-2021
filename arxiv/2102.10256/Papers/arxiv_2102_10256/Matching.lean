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
public import Papers.arxiv_2102_10256.TestComplexity
public import Papers.arxiv_2102_10256.Converse

import TauCeti.Probability.Distributions.Hypergeometric.Moments

/-!
# Generalized Group Testing: Upper/Lower Matching Gap

Formalizes the hypergeometric first and second moment identities (`eq:mean:var:formulae`), the
discrete-derivative lower bound (`lem:match`), the interval-amortization bound (`prop:match`), and
the upper-to-lower sample-complexity ratio and `O(d^{1+o(1)})` matching bounds (`thm:match`).

## Main declarations

- **Hypergeometric moments**: `hypergeom_mean_id`, `hypergeom_var_id`.
- **Matching-gap analysis (`lem:match`, `prop:match`, `thm:match`)**: `matchPivot`,
  `matchGamma`, `exists_match_point`, `exists_match_interval`, `sensitivityParam_le_div_var`,
  `one_le_reqTests`, `minTestSensitivity_mul_sensitivityParam_div_concentrationParam_le`,
  `thm_match_ratio`, `thm_match_sparse`, `thm_match_sparse_rpow`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{eq:mean:var:formulae}` (`lem_match.tex:21-27`): `hypergeom_mean_id`, `hypergeom_var_id`.
- `\label{eq:def:vartheta}`,
  `\label{eq:mt:sttmt}` (`match.tex:19-38`, `lem_match.tex:1-175`): `matchPivot`, `matchGamma`,
  `exists_match_point`.
- `\label{prop:match}`, `\label{eq:math:key-equation}` (`match.tex:45-132`):
  `exists_match_interval`, `sensitivityParam_le_div_var`.
- `\label{thm:match}` (`main_results.tex:202-204`, `match.tex:146-159`): `thm_match_ratio`,
  `thm_match_sparse`, `thm_match_sparse_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal

/-! ### Exact hypergeometric mean and variance identities (`eq:mean:var:formulae`) -/

/-- Exact first moment `∑ a, H(n, d, χ)(a) * a = χ * d / n` of hypergeometric sampling. -/
theorem hypergeom_mean_id {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) (_hn : 1 ≤ n) :
    ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (a : ℝ) =
      (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
  have h1 := hypergeomTestMean_eq_integral (fun a : ℕ ↦ (a : ℝ)) χ hd
  rw [hypergeomTestMean_def] at h1; rw [h1]
  have hdesc : (fun a : ℕ ↦ (a : ℝ)) = fun a : ℕ ↦ (a.descFactorial 1 : ℝ) := by ext a; simp
  rw [hdesc, TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hd hχ 1]; simp

/-- Exact variance `∑ a, H(n, d, χ)(a) * (a - χ d / n)² = (χ d / n)((n - d)/n)((n - χ)/(n - 1))`
of hypergeometric sampling. -/
theorem hypergeom_var_id {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) (hn : 2 ≤ n) :
    ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
          ((a : ℝ) - (χ : ℝ) * (d : ℝ) / (n : ℝ)) ^ 2 =
      (χ : ℝ) * (d : ℝ) / (n : ℝ) * (((n - d : ℕ) : ℝ) / (n : ℝ)) *
        (((n - χ : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hm_eq : hypergeomTestMean (fun a : ℕ ↦ (a : ℝ)) n d χ = (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
    rw [hypergeomTestMean_def]; exact hypergeom_mean_id hd hχ (by omega)
  have hvar_eq := hypergeomTestVar_eq_sum_sq_sub (f := fun a : ℕ ↦ (a : ℝ)) hd hχ
  have _ := hypergeomTestVar_eq_variance (fun a : ℕ ↦ (a : ℝ)) χ hd
  rw [hypergeomTestVar_def, hm_eq] at hvar_eq; rw [hvar_eq]
  have hsq_int : ∑ a ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (a : ℝ) ^ 2 =
      (χ : ℝ) * ((χ : ℝ) - 1) * ((d : ℝ) * ((d : ℝ) - 1)) /
        ((n : ℝ) * ((n : ℝ) - 1)) + (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
    have h2 := hypergeomTestMean_eq_integral (fun a : ℕ ↦ (a : ℝ) ^ 2) χ hd
    rw [hypergeomTestMean_def] at h2; rw [h2]
    have hpoly : (fun a : ℕ ↦ (a : ℝ) ^ 2) =
        fun a : ℕ ↦ (a.descFactorial 2 : ℝ) + (a.descFactorial 1 : ℝ) := by
      ext a; cases a with | zero => simp | succ k => simp [Nat.descFactorial_succ]; ring
    rw [hpoly, integral_add (TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ)
        (TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ),
      TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hd hχ 2,
      TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hd hχ 1]
    have hdesc2 : ∀ m : ℕ, (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      intro m; cases m with | zero => simp | succ k => simp [Nat.descFactorial_succ]; ring
    rw [hdesc2 χ, hdesc2 d, hdesc2 n, Nat.descFactorial_one, Nat.descFactorial_one,
      Nat.descFactorial_one]
  rw [hsq_int, Nat.cast_sub hd, Nat.cast_sub hχ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [hn0, hn1]; ring

/-! ### Discrete-derivative lower bound (`lem:match`) and interval bound (`prop:match`) -/

/-- Nearest integer pivot `θ` to `ϑ = χ* d / n` (`eq:match:def:eta`): `⌊ϑ⌋` if `ϑ - ⌊ϑ⌋ < 1 / 2`,
and `⌈ϑ⌉` otherwise. -/
def matchPivot (ϑ : ℝ) : ℕ :=
  if ϑ - (Nat.floor ϑ : ℝ) < 1 / 2 then Nat.floor ϑ else Nat.ceil ϑ

private lemma matchPivot_def (ϑ : ℝ) :
    matchPivot ϑ = if ϑ - (Nat.floor ϑ : ℝ) < 1 / 2 then Nat.floor ϑ else Nat.ceil ϑ := rfl

private lemma matchPivot_properties {d : ℕ} {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑd : ϑ < (d : ℝ)) :
    matchPivot ϑ ≤ d ∧ |(matchPivot ϑ : ℝ) - ϑ| ≤ 1 / 2 ∧
      (matchPivot ϑ : ℝ) ≤ ϑ + 1 ∧ ϑ ≤ (matchPivot ϑ : ℝ) + 1 := by
  have hfl_le : (Nat.floor ϑ : ℝ) ≤ ϑ := Nat.floor_le hϑ0.le
  have hlt_fl : ϑ < (Nat.floor ϑ : ℝ) + 1 := Nat.lt_floor_add_one ϑ
  have hfl_lt_d : Nat.floor ϑ < d := (Nat.floor_lt hϑ0.le).mpr hϑd
  rw [matchPivot_def]; split_ifs with hhalf
  · refine ⟨hfl_lt_d.le, ?_, by linarith, by linarith⟩
    rw [abs_le]; constructor <;> linarith
  · push Not at hhalf
    have hceil_eq : Nat.ceil ϑ = Nat.floor ϑ + 1 := by
      have hge1 : (Nat.floor ϑ : ℝ) + 1 / 2 ≤ ϑ := by linarith
      have hgt : (Nat.floor ϑ : ℝ) < ϑ := by linarith
      refine le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) ?_
      have hne : Nat.floor ϑ < Nat.ceil ϑ := Nat.lt_ceil.mpr hgt
      omega
    rw [hceil_eq]; push_cast
    refine ⟨by omega, ?_, by linarith, by linarith⟩
    rw [abs_le]; constructor <;> linarith

/-- Amortization weight `γ(i)` in Lemma `lem:match` (`match.tex:37`). -/
def matchGamma (d i : ℕ) (ϑ : ℝ) : ℝ :=
  min |(i : ℝ) - ϑ|
    (min (Real.sqrt ((i : ℝ) + 1))
      (min (Real.sqrt (((d - i : ℕ) : ℝ) + 1))
        (min (Real.sqrt (ϑ + 1)) (Real.sqrt ((d : ℝ) - ϑ + 1)))))

private lemma matchGamma_def (d i : ℕ) (ϑ : ℝ) :
    matchGamma d i ϑ = min |(i : ℝ) - ϑ|
      (min (Real.sqrt ((i : ℝ) + 1))
        (min (Real.sqrt (((d - i : ℕ) : ℝ) + 1))
          (min (Real.sqrt (ϑ + 1)) (Real.sqrt ((d : ℝ) - ϑ + 1))))) := rfl

private lemma matchGamma_pos {d i : ℕ} {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑd : ϑ < (d : ℝ))
    (hne : (i : ℝ) ≠ ϑ) : 0 < matchGamma d i ϑ := by
  rw [matchGamma_def]
  exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne))
    (lt_min (Real.sqrt_pos.mpr (by positivity))
      (lt_min (Real.sqrt_pos.mpr (by positivity))
        (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by linarith)))))

private lemma sq_div_matchGamma_sq_le_small {d i : ℕ} {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑd : ϑ < (d : ℝ))
    (h_edge : ϑ < 1 ∨ (d : ℝ) - 1 < ϑ) :
    ((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2 ≤
      1 + ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) := by
  by_cases hiϑ : (i : ℝ) = ϑ
  · simp [hiϑ]
  have hγ_pos := matchGamma_pos hϑ0 hϑd hiϑ
  have hd1 : 1 ≤ d := Nat.cast_pos.mp (hϑ0.trans hϑd)
  have h1d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hm_pos : 0 < min ϑ ((d : ℝ) - ϑ) := lt_min hϑ0 (sub_pos.mpr hϑd)
  have hm_lt1 : min ϑ ((d : ℝ) - ϑ) < 1 := by
    rcases h_edge with h1 | h2
    · exact (min_le_left _ _).trans_lt h1
    · exact (min_le_right _ _).trans_lt (by linarith)
  have hγ_sq_ge : min (((i : ℝ) - ϑ) ^ 2) (min ϑ ((d : ℝ) - ϑ)) ≤ (matchGamma d i ϑ) ^ 2 := by
    rw [matchGamma_def]
    have hi1 : 1 ≤ Real.sqrt ((i : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hdi1 : 1 ≤ Real.sqrt (((d - i : ℕ) : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (d - i)]
    have hm_le_γ : min |(i : ℝ) - ϑ| (Real.sqrt (min ϑ ((d : ℝ) - ϑ))) ≤
        min |(i : ℝ) - ϑ|
          (min (Real.sqrt ((i : ℝ) + 1))
            (min (Real.sqrt (((d - i : ℕ) : ℝ) + 1))
              (min (Real.sqrt (ϑ + 1)) (Real.sqrt ((d : ℝ) - ϑ + 1))))) := by
      refine min_le_min le_rfl (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
      · exact (Real.sqrt_le_sqrt hm_lt1.le).trans (by rw [Real.sqrt_one]; exact hi1)
      · exact (Real.sqrt_le_sqrt hm_lt1.le).trans (by rw [Real.sqrt_one]; exact hdi1)
      · exact Real.sqrt_le_sqrt ((min_le_left _ _).trans (by linarith))
      · exact Real.sqrt_le_sqrt ((min_le_right _ _).trans (by linarith))
    have hsq := pow_le_pow_left₀ (le_min (abs_nonneg _) (Real.sqrt_nonneg _)) hm_le_γ 2
    by_cases hcase : |(i : ℝ) - ϑ| ≤ Real.sqrt (min ϑ ((d : ℝ) - ϑ))
    · rw [min_eq_left hcase, sq_abs] at hsq
      exact (min_le_left _ _).trans hsq
    · push Not at hcase
      rw [min_eq_right hcase.le, Real.sq_sqrt hm_pos.le] at hsq
      exact (min_le_right _ _).trans hsq
  have hmin_pos : 0 < min (((i : ℝ) - ϑ) ^ 2) (min ϑ ((d : ℝ) - ϑ)) :=
    lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr hiϑ)) hm_pos
  have h1 : ((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2 ≤
      ((i : ℝ) - ϑ) ^ 2 / min (((i : ℝ) - ϑ) ^ 2) (min ϑ ((d : ℝ) - ϑ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos hγ_sq_ge
  have h2 : ((i : ℝ) - ϑ) ^ 2 / min (((i : ℝ) - ϑ) ^ 2) (min ϑ ((d : ℝ) - ϑ)) ≤
      1 + ((i : ℝ) - ϑ) ^ 2 / min ϑ ((d : ℝ) - ϑ) := by
    by_cases hle : ((i : ℝ) - ϑ) ^ 2 ≤ min ϑ ((d : ℝ) - ϑ)
    · rw [min_eq_left hle, div_self (sq_pos_of_ne_zero (sub_ne_zero.mpr hiϑ)).ne']
      linarith [div_nonneg (sq_nonneg ((i : ℝ) - ϑ)) hm_pos.le]
    · push Not at hle; rw [min_eq_right hle.le]; linarith
  have h3 : ((i : ℝ) - ϑ) ^ 2 / min ϑ ((d : ℝ) - ϑ) ≤
      ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) := by
    have hprod_pos : 0 < ϑ * ((d : ℝ) - ϑ) := mul_pos hϑ0 (sub_pos.mpr hϑd)
    rw [div_le_div_iff₀ hm_pos hprod_pos]
    have hmax_le : max ϑ ((d : ℝ) - ϑ) ≤ (d : ℝ) := max_le (by linarith) (by linarith)
    have hmm : min ϑ ((d : ℝ) - ϑ) * max ϑ ((d : ℝ) - ϑ) = ϑ * ((d : ℝ) - ϑ) :=
      min_mul_max ϑ ((d : ℝ) - ϑ)
    calc ((i : ℝ) - ϑ) ^ 2 * (ϑ * ((d : ℝ) - ϑ))
        = ((i : ℝ) - ϑ) ^ 2 * (min ϑ ((d : ℝ) - ϑ) * max ϑ ((d : ℝ) - ϑ)) := by rw [hmm]
      _ = ((i : ℝ) - ϑ) ^ 2 * max ϑ ((d : ℝ) - ϑ) * min ϑ ((d : ℝ) - ϑ) := by ring
      _ ≤ ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) * min ϑ ((d : ℝ) - ϑ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (sq_nonneg _)) hm_pos.le
  linarith

private lemma sq_div_matchGamma_sq_le_interior {d i : ℕ} {ϑ : ℝ} (hi : i ≤ d) (hϑ1 : 1 ≤ ϑ)
    (hϑd1 : ϑ ≤ (d : ℝ) - 1) :
    ((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2 ≤
      1 + ((i : ℝ) - ϑ) ^ 2 * ((d : ℝ) + 1) / (((i : ℝ) + 1) * (((d - i : ℕ) : ℝ) + 1)) +
        ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) := by
  by_cases hiϑ : (i : ℝ) = ϑ
  · simp [hiϑ]
  have hϑ0 : 0 < ϑ := by linarith
  have hϑd : ϑ < (d : ℝ) := by linarith
  have hγ_pos := matchGamma_pos hϑ0 hϑd hiϑ
  set A := ((i : ℝ) - ϑ) ^ 2
  set B := ((i : ℝ) + 1) * (((d - i : ℕ) : ℝ) + 1)
  set C := ϑ * ((d : ℝ) - ϑ)
  have hA_pos : 0 < A := sq_pos_of_ne_zero (sub_ne_zero.mpr hiϑ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hC_pos : 0 < C := mul_pos hϑ0 (sub_pos.mpr hϑd)
  have hB_le : min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) ≤ (i : ℝ) + 1 := min_le_left _ _
  have hB_le' : min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) ≤ ((d - i : ℕ) : ℝ) + 1 :=
    min_le_right _ _
  have hB_pos_m : 0 < min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) :=
    lt_min (by positivity) (by positivity)
  have hC_pos_m : 0 < min ϑ ((d : ℝ) - ϑ) := lt_min hϑ0 (sub_pos.mpr hϑd)
  have hγ_sq_ge :
      min A (min (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)) (min ϑ ((d : ℝ) - ϑ))) ≤
        (matchGamma d i ϑ) ^ 2 := by
    rw [matchGamma_def]
    have hsqrt_le :
        min |(i : ℝ) - ϑ|
          (min (Real.sqrt (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)))
            (Real.sqrt (min ϑ ((d : ℝ) - ϑ)))) ≤
          min |(i : ℝ) - ϑ|
            (min (Real.sqrt ((i : ℝ) + 1))
              (min (Real.sqrt (((d - i : ℕ) : ℝ) + 1))
                (min (Real.sqrt (ϑ + 1)) (Real.sqrt ((d : ℝ) - ϑ + 1))))) := by
      refine min_le_min le_rfl (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
      · exact (min_le_left _ _).trans (Real.sqrt_le_sqrt hB_le)
      · exact (min_le_left _ _).trans (Real.sqrt_le_sqrt hB_le')
      · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt ((min_le_left _ _).trans (by linarith)))
      · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt ((min_le_right _ _).trans (by linarith)))
    have hsq := pow_le_pow_left₀ (le_min (abs_nonneg _)
      (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hsqrt_le 2
    by_cases h1 : |(i : ℝ) - ϑ| ≤
        min (Real.sqrt (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)))
          (Real.sqrt (min ϑ ((d : ℝ) - ϑ)))
    · rw [min_eq_left h1, sq_abs] at hsq; exact (min_le_left _ _).trans hsq
    · push Not at h1; rw [min_eq_right h1.le] at hsq
      by_cases h2 : Real.sqrt (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)) ≤
          Real.sqrt (min ϑ ((d : ℝ) - ϑ))
      · rw [min_eq_left h2, Real.sq_sqrt hB_pos_m.le] at hsq
        exact (min_le_right _ _).trans ((min_le_left _ _).trans hsq)
      · push Not at h2; rw [min_eq_right h2.le, Real.sq_sqrt hC_pos_m.le] at hsq
        exact (min_le_right _ _).trans ((min_le_right _ _).trans hsq)
  have h1 : A / (matchGamma d i ϑ) ^ 2 ≤
      A / min A (min (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)) (min ϑ ((d : ℝ) - ϑ))) :=
    div_le_div_of_nonneg_left hA_pos.le (lt_min hA_pos (lt_min hB_pos_m hC_pos_m)) hγ_sq_ge
  have h2 : A / min A (min (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)) (min ϑ ((d : ℝ) - ϑ))) ≤
      1 + A / min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) + A / min ϑ ((d : ℝ) - ϑ) := by
    by_cases hA : A ≤ min (min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1)) (min ϑ ((d : ℝ) - ϑ))
    · rw [min_eq_left hA, div_self hA_pos.ne']
      linarith [div_nonneg hA_pos.le hB_pos_m.le, div_nonneg hA_pos.le hC_pos_m.le]
    · push Not at hA; rw [min_eq_right hA.le]
      by_cases hBC : min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) ≤ min ϑ ((d : ℝ) - ϑ)
      · rw [min_eq_left hBC]; linarith [div_nonneg hA_pos.le hC_pos_m.le]
      · push Not at hBC; rw [min_eq_right hBC.le]; linarith [div_nonneg hA_pos.le hB_pos_m.le]
  have h3 : A / min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) ≤ A * ((d : ℝ) + 1) / B := by
    rw [div_le_div_iff₀ hB_pos_m hB_pos]
    have hmax : max ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) ≤ (d : ℝ) + 1 :=
      max_le (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
        (by exact_mod_cast (by omega : (d - i) + 1 ≤ d + 1))
    have hmm : min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) *
        max ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) = B := min_mul_max _ _
    calc A * B
        = A * max ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) *
            min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) := by rw [← hmm]; ring
      _ ≤ A * ((d : ℝ) + 1) * min ((i : ℝ) + 1) (((d - i : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hA_pos.le) hB_pos_m.le
  have h4 : A / min ϑ ((d : ℝ) - ϑ) ≤ A * (d : ℝ) / C := by
    rw [div_le_div_iff₀ hC_pos_m hC_pos]
    have hmax : max ϑ ((d : ℝ) - ϑ) ≤ (d : ℝ) := max_le (by linarith) (by linarith)
    have hmm : min ϑ ((d : ℝ) - ϑ) * max ϑ ((d : ℝ) - ϑ) = C := min_mul_max _ _
    calc A * C
        = A * max ϑ ((d : ℝ) - ϑ) * min ϑ ((d : ℝ) - ϑ) := by rw [← hmm]; ring
      _ ≤ A * (d : ℝ) * min ϑ ((d : ℝ) - ϑ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hA_pos.le) hC_pos_m.le
  linarith

private lemma hypergeometricWeight_shift_two {n d χ i : ℕ} (hdn : d < n) (hχ : χ ≤ n - 1)
    (hi : i ≤ d) :
    (TauCeti.Probability.hypergeometricWeight n d χ i).toReal /
        (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ)) =
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
        (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) *
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) (i + 1)).toReal := by
  by_cases hiχ : i ≤ χ
  · have hi1 : i + 1 ≤ χ + 1 := by omega
    rw [TauCeti.Probability.hypergeometricWeight_of_le hiχ,
      TauCeti.Probability.hypergeometricWeight_of_le hi1,
      ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hsub1 : (n + 2) - (d + 2) = n - d := by omega
    have hsub2 : (χ + 1) - (i + 1) = χ - i := by omega
    rw [hsub1, hsub2]
    have hd_id : (d + 1) * (d + 2) * d.choose i =
        (d + 2).choose (i + 1) * (i + 1) * (d - i + 1) := by
      have h1 : (d + 1) * d.choose i = (d + 1).choose (i + 1) * (i + 1) :=
        Nat.add_one_mul_choose_eq d i
      have h2 : (d + 1).choose (i + 1) * (i + 1) = (d + 1).choose i * (d + 1 - i) :=
        Nat.choose_succ_right_eq (d + 1) i
      have h3 : (d + 2) * (d + 1).choose i = (d + 2).choose (i + 1) * (i + 1) :=
        Nat.add_one_mul_choose_eq (d + 1) i
      have hsub : d + 1 - i = d - i + 1 := by omega
      calc (d + 1) * (d + 2) * d.choose i
          = (d + 2) * ((d + 1) * d.choose i) := by ring
        _ = (d + 2) * ((d + 1).choose (i + 1) * (i + 1)) := by rw [h1]
        _ = (d + 2) * ((d + 1).choose i * (d + 1 - i)) := by rw [h2]
        _ = ((d + 2) * (d + 1).choose i) * (d - i + 1) := by rw [hsub]; ring
        _ = (d + 2).choose (i + 1) * (i + 1) * (d - i + 1) := by rw [h3]
    have hn_id : (n + 1) * (n + 2) * n.choose χ =
        (n + 2).choose (χ + 1) * (χ + 1) * (n - χ + 1) := by
      have h1 : (n + 1) * n.choose χ = (n + 1).choose (χ + 1) * (χ + 1) :=
        Nat.add_one_mul_choose_eq n χ
      have h2 : (n + 1).choose (χ + 1) * (χ + 1) = (n + 1).choose χ * (n + 1 - χ) :=
        Nat.choose_succ_right_eq (n + 1) χ
      have h3 : (n + 2) * (n + 1).choose χ = (n + 2).choose (χ + 1) * (χ + 1) :=
        Nat.add_one_mul_choose_eq (n + 1) χ
      have hsub : n + 1 - χ = n - χ + 1 := by omega
      calc (n + 1) * (n + 2) * n.choose χ
          = (n + 2) * ((n + 1) * n.choose χ) := by ring
        _ = (n + 2) * ((n + 1).choose (χ + 1) * (χ + 1)) := by rw [h1]
        _ = (n + 2) * ((n + 1).choose χ * (n + 1 - χ)) := by rw [h2]
        _ = ((n + 2) * (n + 1).choose χ) * (n - χ + 1) := by rw [hsub]; ring
        _ = (n + 2).choose (χ + 1) * (χ + 1) * (n - χ + 1) := by rw [h3]
    have hpos1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : ((d - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos3 : ((χ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos4 : ((n - χ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos5 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos6 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos7 : (n.choose χ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hpos8 : ((n + 2).choose (χ + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hpos1, hpos2, hpos3, hpos4, hpos5, hpos6, hpos7, hpos8]
    exact_mod_cast
      calc d.choose i * (n - d).choose (χ - i) * (χ + 1) * (n - χ + 1) *
              (d + 1) * (d + 2) * (n + 2).choose (χ + 1)
          = ((d + 1) * (d + 2) * d.choose i) * (n - d).choose (χ - i) *
              (χ + 1) * (n - χ + 1) * (n + 2).choose (χ + 1) := by ring
        _ = ((d + 2).choose (i + 1) * (i + 1) * (d - i + 1)) *
              (n - d).choose (χ - i) * (χ + 1) * (n - χ + 1) * (n + 2).choose (χ + 1) := by
            rw [hd_id]
        _ = (d + 2).choose (i + 1) * (n - d).choose (χ - i) * (i + 1) * (d - i + 1) *
              ((n + 2).choose (χ + 1) * (χ + 1) * (n - χ + 1)) := by ring
        _ = (d + 2).choose (i + 1) * (n - d).choose (χ - i) * (i + 1) * (d - i + 1) *
              ((n + 1) * (n + 2) * n.choose χ) := by rw [← hn_id]
        _ = (n - d).choose (χ - i) * n.choose χ * (i + 1) * (d - i + 1) *
              (n + 1) * (n + 2) * (d + 2).choose (i + 1) := by ring
  · rw [TauCeti.Probability.hypergeometricWeight_of_not_le hiχ,
      TauCeti.Probability.hypergeometricWeight_of_not_le (by omega)]
    simp

private lemma sum_shifted_hypergeom_sq_le {n d χ : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) (hχ1 : 1 ≤ χ)
    (hχn : χ ≤ n - 1) :
    let ϑ := (χ : ℝ) * (d : ℝ) / (n : ℝ)
    ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
          (((i : ℝ) - ϑ) ^ 2 / (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ))) ≤
      1 / ((d + 1 : ℕ) : ℝ) * (((n - d : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) +
        4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
          (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
  intro ϑ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set C := (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
    (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hrew : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
        (((i : ℝ) - ϑ) ^ 2 / (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ))) =
      C * ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) (i + 1)).toReal *
          (((i + 1 : ℕ) : ℝ) - (ϑ + 1)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_div_left_comm, hypergeometricWeight_shift_two hdn hχn hid]
    have hsub : ((i + 1 : ℕ) : ℝ) - (ϑ + 1) = (i : ℝ) - ϑ := by push_cast; ring
    rw [hsub]; ring
  have hsum_le : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) (i + 1)).toReal *
        (((i + 1 : ℕ) : ℝ) - (ϑ + 1)) ^ 2 ≤
      ∑ a ∈ Finset.range (d + 3),
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
          ((a : ℝ) - (ϑ + 1)) ^ 2 := by
    rw [Finset.sum_range_succ (n := d), Finset.sum_range_succ (n := d + 2),
      Finset.sum_range_succ (n := d + 1), Finset.sum_range_succ' (n := d)]
    have h0 : 0 ≤ (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) 0).toReal *
        (((0 : ℕ) : ℝ) - (ϑ + 1)) ^ 2 := by positivity
    have hd2_term : 0 ≤
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) (d + 2)).toReal *
          (((d + 2 : ℕ) : ℝ) - (ϑ + 1)) ^ 2 := by positivity
    linarith
  set μ' : ℝ := ((χ + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
  have hmean' : ∑ a ∈ Finset.range (d + 3),
      (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal * (a : ℝ) = μ' :=
    hypergeom_mean_id (n := n + 2) (d := d + 2) (χ := χ + 1) (by omega) (by omega) (by omega)
  have hvar' : ∑ a ∈ Finset.range (d + 3),
      (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
        ((a : ℝ) - μ') ^ 2 =
      μ' * ((((n + 2) - (d + 2) : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
        ((((n + 2) - (χ + 1) : ℕ) : ℝ) / (((n + 2) - 1 : ℕ) : ℝ)) :=
    hypergeom_var_id (n := n + 2) (d := d + 2) (χ := χ + 1) (by omega) (by omega) (by omega)
  have hsum_w' : ∑ a ∈ Finset.range (d + 3),
      (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal = 1 := by
    have h := TauCeti.Probability.sum_hypergeometricWeight (N := n + 2) (K := d + 2) (n := χ + 1)
      (by omega) (by omega)
    have hsub : ∑ a ∈ Finset.range (d + 3),
        TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a =
        ∑ a ∈ Finset.range (χ + 2),
          TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a := by
      have hmin : ∀ a ∈ Finset.range (min (d + 2) (χ + 1) + 1),
          a ∈ Finset.range (d + 3) ∧ a ∈ Finset.range (χ + 2) := fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp only [Finset.mem_range]; omega
      have s1 : ∑ a ∈ Finset.range (d + 3),
          TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a =
          ∑ a ∈ Finset.range (min (d + 2) (χ + 1) + 1),
            TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a := by
        refine (Finset.sum_subset (fun a ha ↦ (hmin a ha).1) fun a ha hnot ↦ ?_).symm
        rw [Finset.mem_range] at ha hnot
        exact TauCeti.Probability.hypergeometricWeight_of_not_le (by omega)
      have s2 : ∑ a ∈ Finset.range (χ + 2),
          TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a =
          ∑ a ∈ Finset.range (min (d + 2) (χ + 1) + 1),
            TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a := by
        refine (Finset.sum_subset (fun a ha ↦ (hmin a ha).2) fun a ha hnot ↦ ?_).symm
        rw [Finset.mem_range] at ha hnot
        by_contra hne
        have := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff
          (n + 2) (d + 2) (χ + 1) a).mp hne
        omega
      rw [s1, s2]
    rw [← ENNReal.toReal_sum (fun a _ ↦
        TauCeti.Probability.hypergeometricWeight_ne_top (n + 2) (d + 2) (χ + 1) a (by omega)),
      hsub, h, ENNReal.toReal_one]
  have hbias_sq : (μ' - (ϑ + 1)) ^ 2 ≤ 4 := by
    have hge : 0 ≤ μ' - ϑ := by
      dsimp [μ', ϑ]; rw [sub_nonneg, div_le_div_iff₀ hn_pos (by positivity)]
      have h1 : (χ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn.le
      push_cast; nlinarith
    have hle : μ' - ϑ ≤ 3 := by
      dsimp [μ', ϑ]; rw [div_sub_div _ _ (by positivity) hn_pos.ne', div_le_iff₀ (by positivity)]
      have h1 : (χ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn.le
      push_cast; nlinarith
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq]; norm_num; rw [abs_le]; constructor <;> linarith
  have hdecomp : ∑ a ∈ Finset.range (d + 3),
      (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
        ((a : ℝ) - (ϑ + 1)) ^ 2 =
      ∑ a ∈ Finset.range (d + 3),
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
          ((a : ℝ) - μ') ^ 2 + (μ' - (ϑ + 1)) ^ 2 := by
    have hterm : ∀ a ∈ Finset.range (d + 3),
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
          ((a : ℝ) - (ϑ + 1)) ^ 2 =
        (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
          ((a : ℝ) - μ') ^ 2 +
        2 * (μ' - (ϑ + 1)) *
          ((TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal * (a : ℝ)) -
        2 * (μ' - (ϑ + 1)) * μ' *
          (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal +
        (μ' - (ϑ + 1)) ^ 2 *
          (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal :=
      fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hmean', hsum_w']
    ring
  have h1 : C * (μ' * ((((n + 2) - (d + 2) : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
      ((((n + 2) - (χ + 1) : ℕ) : ℝ) / (((n + 2) - 1 : ℕ) : ℝ))) =
      1 / ((d + 1 : ℕ) : ℝ) * (((n - d : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
    have hs1 : (n + 2) - (d + 2) = n - d := by omega
    have hs2 : (n + 2) - (χ + 1) = n - χ + 1 := by omega
    have hs3 : (n + 2) - 1 = n + 1 := by omega
    rw [hs1, hs2, hs3]; dsimp [C, μ']
    have hp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp3 : ((χ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp4 : ((n - χ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp5 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp6 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3, hp4, hp5, hp6]
  calc ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
          (((i : ℝ) - ϑ) ^ 2 / (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ)))
      = C * ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) (i + 1)).toReal *
            (((i + 1 : ℕ) : ℝ) - (ϑ + 1)) ^ 2 := hrew
    _ ≤ C * (∑ a ∈ Finset.range (d + 3),
          (TauCeti.Probability.hypergeometricWeight (n + 2) (d + 2) (χ + 1) a).toReal *
            ((a : ℝ) - μ') ^ 2 + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
          linarith [hsum_le, hdecomp, hbias_sq]
    _ = C * (μ' * ((((n + 2) - (d + 2) : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          ((((n + 2) - (χ + 1) : ℕ) : ℝ) / (((n + 2) - 1 : ℕ) : ℝ))) + C * 4 := by
          rw [hvar', mul_add]
    _ = 1 / ((d + 1 : ℕ) : ℝ) * (((n - d : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) +
          4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
            (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) *
              ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
          rw [h1]; dsimp [C]; ring

/-- **Lemma `lem:match` (`match.tex:30-38`, `lem_match.tex:1-175`)**: at the optimal pool size
`χ* = optPoolSize f n d`, there exists an index `i ∈ {0, ..., d} \ {θ}` (where `θ = matchPivot ϑ`
and `ϑ = χ* d / n`) achieving `(γ(i) (f(i) - f(θ)) / (i - ϑ))² > σ²(χ*) / 11`. -/
theorem exists_match_point {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    let χ := optPoolSize f n d
    let ϑ := (χ : ℝ) * (d : ℝ) / (n : ℝ)
    let θ := matchPivot ϑ
    ∃ i ∈ Finset.range (d + 1), i ≠ θ ∧
      (matchGamma d i ϑ * (f i - f θ) / ((i : ℝ) - ϑ)) ^ 2 >
        hypergeomTestVar f n d χ / 11 := by
  intro χ ϑ θ
  have hn : 1 < n := by omega
  have hχ_mem := Finset.mem_Icc.mp (optPoolSize_mem_Icc f d hn)
  have hχ1 : 1 ≤ χ := hχ_mem.1; have hχn : χ ≤ n - 1 := hχ_mem.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hϑ0 : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑd : ϑ < (d : ℝ) := by
    dsimp [ϑ]; rw [div_lt_iff₀ hn_pos, mul_comm (d : ℝ) (n : ℝ)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega : χ < n)) hd_pos
  obtain ⟨hθd, hθ_dist, _, _⟩ := matchPivot_properties hϑ0 hϑd
  have hvar_pos := hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt
  by_contra! h_all
  have h_all' : ∀ i ∈ Finset.range (d + 1),
      (f i - f θ) ^ 2 ≤
        (hypergeomTestVar f n d χ / 11) * (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) := by
    intro i hi
    by_cases hiθ : i = θ
    · subst hiθ; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (div_nonneg hvar_pos.le (by norm_num))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hle := h_all i hi hiθ
      have hiϑ : (i : ℝ) ≠ ϑ := fun h0 ↦ by
        have hsub : (i : ℝ) - (θ : ℝ) = -((θ : ℝ) - ϑ) := by linarith
        have habs1 : |(i : ℝ) - (θ : ℝ)| ≤ 1 / 2 := by rw [hsub, abs_neg]; exact hθ_dist
        have habs2 : (1 : ℝ) ≤ |(i : ℝ) - (θ : ℝ)| := by
          rcases lt_trichotomy i θ with hlt | rfl | hgt
          · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
            have : (i : ℝ) + 1 ≤ (θ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ θ)
            linarith
          · exact absurd rfl hiθ
          · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
            have : (θ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : θ + 1 ≤ i)
            linarith
        linarith
      have hγ_pos := matchGamma_pos hϑ0 hϑd hiϑ
      have hden_pos : 0 < ((i : ℝ) - ϑ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hiϑ)
      rw [div_pow, mul_pow, div_le_iff₀ hden_pos] at hle
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hγ_pos)]
      linarith
  have hsum_w : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal = 1 := by
    have h := TauCeti.Probability.sum_hypergeometricWeight (N := n) (K := d) (n := χ)
      hdn.le (by omega)
    have hsub : ∑ i ∈ Finset.range (d + 1),
        TauCeti.Probability.hypergeometricWeight n d χ i =
        ∑ i ∈ Finset.range (χ + 1),
          TauCeti.Probability.hypergeometricWeight n d χ i := by
      have hmin : ∀ a ∈ Finset.range (min d χ + 1),
          a ∈ Finset.range (d + 1) ∧ a ∈ Finset.range (χ + 1) := fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp only [Finset.mem_range]; omega
      have s1 : ∑ a ∈ Finset.range (d + 1), TauCeti.Probability.hypergeometricWeight n d χ a =
          ∑ a ∈ Finset.range (min d χ + 1), TauCeti.Probability.hypergeometricWeight n d χ a := by
        refine (Finset.sum_subset (fun a ha ↦ (hmin a ha).1) fun a ha hnot ↦ ?_).symm
        rw [Finset.mem_range] at ha hnot
        exact TauCeti.Probability.hypergeometricWeight_of_not_le (by omega)
      have s2 : ∑ a ∈ Finset.range (χ + 1), TauCeti.Probability.hypergeometricWeight n d χ a =
          ∑ a ∈ Finset.range (min d χ + 1), TauCeti.Probability.hypergeometricWeight n d χ a := by
        refine (Finset.sum_subset (fun a ha ↦ (hmin a ha).2) fun a ha hnot ↦ ?_).symm
        rw [Finset.mem_range] at ha hnot
        by_contra hne
        have := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ a).mp hne; omega
      rw [s1, s2]
    rw [← ENNReal.toReal_sum (fun a _ ↦
        TauCeti.Probability.hypergeometricWeight_ne_top n d χ a (by omega)),
      hsub, h, ENNReal.toReal_one]
  have hmean_f : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * f i =
      hypergeomTestMean f n d χ := rfl
  have hE_lhs : hypergeomTestVar f n d χ ≤
      ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2 := by
    have hdecomp : ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2 =
        hypergeomTestVar f n d χ + (hypergeomTestMean f n d χ - f θ) ^ 2 := by
      rw [hypergeomTestVar_def]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2 =
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (f i - hypergeomTestMean f n d χ) ^ 2 +
          2 * (hypergeomTestMean f n d χ - f θ) *
            ((TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
              (f i - hypergeomTestMean f n d χ)) +
          (hypergeomTestMean f n d χ - f θ) ^ 2 *
            (TauCeti.Probability.hypergeometricWeight n d χ i).toReal := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
      have hcent : ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (f i - hypergeomTestMean f n d χ) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmean_f, hsum_w, one_mul, sub_self]
      rw [hcent]; ring
    linarith [sq_nonneg (hypergeomTestMean f n d χ - f θ)]
  have hE_rhs : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2 ≤
      (hypergeomTestVar f n d χ / 11) *
        ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    calc (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2
        ≤ (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            ((hypergeomTestVar f n d χ / 11) * (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h_all' i hi) ENNReal.toReal_nonneg
      _ = (hypergeomTestVar f n d χ / 11) *
            ((TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
              (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2)) := by ring
  have hvar_num : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * ((i : ℝ) - ϑ) ^ 2 =
      ϑ * (((n - d : ℕ) : ℝ) / (n : ℝ)) * (((n - χ : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
    hypergeom_var_id hdn.le (by omega) (by omega)
  have hcomm_bound : (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) *
      ∑ i ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * ((i : ℝ) - ϑ) ^ 2 ≤ 1 := by
    rw [hvar_num]
    have hd_sub : (d : ℝ) - ϑ = ((n - χ : ℕ) : ℝ) * (d : ℝ) / (n : ℝ) := by
      dsimp [ϑ]; rw [Nat.cast_sub (by omega : χ ≤ n)]; field_simp [hn_pos.ne']
    rw [hd_sub]
    have hprod_pos : 0 < ϑ * (((n - χ : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) := by
      have : 0 < ((n - χ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [ϑ]; positivity
    have h1 : (d : ℝ) / (((χ : ℝ) * (d : ℝ) / (n : ℝ)) * (((n - χ : ℕ) : ℝ) * (d : ℝ) / (n : ℝ))) *
        (((χ : ℝ) * (d : ℝ) / (n : ℝ)) * (((n - d : ℕ) : ℝ) / (n : ℝ)) *
          (((n - χ : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) =
        ((n - d : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      have hχ_ne : (χ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnχ_ne : ((n - χ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_pos.ne', hd_pos.ne', hχ_ne, hnχ_ne, hn1_ne]
    change (d : ℝ) / (((χ : ℝ) * (d : ℝ) / (n : ℝ)) * (((n - χ : ℕ) : ℝ) * (d : ℝ) / (n : ℝ))) *
      (((χ : ℝ) * (d : ℝ) / (n : ℝ)) * (((n - d : ℕ) : ℝ) / (n : ℝ)) *
        (((n - χ : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) ≤ 1
    rw [h1, div_le_one (Nat.cast_pos.mpr (by omega))]
    exact Nat.cast_le.mpr (by omega)
  have hE_lt11 : ∑ i ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
        (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) < 11 := by
    by_cases h_edge : ϑ < 1 ∨ (d : ℝ) - 1 < ϑ
    · have hsum_le : ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) ≤
          ∑ i ∈ Finset.range (d + 1),
            (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
              (1 + ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ))) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sq_div_matchGamma_sq_le_small hϑ0 hϑd h_edge)
            ENNReal.toReal_nonneg
      have hrew : ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (1 + ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ))) =
          1 + (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) *
            ∑ i ∈ Finset.range (d + 1),
              (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * ((i : ℝ) - ϑ) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hsum_w, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    · push Not at h_edge
      have hd2 : 2 ≤ d := by
        have : (2 : ℝ) ≤ (d : ℝ) := by linarith [h_edge.1, h_edge.2]
        exact_mod_cast this
      have hsum_le : ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) ≤
          ∑ i ∈ Finset.range (d + 1),
            (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
              (1 + ((i : ℝ) - ϑ) ^ 2 * ((d : ℝ) + 1) /
                (((i : ℝ) + 1) * (((d - i : ℕ) : ℝ) + 1)) +
                ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ))) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left
            (sq_div_matchGamma_sq_le_interior (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
              h_edge.1 h_edge.2)
            ENNReal.toReal_nonneg
      have hrew : ∑ i ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
            (1 + ((i : ℝ) - ϑ) ^ 2 * ((d : ℝ) + 1) /
              (((i : ℝ) + 1) * (((d - i : ℕ) : ℝ) + 1)) +
              ((i : ℝ) - ϑ) ^ 2 * (d : ℝ) / (ϑ * ((d : ℝ) - ϑ))) =
          1 + ((d + 1 : ℕ) : ℝ) *
            ∑ i ∈ Finset.range (d + 1),
              (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
                (((i : ℝ) - ϑ) ^ 2 / (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ))) +
          (d : ℝ) / (ϑ * ((d : ℝ) - ϑ)) *
            ∑ i ∈ Finset.range (d + 1),
              (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * ((i : ℝ) - ϑ) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hsum_w, Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hshift := sum_shifted_hypergeom_sq_le (n := n) (d := d) (χ := χ) hd2 hdn hχ1 hχn
      have hχ_lo : (n : ℝ) ≤ (χ : ℝ) * (d : ℝ) := by
        have h1 : (1 : ℝ) ≤ (χ : ℝ) * (d : ℝ) / (n : ℝ) := h_edge.1
        rwa [le_div_iff₀ hn_pos, one_mul] at h1
      have hχ_hi : (χ : ℝ) * (d : ℝ) ≤ ((d : ℝ) - 1) * (n : ℝ) := by
        have h1 : (χ : ℝ) * (d : ℝ) / (n : ℝ) ≤ (d : ℝ) - 1 := h_edge.2
        rwa [div_le_iff₀ hn_pos] at h1
      have hquad_ge : ((n : ℝ) + (d : ℝ)) * ((n : ℝ) * ((d : ℝ) - 1) + (d : ℝ)) ≤
          ((d : ℝ) ^ 2) * (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ)) := by
        have hsub_cast : ((n - χ + 1 : ℕ) : ℝ) = (n : ℝ) - (χ : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : χ ≤ n), Nat.cast_one]
        rw [hsub_cast]; push_cast
        have hring : ((d : ℝ) ^ 2) * (((χ : ℝ) + 1) * ((n : ℝ) - (χ : ℝ) + 1)) -
            ((n : ℝ) + (d : ℝ)) * ((n : ℝ) * ((d : ℝ) - 1) + (d : ℝ)) =
          ((χ : ℝ) * (d : ℝ) - (n : ℝ)) * (((d : ℝ) - 1) * (n : ℝ) - (χ : ℝ) * (d : ℝ)) := by
          ring
        have h1 : 0 ≤
            ((χ : ℝ) * (d : ℝ) - (n : ℝ)) * (((d : ℝ) - 1) * (n : ℝ) - (χ : ℝ) * (d : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hterm2_lt : ((d + 1 : ℕ) : ℝ) *
          (4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
            (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) *
              ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) < 8 := by
        have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hprod_pos : 0 < ((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) := by
          positivity
        have hsimp : ((d + 1 : ℕ) : ℝ) *
            (4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
              (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) *
                ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) =
            4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
              (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
          field_simp [hd1_ne]
        rw [hsimp, div_lt_iff₀ hprod_pos]
        have hd2_r : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
        have hdn_r : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ n)
        have hstep1 : 4 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) * ((d : ℝ) ^ 2) <
            8 * (((n : ℝ) + (d : ℝ)) *
              ((n : ℝ) * ((d : ℝ) - 1) + (d : ℝ)) * ((d + 2 : ℕ) : ℝ)) := by
          push_cast
          set v : ℝ := (d : ℝ) - 2
          have hv : 0 ≤ v := by linarith
          have hid_alg :
              8 * (((n : ℝ) + (d : ℝ)) * ((n : ℝ) * ((d : ℝ) - 1) + (d : ℝ)) * ((d : ℝ) + 2)) -
                4 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ((d : ℝ) ^ 2) =
              4 * (v ^ 2 + 6 * v + 4) * (n : ℝ) ^ 2 +
                4 * (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * (n : ℝ) +
                4 * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2) := by
            dsimp [v]; ring
          have hpos_rhs :
              0 < 4 * (v ^ 2 + 6 * v + 4) * (n : ℝ) ^ 2 +
                4 * (2 * (d : ℝ) ^ 3 + (d : ℝ) ^ 2) * (n : ℝ) +
                4 * (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2) := by
            positivity
          linarith
        have hstep2 :
            8 * (((n : ℝ) + (d : ℝ)) * ((n : ℝ) * ((d : ℝ) - 1) + (d : ℝ)) * ((d + 2 : ℕ) : ℝ)) ≤
              8 * (((χ + 1 : ℕ) : ℝ) * ((n - χ + 1 : ℕ) : ℝ) *
                ((d + 2 : ℕ) : ℝ)) * ((d : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_right hquad_ge
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg (d + 2)))
          linarith
        have hlt_mul := hstep1.trans_le hstep2
        exact lt_of_mul_lt_mul_right hlt_mul (sq_nonneg (d : ℝ))
      have hterm1_le : ((d + 1 : ℕ) : ℝ) *
          (1 / ((d + 1 : ℕ) : ℝ) * (((n - d : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))) ≤ 1 := by
        have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel hd1_ne, one_mul,
          div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.cast_le.mpr (by omega)
      have hprod_shift := mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg (d + 1))
      rw [mul_add] at hprod_shift
      linarith
  have h11 : hypergeomTestVar f n d χ < (hypergeomTestVar f n d χ / 11) * 11 := by
    calc hypergeomTestVar f n d χ
        ≤ ∑ i ∈ Finset.range (d + 1),
            (TauCeti.Probability.hypergeometricWeight n d χ i).toReal * (f i - f θ) ^ 2 := hE_lhs
      _ ≤ (hypergeomTestVar f n d χ / 11) *
            ∑ i ∈ Finset.range (d + 1),
              (TauCeti.Probability.hypergeometricWeight n d χ i).toReal *
                (((i : ℝ) - ϑ) ^ 2 / (matchGamma d i ϑ) ^ 2) := hE_rhs
      _ < (hypergeomTestVar f n d χ / 11) * 11 :=
          mul_lt_mul_of_pos_left hE_lt11 (div_pos hvar_pos (by norm_num))
  rw [div_mul_cancel₀ _ (by norm_num : (11 : ℝ) ≠ 0)] at h11
  exact lt_irrefl _ h11

/-- **Proposition `prop:match` (`match.tex:45-132`, `eq:math:key-equation`)**: there exists an
interval `0 ≤ L' < U' ≤ d` such that
`(β(d, L', U') * (f(U') - f(L')) / (U' - L'))² ≥ σ²(χ*) / 176`. -/
theorem exists_match_interval {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    ∃ L' U' : ℕ, L' < U' ∧ U' ≤ d ∧ f L' < f U' ∧
      hypergeomTestVar f n d (optPoolSize f n d) / 176 ≤
        (intervalBeta d L' U' * (f U' - f L') / ((U' : ℝ) - L')) ^ 2 := by
  set χ := optPoolSize f n d
  set ϑ := (χ : ℝ) * (d : ℝ) / (n : ℝ)
  set θ := matchPivot ϑ
  have hn : 1 < n := by omega
  have hχ_mem := Finset.mem_Icc.mp (optPoolSize_mem_Icc f d hn)
  have hχ1 : 1 ≤ χ := hχ_mem.1
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hϑ0 : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑd : ϑ < (d : ℝ) := by
    dsimp [ϑ]; rw [div_lt_iff₀ hn_pos, mul_comm (d : ℝ) (n : ℝ)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega : χ < n)) hd_pos
  obtain ⟨hθd, hθ_dist, hθ_le, hϑ_le⟩ := matchPivot_properties hϑ0 hϑd
  obtain ⟨i, hi_rng, hiθ, hi_gt⟩ := exists_match_point hd1 hdn hf_mono hf_mem hf_lt
  change i ≠ θ at hiθ
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
  set L' := min i θ; set U' := max i θ
  have hLU : L' < U' := by dsimp [L', U']; omega
  have hUd : U' ≤ d := by dsimp [L', U']; omega
  have hU_sub_L : (U' : ℝ) - (L' : ℝ) = |(i : ℝ) - (θ : ℝ)| := by
    rcases le_total i θ with h | h
    · have h1 : L' = i := min_eq_left h; have h2 : U' = θ := max_eq_right h
      rw [h1, h2, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring
    · have h1 : L' = θ := min_eq_right h; have h2 : U' = i := max_eq_left h
      rw [h1, h2, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have hf_sq : (f U' - f L') ^ 2 = (f i - f θ) ^ 2 := by
    rcases le_total i θ with h | h
    · rw [show L' = i from min_eq_left h, show U' = θ from max_eq_right h]; ring
    · rw [show L' = θ from min_eq_right h, show U' = i from max_eq_left h]
  have h1_le_diff : (1 : ℝ) ≤ |(i : ℝ) - (θ : ℝ)| := by
    rcases lt_trichotomy i θ with hlt | rfl | hgt
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
      have : (i : ℝ) + 1 ≤ (θ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ θ)
      linarith
    · exact absurd rfl hiθ
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
      have : (θ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : θ + 1 ≤ i)
      linarith
  have hstep_sq : ((U' : ℝ) - (L' : ℝ)) ^ 2 ≤ 4 * ((i : ℝ) - ϑ) ^ 2 := by
    rw [hU_sub_L]
    have htri : |(i : ℝ) - (θ : ℝ)| ≤ |(i : ℝ) - ϑ| + |(θ : ℝ) - ϑ| := by
      calc |(i : ℝ) - (θ : ℝ)| = |((i : ℝ) - ϑ) - ((θ : ℝ) - ϑ)| := by ring_nf
        _ ≤ |(i : ℝ) - ϑ| + |(θ : ℝ) - ϑ| := abs_sub _ _
    have hhalf : |(θ : ℝ) - ϑ| ≤ |(i : ℝ) - ϑ| := by linarith
    have habs_le : |(i : ℝ) - (θ : ℝ)| ≤ 2 * |(i : ℝ) - ϑ| := by linarith
    calc |(i : ℝ) - (θ : ℝ)| ^ 2 ≤ (2 * |(i : ℝ) - ϑ|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = 4 * ((i : ℝ) - ϑ) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have hγ_le_2β : matchGamma d i ϑ ≤ 2 * intervalBeta d L' U' := by
    rw [matchGamma_def, intervalBeta_def]
    have hL_min : Real.sqrt ((L' : ℝ) + 1) =
        min (Real.sqrt ((i : ℝ) + 1)) (Real.sqrt ((θ : ℝ) + 1)) := by
      rcases le_total i θ with h | h
      · rw [show L' = i from min_eq_left h,
          min_eq_left (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : i + 1 ≤ θ + 1)))]
      · rw [show L' = θ from min_eq_right h,
          min_eq_right (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : θ + 1 ≤ i + 1)))]
    have hU_min : Real.sqrt (((d - U' : ℕ) : ℝ) + 1) =
        min (Real.sqrt (((d - i : ℕ) : ℝ) + 1)) (Real.sqrt (((d - θ : ℕ) : ℝ) + 1)) := by
      rcases le_total i θ with h | h
      · rw [show U' = θ from max_eq_right h,
          min_eq_right (Real.sqrt_le_sqrt
            (by exact_mod_cast (by omega : (d - θ) + 1 ≤ (d - i) + 1)))]
      · rw [show U' = i from max_eq_left h,
          min_eq_left (Real.sqrt_le_sqrt
            (by exact_mod_cast (by omega : (d - i) + 1 ≤ (d - θ) + 1)))]
    have h1 : |(i : ℝ) - ϑ| ≤ 2 * ((U' : ℝ) - (L' : ℝ)) := by
      rw [hU_sub_L]
      have htri : |(i : ℝ) - ϑ| ≤ |(i : ℝ) - (θ : ℝ)| + |(θ : ℝ) - ϑ| := by
        calc |(i : ℝ) - ϑ| = |((i : ℝ) - (θ : ℝ)) + ((θ : ℝ) - ϑ)| := by ring_nf
          _ ≤ |(i : ℝ) - (θ : ℝ)| + |(θ : ℝ) - ϑ| := abs_add_le _ _
      linarith
    have h2 : Real.sqrt (ϑ + 1) ≤ 2 * Real.sqrt ((θ : ℝ) + 1) := by
      have hle : ϑ + 1 ≤ 4 * ((θ : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ (θ : ℝ) by positivity]
      calc Real.sqrt (ϑ + 1) ≤ Real.sqrt (4 * ((θ : ℝ) + 1)) := Real.sqrt_le_sqrt hle
        _ = 2 * Real.sqrt ((θ : ℝ) + 1) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h3 : Real.sqrt ((d : ℝ) - ϑ + 1) ≤ 2 * Real.sqrt (((d - θ : ℕ) : ℝ) + 1) := by
      have hsub_cast : ((d - θ : ℕ) : ℝ) = (d : ℝ) - (θ : ℝ) := Nat.cast_sub hθd
      rw [hsub_cast]
      have hle : (d : ℝ) - ϑ + 1 ≤ 4 * ((d : ℝ) - (θ : ℝ) + 1) := by
        have : 0 ≤ (d : ℝ) - (θ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hθd)
        linarith
      calc Real.sqrt ((d : ℝ) - ϑ + 1) ≤ Real.sqrt (4 * ((d : ℝ) - (θ : ℝ) + 1)) :=
            Real.sqrt_le_sqrt hle
        _ = 2 * Real.sqrt ((d : ℝ) - (θ : ℝ) + 1) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num), hL_min, hU_min,
      mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans h1) (le_min (le_min ?_ ?_) (le_min ?_ ?_))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (by linarith [Real.sqrt_nonneg ((i : ℝ) + 1)]))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans h2)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
        (by linarith [Real.sqrt_nonneg (((d - i : ℕ) : ℝ) + 1)])))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans h3)))
  have hvar_pos := hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt
  have hiϑ_ne : (i : ℝ) - ϑ ≠ 0 := by
    intro h0
    have : (matchGamma d i ϑ * (f i - f θ) / ((i : ℝ) - ϑ)) ^ 2 = 0 := by simp [h0]
    linarith
  have hγ_pos : 0 < matchGamma d i ϑ := matchGamma_pos hϑ0 hϑd (sub_ne_zero.mp hiϑ_ne)
  have hβ_pos : 0 < intervalBeta d L' U' := intervalBeta_pos hLU hUd
  have hU_sub_L_pos : 0 < (U' : ℝ) - (L' : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hmain : hypergeomTestVar f n d χ / 176 ≤
      (intervalBeta d L' U' * (f U' - f L') / ((U' : ℝ) - L')) ^ 2 := by
    have hγ_sq : (matchGamma d i ϑ) ^ 2 ≤ 4 * (intervalBeta d L' U') ^ 2 := by
      calc (matchGamma d i ϑ) ^ 2 ≤ (2 * intervalBeta d L' U') ^ 2 :=
            pow_le_pow_left₀ hγ_pos.le hγ_le_2β 2
        _ = 4 * (intervalBeta d L' U') ^ 2 := by ring
    have h1 : (matchGamma d i ϑ * (f i - f θ) / ((i : ℝ) - ϑ)) ^ 2 / 16 ≤
        (intervalBeta d L' U' * (f U' - f L') / ((U' : ℝ) - L')) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, mul_pow, hf_sq, div_div]
      calc (matchGamma d i ϑ ^ 2 * (f i - f θ) ^ 2) / (((i : ℝ) - ϑ) ^ 2 * 16)
          ≤ (4 * intervalBeta d L' U' ^ 2 * (f i - f θ) ^ 2) / (((U' : ℝ) - L') ^ 2 * 4) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _)) (by positivity) ?_
              linarith [mul_pos (sq_pos_of_pos hU_sub_L_pos) (by norm_num : (0 : ℝ) < 12)]
        _ = (intervalBeta d L' U' ^ 2 * (f i - f θ) ^ 2) / ((U' : ℝ) - L') ^ 2 := by
              field_simp [hU_sub_L_pos.ne']
    linarith
  have hf_lt_LU : f L' < f U' := by
    refine lt_of_le_of_ne (hf_mono hLU.le) fun heq ↦ ?_
    have hzero : (intervalBeta d L' U' * (f U' - f L') / ((U' : ℝ) - L')) ^ 2 = 0 := by
      simp [heq]
    linarith
  exact ⟨L', U', hLU, hUd, hf_lt_LU, hmain⟩

/-- Consequence of Proposition `prop:match`: `H(f) ≤ 176 / σ²(χ*)`. -/
theorem sensitivityParam_le_div_var {f : ℕ → ℝ} {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) :
    sensitivityParam f d ≤ 176 / hypergeomTestVar f n d (optPoolSize f n d) := by
  obtain ⟨L', U', hLU, hUd, hf_lt_LU, hkey⟩ := exists_match_interval hd1 hdn hf_mono hf_mem hf_lt
  have hvar_pos := hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt
  have hβ_pos := intervalBeta_pos hLU hUd
  have hU_sub_L_pos : 0 < (U' : ℝ) - (L' : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hf_sub_pos : 0 < f U' - f L' := sub_pos.mpr hf_lt_LU
  have heq : (1 / intervalBeta d L' U' * (((U' : ℝ) - L') / (f U' - f L'))) ^ 2 =
      ((intervalBeta d L' U' * (f U' - f L') / ((U' : ℝ) - L')) ^ 2)⁻¹ := by
    field_simp [hβ_pos.ne', hU_sub_L_pos.ne', hf_sub_pos.ne']
  have hinv := inv_anti₀ (div_pos hvar_pos (by norm_num : (0 : ℝ) < 176)) hkey
  rw [inv_div] at hinv
  exact (sensitivityParam_le_of_lt hLU hUd hf_lt_LU).trans (heq ▸ hinv)

/-! ### Upper-to-lower sample-complexity matching theorem (`thm:match`) -/

/-- **Theorem `thm:match` (`main_results.tex:202-204`, `match.tex:146-159`, finite-sample form)**:
for all `1 ≤ d < n` and `ε ∈ (0, 1)`, the achievability test-count bound satisfies
`⌈Γ(q*)⌉ ≤ 66178992 * (P_min(q*) / (μ(χ*)(1 - μ(χ*)))) * h(f) * d * log₂(2n / ε) + 1`,
where `66178992 = 376017 * 176`. -/
theorem thm_match_ratio {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (Nat.ceil (reqTests f n d ε (optDesignProb f d)) : ℝ) ≤
      66178992 *
        (minTestSensitivity f d (optDesignProb f d) /
          (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d)))) *
        concentrationParam f n d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) + 1 := by
  have hn : 1 ≤ n := hd1.trans hdn.le
  have hub := (reqTests_ceil_le hd1 hn hf_mono hf_mem hf_lt hε).1
  have hH := sensitivityParam_le_div_var hd1 hdn hf_mono hf_mem hf_lt
  have hq := optDesignProb_mem_Ioo f d
  have hpmin_nn : 0 ≤ minTestSensitivity f d (optDesignProb f d) :=
    (minTestSensitivity_pos hd1 hf_mono hf_mem hf_lt hq).le
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num)
    ((one_le_div hε.1).mpr (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith [hε.2]))
  have hmean := hypergeomTestMean_optPoolSize_mem_Ioo hd1 hdn hf_mono hf_mem hf_lt
  have hvar_pos := hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt
  have hm_prod_ne : hypergeomTestMean f n d (optPoolSize f n d) *
      (1 - hypergeomTestMean f n d (optPoolSize f n d)) ≠ 0 :=
    (mul_pos hmean.1 (sub_pos.mpr hmean.2)).ne'
  have hconc_id : (176 / hypergeomTestVar f n d (optPoolSize f n d)) =
      176 * (concentrationParam f n d /
        (hypergeomTestMean f n d (optPoolSize f n d) *
          (1 - hypergeomTestMean f n d (optPoolSize f n d)))) := by
    rw [concentrationParam_eq_optPoolSize]
    field_simp [hvar_pos.ne', hm_prod_ne]; exact (div_self hm_prod_ne).symm
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 376017) hpmin_nn))
      (Nat.cast_nonneg d))
    hlog_nn
  rw [hconc_id] at hmul
  have hrew : 376017 * minTestSensitivity f d (optDesignProb f d) *
      (176 * (concentrationParam f n d /
        (hypergeomTestMean f n d (optPoolSize f n d) *
          (1 - hypergeomTestMean f n d (optPoolSize f n d))))) *
      (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) =
      66178992 *
        (minTestSensitivity f d (optDesignProb f d) /
          (hypergeomTestMean f n d (optPoolSize f n d) *
            (1 - hypergeomTestMean f n d (optPoolSize f n d)))) *
        concentrationParam f n d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) := by ring
  linarith

/-- For `1 ≤ d`, `1 ≤ n`, monotone `f : ℕ → [0, 1]` with `f 0 < f d`, `ε ∈ (0, 1)`, and
`q ∈ (0, 1)`, the test requirement satisfies `1 ≤ reqTests f n d ε q`. -/
theorem one_le_reqTests {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ reqTests f n d ε q := by
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq,
    reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
  have hΔ_pos := itemInclSensitivity_pos hd hf_mono hf_lt hq
  have hmax := max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq
  have hΔ_le : itemInclSensitivity f d q ≤ minTestSensitivity f d q := (le_max_left _ _).trans hmax
  have hΔ'_le1 : q / (1 - q) * itemInclSensitivity f d q ≤ 1 := by
    rw [← itemExclSensitivity_eq hd hq.2.ne]
    exact ((le_max_right _ _).trans hmax).trans (minTestSensitivity_le_one hd hf_mono hf_mem hq)
  have hqΔ_le : q * itemInclSensitivity f d q ≤ 1 - q := by
    rw [div_mul_eq_mul_div, div_le_one (sub_pos.mpr hq.2)] at hΔ'_le1; exact hΔ'_le1
  have hratio : 1 ≤ minTestSensitivity f d q * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) := by
    rw [one_le_div (mul_pos hq.1 (sq_pos_of_pos hΔ_pos))]; nlinarith [hq.1]
  have hlog1 : 1 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hε.1).mpr ?_)
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith [hε.2]
  have hrew : minTestSensitivity f d q * ((2704 / 75) * (1 - q) /
      (q * (itemInclSensitivity f d q) ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε)) =
    (2704 / 75) * (minTestSensitivity f d q * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2)) *
      Real.logb 2 (2 * (n : ℝ) / ε) := by ring
  rw [hrew]
  have h1 : (1 : ℝ) ≤ (2704 / 75) * (minTestSensitivity f d q * (1 - q) /
      (q * (itemInclSensitivity f d q) ^ 2)) := by linarith
  nlinarith

private lemma reqTests_optDesignProb_le {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    reqTests f n d ε (optDesignProb f d) ≤
      376017 * minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d * (d : ℝ) *
        Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hq := optDesignProb_mem_Ioo f d
  obtain ⟨qStar, hqStar_mem, hqStar_le⟩ :=
    exists_reqTestsUpper_le_sensitivityParam hd hn hf_mono hf_mem hf_lt hε
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq]
  exact (mul_le_mul_of_nonneg_left ((reqTestsUpper_optDesignProb_le hd hn hf_mono hf_mem hf_lt
    hε hqStar_mem).trans hqStar_le)
      (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq).le).trans_eq (by ring)

private lemma minTestSensitivity_div_sq_gap_mul_concentrationParam_le_two {f : ℕ → ℝ} {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) :
    minTestSensitivity f d (optDesignProb f d) /
      ((f d - f 0) ^ 2 * concentrationParam f n d) ≤ 2 := by
  set χ := optPoolSize f n d; set a := f 0; set b := f d
  set μ := hypergeomTestMean f n d χ; set v := hypergeomTestVar f n d χ
  have hχ : χ ≤ n := by
    have := (Finset.mem_Icc.mp (optPoolSize_mem_Icc f (n := n) d (by omega : 1 < n))).2; omega
  have haμ : a ≤ μ := le_hypergeomTestMean hdn.le hχ hf_mono
  have hμb : μ ≤ b := hypergeomTestMean_le hdn.le hχ hf_mono
  have hv_pos : 0 < v := hypergeomTestVar_optPoolSize_pos hd1 hdn hf_mono hf_mem hf_lt
  have hsum1 : ∑ k ∈ Finset.range (d + 1),
      (TauCeti.Probability.hypergeometricWeight n d χ k).toReal = 1 := by
    have := le_antisymm (hypergeomTestMean_le (f := fun _ ↦ 1) hdn.le hχ monotone_const)
      (le_hypergeomTestMean (f := fun _ ↦ 1) hdn.le hχ monotone_const)
    simpa [hypergeomTestMean_def] using this
  have hbd : v ≤ (μ - a) * (b - μ) := by
    rw [show v = (∑ k ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ k).toReal * (f k) ^ 2) - μ ^ 2 from
      hypergeomTestVar_eq_sum_sq_sub hdn.le hχ]
    have hpt : ∑ k ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ k).toReal * (f k) ^ 2 ≤
        ∑ k ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ k).toReal * ((a + b) * f k - a * b) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (by have h1 : a ≤ f k := hf_mono (Nat.zero_le k)
            have h2 : f k ≤ b := hf_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            nlinarith) ENNReal.toReal_nonneg
    have hrhs : ∑ k ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ k).toReal * ((a + b) * f k - a * b) =
        (a + b) * μ - a * b := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul,
        show ∀ k, (TauCeti.Probability.hypergeometricWeight n d χ k).toReal * ((a + b) * f k) =
          (a + b) * ((TauCeti.Probability.hypergeometricWeight n d χ k).toReal * f k) from
          fun _ ↦ by ring, ← Finset.mul_sum, ← hypergeomTestMean_def]
      rfl
    linarith
  have h1 : b * (μ - a) ≤ (b - a) * μ := by nlinarith [(hf_mem 0).1]
  have h2 : (1 - a) * (b - μ) ≤ (b - a) * (1 - μ) := by nlinarith [(hf_mem d).2]
  have hb_pos : 0 < b := lt_of_le_of_lt (hf_mem 0).1 hf_lt
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (lt_of_lt_of_le hf_lt (hf_mem d).2)
  have hmul_bd : b * (1 - a) * v ≤ (b - a) ^ 2 * (μ * (1 - μ)) := by
    have hprod := mul_le_mul h1 h2 (mul_nonneg h1a_pos.le (sub_nonneg.mpr hμb))
      (mul_nonneg (sub_nonneg.mpr hf_lt.le) (le_trans (hf_mem 0).1 haμ))
    have hvb := mul_le_mul_of_nonneg_left hbd (mul_nonneg hb_pos.le h1a_pos.le)
    linarith
  have hconc_lb : b * (1 - a) ≤ (b - a) ^ 2 * concentrationParam f n d := by
    rw [concentrationParam_eq_optPoolSize, mul_div_assoc', le_div_iff₀ hv_pos]; linarith
  have hpmin_le := minTestSensitivity_le_min hd1 hf_mono (optDesignProb_mem_Ioo f d)
  have hpmin_2 : minTestSensitivity f d (optDesignProb f d) ≤ 2 * (b * (1 - a)) := by
    rcases le_or_gt (1 / 2 : ℝ) b with hb2 | hb2
    · have := hpmin_le.trans (min_le_right _ _); nlinarith
    · have := hpmin_le.trans (min_le_left _ _); nlinarith [hf_lt]
  have hden_pos : 0 < (b - a) ^ 2 * concentrationParam f n d :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hf_lt))
      (lt_of_lt_of_le zero_lt_one (one_le_concentrationParam hd1 hdn hf_mono hf_mem hf_lt))
  rw [div_le_iff₀ hden_pos]; linarith

/-- Unconditional upper bound `P_min(q*) H(f) / h(f) ≤ 32 (log₂ log₂ d + 2)² d` for `2 ≤ d < n`
via the Bhatia–Davis variance inequality and `lem:sensi:para:bound`. -/
theorem minTestSensitivity_mul_sensitivityParam_div_concentrationParam_le {f : ℕ → ℝ} {n d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d < n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) :
    minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d /
      concentrationParam f n d ≤
      32 * (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hconc_pos : 0 < concentrationParam f n d :=
    lt_of_lt_of_le zero_lt_one (one_le_concentrationParam hd1 hdn hf_mono hf_mem hf_lt)
  have hpmin_pos := minTestSensitivity_pos hd1 hf_mono hf_mem hf_lt (optDesignProb_mem_Ioo f d)
  have hH := (sensitivityParam_bound hd2 hf_mono hf_lt).2
  have h2 :=
    minTestSensitivity_div_sq_gap_mul_concentrationParam_le_two hd1 hdn hf_mono hf_mem hf_lt
  have hstep1 : minTestSensitivity f d (optDesignProb f d) * sensitivityParam f d /
      concentrationParam f n d ≤
      16 * (minTestSensitivity f d (optDesignProb f d) /
        ((f d - f 0) ^ 2 * concentrationParam f n d)) *
        (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH hpmin_pos.le) hconc_pos.le).trans_eq
      (by field_simp [hconc_pos.ne', (sub_pos.mpr hf_lt).ne'])
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16))
      (sq_nonneg (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2))) (Nat.cast_nonneg d)
  linarith

private def convLB (f : ℕ → ℝ) (n d : ℕ) (ε : ℝ) : ℝ :=
  (1 / Real.logb 2 (Real.exp 1)) * concentrationParam f n d *
    ((1 - ε) * Real.logb 2 (n.choose d) - 1)

private lemma thm_match_sparse_core {F : ℕ → ℕ → ℝ} {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hF_mono : ∀ d, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) (hF_lt : ∀ d, 1 ≤ d → F d 0 < F d d) :
    ∃ (C C' : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < C' ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        0 < convLB (F d) n d ε ∧
        (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
          C * (minTestSensitivity (F d) d (optDesignProb (F d) d) /
            (hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
              (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d)))) *
            convLB (F d) n d ε ∧
        (2 ≤ d →
          (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
            C' * (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) *
              convLB (F d) n d ε) ∧
        (d = 1 →
          (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
            C' * convLB (F d) n d ε) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2; have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hprod_pos : 0 < (1 - ε) * (1 - θ) := mul_pos h1ε h1θ
  let B : ℝ := (2 : ℝ) ^ (2 / ((1 - ε) * (1 - θ)))
  have hloge : 0 < Real.logb 2 (Real.exp 1) := by
    simp only [Real.logb, Real.log_exp]; exact div_pos zero_lt_one (Real.log_pos (by norm_num))
  let C1 : ℝ := (1 / Real.logb 2 (Real.exp 1)) * ((1 / 2) * (1 - ε) * (1 - θ))
  have hlog2ε_nn : 0 ≤ Real.logb 2 (2 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε.1).mpr (by linarith [hε.2]))
  let C2 : ℝ := 132357984 * (Real.logb 2 (2 / ε) + 1)
  let C3 : ℝ := 24065088 * (Real.logb 2 (2 / ε) + 1)
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  refine ⟨C2 / C1, C3 / C1, max 4 (Nat.ceil B + 1), div_pos (by dsimp [C2]; positivity) hC1_pos,
    div_pos (by dsimp [C3]; positivity) hC1_pos, fun n hn ↦ ?_⟩
  intro d hd1
  set T_conv := convLB (F d) n d ε
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn_pos.le θ)
  have hdn : d < n := Nat.cast_lt.mp
    (hd_le_rpow.trans_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hθ.2))
  have hlogn_ge1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlogB : 2 / ((1 - ε) * (1 - θ)) ≤ Real.logb 2 n := by
    have hB_le_n : B ≤ (n : ℝ) := by
      have : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil B]
    exact (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) hB_le_n)
  have hlogn_large : 2 ≤ (1 - ε) * (1 - θ) * Real.logb 2 n := by
    have := mul_le_mul_of_nonneg_left hlogB hprod_pos.le
    rwa [mul_div_cancel₀ _ hprod_pos.ne'] at this
  have hch_ge : (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤ Real.logb 2 (n.choose d) := by
    calc (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))
        = Real.logb 2 (((n : ℝ) / (d : ℝ)) ^ d) := (Real.logb_pow 2 ((n : ℝ) / (d : ℝ)) d).symm
      _ ≤ Real.logb 2 (n.choose d) := by
          refine Real.logb_le_logb_of_le (by norm_num) (pow_pos (div_pos hn_pos hd_pos) d) ?_
          have hprod : ∏ _i ∈ Finset.range d, ((n : ℝ) / (d : ℝ)) ≤
              ∏ i ∈ Finset.range d, (((n - i : ℕ) : ℝ) / ((d - i : ℕ) : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
            have hid : i < d := Finset.mem_range.mp hi
            have hdi_pos : (0 : ℝ) < ((d - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [div_le_div_iff₀ hd_pos hdi_pos, Nat.cast_sub (by omega : i ≤ n),
              Nat.cast_sub (by omega : i ≤ d)]
            have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn.le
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
  have hlog_div : (1 - θ) * Real.logb 2 n ≤ Real.logb 2 ((n : ℝ) / (d : ℝ)) := by
    rw [Real.logb_div hn_pos.ne' hd_pos.ne']
    have hlogd_le : Real.logb 2 (d : ℝ) ≤ θ * Real.logb 2 n :=
      (Real.logb_le_logb_of_le (by norm_num) hd_pos hd_le_rpow).trans_eq
        (Real.logb_rpow_eq_mul_logb_of_pos hn_pos)
    linarith
  have hlb_log : (1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n ≤
      (1 - ε) * Real.logb 2 (n.choose d) - 1 := by
    have h1 : (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n ≤
        (1 - ε) * Real.logb 2 (n.choose d) := by
      calc (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n
          = (1 - ε) * ((d : ℝ) * ((1 - θ) * Real.logb 2 n)) := by ring
        _ ≤ (1 - ε) * ((d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div hd_pos.le) h1ε.le
        _ ≤ (1 - ε) * Real.logb 2 (n.choose d) := mul_le_mul_of_nonneg_left hch_ge h1ε.le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd_ge1 (by positivity : 0 ≤ (1 / 2) * (1 - ε) * (1 - θ)))
      (by linarith : 0 ≤ Real.logb 2 n)
    linarith [show (1 / 2) * (1 - ε) * (1 - θ) * 1 * Real.logb 2 n =
      (1 / 2) * (1 - ε) * (1 - θ) * Real.logb 2 n by ring]
  have hub_log : Real.logb 2 (2 * (n : ℝ) / ε) ≤ (Real.logb 2 (2 / ε) + 1) * Real.logb 2 n := by
    rw [show 2 * (n : ℝ) / ε = (2 / ε) * (n : ℝ) by ring,
      Real.logb_mul (div_ne_zero (by norm_num) hε.1.ne') hn_pos.ne']; nlinarith
  have hconc_ge1 := one_le_concentrationParam hd1 hdn (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1)
  have hTconv_lb : C1 * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤ T_conv := by
    dsimp [T_conv, C1]
    calc (1 / Real.logb 2 (Real.exp 1)) * ((1 / 2) * (1 - ε) * (1 - θ)) *
            concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n
        = ((1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d) *
            ((1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n) := by ring
      _ ≤ ((1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d) *
            ((1 - ε) * Real.logb 2 (n.choose d) - 1) :=
          mul_le_mul_of_nonneg_left hlb_log (by positivity)
  have hTconv_pos : 0 < T_conv := lt_of_lt_of_le (by positivity) hTconv_lb
  have hceil_le : (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
      752034 * (minTestSensitivity (F d) d (optDesignProb (F d) d) * sensitivityParam (F d) d) *
        (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) := by
    have hΓ1 := one_le_reqTests (n := n) hd1 (by omega) (hF_mono d hd1) (hF_mem d · hd1)
      (hF_lt d hd1) hε (optDesignProb_mem_Ioo (F d) d)
    have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ reqTests (F d) n d ε
      (optDesignProb (F d) d))).le
    have hΓ := reqTests_optDesignProb_le (n := n) hd1 (by omega) (hF_mono d hd1) (hF_mem d · hd1)
      (hF_lt d hd1) hε
    linarith
  have hscale : concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) ≤
      ((Real.logb 2 (2 / ε) + 1) / C1) * T_conv := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC1_pos]
    calc concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) * C1
        ≤ concentrationParam (F d) n d * (d : ℝ) * ((Real.logb 2 (2 / ε) + 1) * Real.logb 2 n) *
            C1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hub_log (by positivity)) hC1_pos.le
      _ = (Real.logb 2 (2 / ε) + 1) *
            (C1 * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n) := by ring
      _ ≤ (Real.logb 2 (2 / ε) + 1) * T_conv :=
          mul_le_mul_of_nonneg_left hTconv_lb (by positivity)
  have hlog2n_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num)
    ((one_le_div hε.1).mpr (by linarith [hε.2]))
  have hp_pos := minTestSensitivity_pos hd1 (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1)
    (optDesignProb_mem_Ioo (F d) d)
  refine ⟨hTconv_pos, ?_, fun hd2 ↦ ?_, fun hd_eq1 ↦ ?_⟩
  · have hH := sensitivityParam_le_div_var hd1 hdn (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1)
    have hmean := hypergeomTestMean_optPoolSize_mem_Ioo hd1 hdn (hF_mono d hd1)
      (hF_mem d · hd1) (hF_lt d hd1)
    have hvar_pos := hypergeomTestVar_optPoolSize_pos hd1 hdn (hF_mono d hd1)
      (hF_mem d · hd1) (hF_lt d hd1)
    have hm_ne : hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
        (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d)) ≠ 0 :=
      (mul_pos hmean.1 (sub_pos.mpr hmean.2)).ne'
    have hH' : sensitivityParam (F d) d ≤ 176 * concentrationParam (F d) n d /
        (hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
          (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d))) := by
      refine hH.trans_eq ?_; rw [concentrationParam_eq_optPoolSize]
      field_simp [hvar_pos.ne', hm_ne]; exact (div_self hm_ne).symm
    have h1 := hceil_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH' hp_pos.le)
        (by norm_num : (0 : ℝ) ≤ 752034)) hd_pos.le) hlog2n_nn)
    have h2 := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ 132357984 * (minTestSensitivity (F d) d (optDesignProb (F d) d) /
        (hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
          (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d)))) by
        exact mul_nonneg (by norm_num) (div_nonneg hp_pos.le
          (mul_nonneg hmean.1.le (sub_nonneg.mpr hmean.2.le))))
    exact h1.trans ((by ring_nf : _ = _).trans_le (h2.trans_eq (by dsimp [C2]; ring)))
  · have hbd := minTestSensitivity_mul_sensitivityParam_div_concentrationParam_le hd2 hdn
      (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1)
    have hbd' : minTestSensitivity (F d) d (optDesignProb (F d) d) * sensitivityParam (F d) d ≤
        32 * (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) *
          concentrationParam (F d) n d := (div_le_iff₀ (by linarith)).mp hbd
    have h1 := hceil_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbd' (by norm_num : (0 : ℝ) ≤ 752034)) hd_pos.le) hlog2n_nn)
    have h2 := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ 24065088 * (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) by positivity)
    exact h1.trans ((by ring_nf : _ = _).trans_le (h2.trans_eq (by dsimp [C3]; ring)))
  · have h2 := minTestSensitivity_div_sq_gap_mul_concentrationParam_le_two hd1 hdn
      (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1)
    have hH1 : sensitivityParam (F d) d = 1 / (F d d - F d 0) ^ 2 := by
      rw [hd_eq1]; exact sensitivityParam_one (hd_eq1 ▸ hF_lt d hd1)
    have hprod_le : minTestSensitivity (F d) d (optDesignProb (F d) d) * sensitivityParam (F d) d ≤
        32 * concentrationParam (F d) n d := by
      have hden_pos : 0 < (F d d - F d 0) ^ 2 * concentrationParam (F d) n d :=
        mul_pos (sq_pos_of_pos (sub_pos.mpr (hF_lt d hd1))) (by linarith)
      rw [div_le_iff₀ hden_pos] at h2
      rw [hH1, mul_one_div, div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr (hF_lt d hd1)))]; linarith
    have h1 := hceil_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 752034)) hd_pos.le) hlog2n_nn)
    have h2' := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 24065088)
    exact h1.trans ((by ring_nf : _ = _).trans_le (h2'.trans_eq (by dsimp [C3]; ring)))

/-- **Theorem `thm:match` (`main_results.tex:202-204`, `match.tex:146-159`, sparse-regime form)**:
for `d = ⌊n^θ⌋` with `θ ∈ [0, 1)` and `ε ∈ (0, 1)`, for all sufficiently large `n` with `1 ≤ d`,
the achievability upper bound `⌈Γ(q*)⌉` is within a `C · (P_min(q*) / (μ(χ*)(1 - μ(χ*))))`
multiplicative factor of the converse lower bound `T_conv`, and in particular within a
`O(d^{1 + o(1)})` factor (`C' · (log₂ log₂ d + 2)² · d` for `2 ≤ d`) of `T_conv`. -/
theorem thm_match_sparse {F : ℕ → ℕ → ℝ} {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hF_mono : ∀ d, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) (hF_lt : ∀ d, 1 ≤ d → F d 0 < F d d) :
    ∃ (C C' : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < C' ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        let T_conv := (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d *
          ((1 - ε) * Real.logb 2 (n.choose d) - 1)
        0 < T_conv ∧
        (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
          C * (minTestSensitivity (F d) d (optDesignProb (F d) d) /
            (hypergeomTestMean (F d) n d (optPoolSize (F d) n d) *
              (1 - hypergeomTestMean (F d) n d (optPoolSize (F d) n d)))) * T_conv ∧
        (2 ≤ d →
          (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
            C' * (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 * (d : ℝ) * T_conv) := by
  obtain ⟨C, C', N₀, hC, hC', h⟩ := thm_match_sparse_core hθ hε hF_mono hF_mem hF_lt
  exact ⟨C, C', N₀, hC, hC', fun n hn hd ↦ let ⟨h1, h2, h3, _⟩ := h n hn hd; ⟨h1, h2, h3⟩⟩

/-- **Theorem `thm:match` (`main_results.tex:202-204`, `O(d^{1+δ})` form)**: for every `δ > 0`,
in the sparse regime `d = ⌊n^θ⌋` (`θ ∈ [0, 1)`), the achievability test count is at most a
`C_δ · d^{1 + δ}` factor larger than the converse lower bound `T_conv`. -/
theorem thm_match_sparse_rpow {F : ℕ → ℕ → ℝ} {θ ε δ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hF_mono : ∀ d, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) (hF_lt : ∀ d, 1 ≤ d → F d 0 < F d d) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        let T_conv := (1 / Real.logb 2 (Real.exp 1)) * concentrationParam (F d) n d *
          ((1 - ε) * Real.logb 2 (n.choose d) - 1)
        0 < T_conv ∧
        (Nat.ceil (reqTests (F d) n d ε (optDesignProb (F d) d)) : ℝ) ≤
          C * (d : ℝ) ^ (1 + δ) * T_conv := by
  obtain ⟨_, C', N₀, _, hC', h⟩ := thm_match_sparse_core hθ hε hF_mono hF_mem hF_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x : ℝ := 2 / (δ * (Real.log 2) ^ 2)
  have hx_pos : 0 < x := by positivity
  let K : ℝ := (x + 2) ^ 2
  have hK_ge1 : 1 ≤ K := by dsimp [K]; nlinarith
  refine ⟨C' * K, N₀, mul_pos hC' (by linarith), fun n hn hd1 ↦ ?_⟩
  obtain ⟨hTpos, _, hge2, heq1⟩ := h n hn hd1
  dsimp only [convLB] at hTpos hge2 heq1
  refine ⟨hTpos, ?_⟩
  by_cases hd2 : 2 ≤ Nat.floor ((n : ℝ) ^ θ)
  · set d := Nat.floor ((n : ℝ) ^ θ)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hlogd1 : 1 ≤ Real.logb 2 (d : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd_ge2
    have hlog_rpow : Real.log (d : ℝ) ≤ (2 / δ) * (d : ℝ) ^ (δ / 2) := by
      have hr : Real.log ((d : ℝ) ^ (δ / 2)) ≤ (d : ℝ) ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos _)).trans (by linarith)
      rw [Real.log_rpow hd_pos] at hr; rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    have hll : Real.logb 2 (Real.logb 2 (d : ℝ)) + 2 ≤ (x + 2) * (d : ℝ) ^ (δ / 2) := by
      have hu : Real.logb 2 (Real.logb 2 (d : ℝ)) ≤ Real.logb 2 (d : ℝ) / Real.log 2 := by
        rw [Real.logb]; exact div_le_div_of_nonneg_right
          ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) hlog2_pos.le
      have hv : Real.logb 2 (d : ℝ) / Real.log 2 ≤ x * (d : ℝ) ^ (δ / 2) := by
        dsimp [x]; rw [Real.logb, div_div, ← sq]
        exact (div_le_div_of_nonneg_right hlog_rpow (sq_nonneg _)).trans_eq (by ring)
      have h1_le_rpow : (1 : ℝ) ≤ (d : ℝ) ^ (δ / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      nlinarith
    have hsq : (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2 ≤ K * (d : ℝ) ^ δ := by
      have hpow : ((d : ℝ) ^ (δ / 2)) ^ 2 = (d : ℝ) ^ δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hnn : 0 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)) + 2 := by
        have := Real.logb_nonneg (b := 2) (by norm_num) hlogd1; linarith
      calc (Real.logb 2 (Real.logb 2 (d : ℝ)) + 2) ^ 2
          ≤ ((x + 2) * (d : ℝ) ^ (δ / 2)) ^ 2 :=
              pow_le_pow_left₀ hnn hll 2
        _ = K * (d : ℝ) ^ δ := by rw [mul_pow, hpow]
    have hpow1 : (d : ℝ) ^ δ * (d : ℝ) = (d : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hC'.le) hd_pos.le) hTpos.le
    exact (hge2 hd2).trans (hstep.trans_eq (by rw [← hpow1]; ring))
  · have hd_eq1 : Nat.floor ((n : ℝ) ^ θ) = 1 := by omega
    have hrpow1 : ((Nat.floor ((n : ℝ) ^ θ) : ℕ) : ℝ) ^ (1 + δ) = 1 := by
      rw [hd_eq1]; simp
    rw [hrpow1, mul_one]
    exact (heq1 hd_eq1).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC'.le hK_ge1) hTpos.le)

end Papers.arxiv_2102_10256
