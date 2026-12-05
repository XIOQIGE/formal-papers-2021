/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "On the power of
   standard information for tractability for $L_2$-approximation in the average case setting",
   arXiv:2101.05200v1, https://arxiv.org/abs/2101.05200, DOI:
   https://doi.org/10.1016/j.jco.2021.101618. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05200.SpectralComplexity
public import Papers.arxiv_2101_05200.WeightedLeastSquares

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Minimal Error Comparisons, Information Complexity Bounds, and Exponential Convergence

This module establishes the average-case error and information complexity comparisons between
standard function evaluations (`InfoClass.std`) and arbitrary continuous linear information
(`InfoClass.all`), together with the improved exponential error decay rate under geometric
covariance eigenvalue decay, following Lu and Wang, *On the power of standard information for
tractability for `L_2`-approximation in the average case setting* (`arXiv:2101.05200`), under
standard Lean axioms:

1. **Minimal average-case error comparison**: for `δ ∈ (0, 1)`, `1 ≤ n`, and
   `m = ⌊n / (48 (√2 ln(2n) - ln δ))⌋₊`, `avgMinError .std n` is bounded by
   `√(1 + 4m / n) (1 / √(1 - δ)) avgMinError .all m`, specializing at `δ = 2 ^ (-√2)` to factor
   `4` for `m = ⌊n / (48 √2 ln(4n))⌋₊`.
2. **Unconditional `.std` convergence and lower complexity bound**: for `1 ≤ d`,
   `avgMinError .std n → 0` as `n → ∞`, every positive relative or absolute error threshold is
   attained at finite sample size, and `infoComplexity crit .all ε ≤ infoComplexity crit .std ε`.
3. **Oversampling scale and information complexity upper bounds**: explicit logarithmic and
   fractional-power bounds comparing `infoComplexity crit .std ε` against
   `infoComplexity crit .all (ε / 4)` and `infoComplexity crit .all (ε / oversamplingScale δ)`
   with problem-independent constants, together with `oversamplingScale δ → 1` as `δ → 0⁺`.
4. **Sub-exponential standard-information convergence under geometric eigenvalue decay**: when
   `√(covEigenvalue k) ≤ A q ^ (k + 1) avgMinError .all 0`, `avgMinError .std n` decays as
   `O((q ^ (1 / (48 √2))) ^ (n / ln(4n)))`.

## Main declarations

- **Minimal error comparisons and unconditional `.std` convergence**:
  `Papers.«arxiv-2101.05200».avgMinError_std_le_avgMinError_all`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_dyadic_avgMinError_all`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_four_mul_avgMinError_all`,
  `Papers.«arxiv-2101.05200».tendsto_avgMinError_std_atTop_nhds_zero`,
  `Papers.«arxiv-2101.05200».nonempty_avgMinError_std_le_criValue`,
  `Papers.«arxiv-2101.05200».infoComplexity_all_le_std`.
- **Oversampling scale and information complexity comparisons**:
  `Papers.«arxiv-2101.05200».oversamplingScale`,
  `Papers.«arxiv-2101.05200».one_lt_oversamplingScale`,
  `Papers.«arxiv-2101.05200».oversamplingScale_pos`,
  `Papers.«arxiv-2101.05200».monotoneOn_oversamplingScale`,
  `Papers.«arxiv-2101.05200».tendsto_oversamplingScale_nhdsWithin_zero`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_oversamplingScale_mul_avgMinError_all`,
  `Papers.«arxiv-2101.05200».infoComplexity_std_le_log_bound_four`,
  `Papers.«arxiv-2101.05200».exists_infoComplexity_std_le_rpow_four`,
  `Papers.«arxiv-2101.05200».infoComplexity_std_le_log_bound_oversamplingScale`,
  `Papers.«arxiv-2101.05200».exists_infoComplexity_std_le_rpow_oversamplingScale`.
- **Exponential convergence under geometric eigenvalue decay**:
  `Papers.«arxiv-2101.05200».avgMinError_all_le_of_sqrt_covEigenvalue_le`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_of_sqrt_covEigenvalue_le`.

## Source correspondence

`main.tex` (Sections 2, 3, and 5):

- Subsection 2.1, `\label{2.4-1}` (lines 445–450):
  `Papers.«arxiv-2101.05200».tendsto_avgMinError_std_atTop_nhds_zero`,
  `Papers.«arxiv-2101.05200».nonempty_avgMinError_std_le_criValue`,
  `Papers.«arxiv-2101.05200».infoComplexity_all_le_std`.
- Subsection 2.3 & Section 3, Theorem 2.1, `\label{2.12}`, `\label{4.1}`, `\label{4.01}`
  (lines 606–613, 919–1026, 1045–1057):
  `Papers.«arxiv-2101.05200».avgMinError_std_le_avgMinError_all`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_dyadic_avgMinError_all`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_four_mul_avgMinError_all`.
- Subsection 2.3 & Section 3, Theorem 2.2, `\label{2.17}`, `\label{2.18}`, `\label{2.14}`,
  `\label{4.4-1}` (lines 621–636, 1058–1141):
  `Papers.«arxiv-2101.05200».oversamplingScale`,
  `Papers.«arxiv-2101.05200».one_lt_oversamplingScale`,
  `Papers.«arxiv-2101.05200».oversamplingScale_pos`,
  `Papers.«arxiv-2101.05200».monotoneOn_oversamplingScale`,
  `Papers.«arxiv-2101.05200».tendsto_oversamplingScale_nhdsWithin_zero`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_oversamplingScale_mul_avgMinError_all`,
  `Papers.«arxiv-2101.05200».infoComplexity_std_le_log_bound_four`,
  `Papers.«arxiv-2101.05200».exists_infoComplexity_std_le_rpow_four`,
  `Papers.«arxiv-2101.05200».infoComplexity_std_le_log_bound_oversamplingScale`,
  `Papers.«arxiv-2101.05200».exists_infoComplexity_std_le_rpow_oversamplingScale`.
- Section 5, Theorem 5.1, `\label{5.01}`, `\label{5.03}`, `\label{5.04}`, `\label{5.05}`
  (lines 1425–1477):
  `Papers.«arxiv-2101.05200».avgMinError_all_le_of_sqrt_covEigenvalue_le`,
  `Papers.«arxiv-2101.05200».avgMinError_std_le_of_sqrt_covEigenvalue_le`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Real-Analytic and Discrete Oversampling Helpers -/

section AnalyticAndDiscreteHelpers

private lemma one_le_sqrt_two : (1 : ℝ) ≤ √2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at h
  exact h

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp 1)

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  linarith [log_two_le_one]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h1 : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma three_le_log_48 : (3 : ℝ) ≤ Real.log 48 := by
  have hexp3 : Real.exp 3 ≤ 48 := by
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by simp [← Real.exp_nat_mul]
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 3).trans (by norm_num)
  exact (Real.log_exp 3).symm.trans_le (Real.log_le_log (Real.exp_pos 3) hexp3)

private lemma log_le_quarter_self_of_nine_le {x : ℝ} (hx : 9 ≤ x) : Real.log x ≤ x / 4 := by
  have hxpos : 0 < x := by linarith
  have hlog8 : Real.log 8 < 17 / 8 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hdiv : Real.log (x / 8) ≤ x / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hxpos.ne' (by norm_num)] at hdiv
  linarith

private lemma log_le_inv_mul_rpow {x ω : ℝ} (hx : 0 < x) (hω : 0 < ω) :
    Real.log x ≤ (1 / ω) * x ^ ω := by
  have hrpos : 0 < x ^ ω := Real.rpow_pos_of_pos hx ω
  have h1 : Real.log (x ^ ω) ≤ x ^ ω - 1 := Real.log_le_sub_one_of_pos hrpos
  rw [Real.log_rpow hx ω] at h1
  have hle : ω * Real.log x ≤ x ^ ω := by linarith
  exact (le_div_iff₀' hω).2 hle |>.trans_eq (one_div_mul_eq_div ω (x ^ ω)).symm

private noncomputable def oversampleDim (B : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / (48 * √2 * Real.log (2 * (n : ℝ)) + B)⌋₊

private lemma oversampleDim_denom_ge_24 {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    24 ≤ 48 * √2 * Real.log (2 * (n : ℝ)) + B := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hlog : Real.log 2 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hmul : 48 * (1 : ℝ) * (1 / 2) ≤ 48 * √2 * Real.log (2 * (n : ℝ)) := by
    have h1 : 48 * (1 : ℝ) ≤ 48 * √2 := by linarith [one_le_sqrt_two]
    exact mul_le_mul h1 (half_le_log_two.trans hlog) (by norm_num) (by positivity)
  linarith

private lemma oversampleDim_one {B : ℝ} (hB : 0 ≤ B) : oversampleDim B 1 = 0 := by
  rw [oversampleDim, Nat.floor_eq_zero]
  have hden := oversampleDim_denom_ge_24 hB le_rfl
  rw [Nat.cast_one] at hden ⊢
  rw [div_lt_one (by linarith)]
  linarith

private lemma oversampleDim_succ_le {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    oversampleDim B (n + 1) ≤ oversampleDim B n + 1 := by
  set D_n : ℝ := 48 * √2 * Real.log (2 * (n : ℝ)) + B
  set D_succ : ℝ := 48 * √2 * Real.log (2 * ((n + 1 : ℕ) : ℝ)) + B
  have hDn : 24 ≤ D_n := oversampleDim_denom_ge_24 hB hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD_le : D_n ≤ D_succ := by
    dsimp only [D_n, D_succ]
    have hlog : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hmul : 48 * √2 * Real.log (2 * (n : ℝ)) ≤
        48 * √2 * Real.log (2 * ((n + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have hquot_le : ((n + 1 : ℕ) : ℝ) / D_succ ≤ (n : ℝ) / D_n + 1 := by
    have h1 : ((n + 1 : ℕ) : ℝ) / D_succ ≤ ((n + 1 : ℕ) : ℝ) / D_n :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hD_le
    have h2 : ((n + 1 : ℕ) : ℝ) / D_n = (n : ℝ) / D_n + 1 / D_n := by
      push_cast
      exact add_div (n : ℝ) 1 D_n
    have h3 : 1 / D_n ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have hlt : ((n + 1 : ℕ) : ℝ) / D_succ < ((oversampleDim B n + 2 : ℕ) : ℝ) := by
    have hfl : (n : ℝ) / D_n < (oversampleDim B n : ℝ) + 1 := Nat.lt_floor_add_one _
    calc ((n + 1 : ℕ) : ℝ) / D_succ
        ≤ (n : ℝ) / D_n + 1 := hquot_le
      _ < ((oversampleDim B n + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hfloor_lt : oversampleDim B (n + 1) < oversampleDim B n + 2 :=
    (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) (by linarith))).2 hlt
  omega

private lemma tendsto_oversampleDim_atTop {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (oversampleDim B) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  set M : ℝ := 192 + B
  have hM_pos : 0 < M := by positivity
  refine ⟨max 1 ⌈((K : ℝ) * M) ^ 2⌉₊, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈((K : ℝ) * M) ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hn_real : ((K : ℝ) * M) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
  have hsqrt_ge : (K : ℝ) * M ≤ √(n : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).2 hn_real
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_one : 1 ≤ √(n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hn1)
  set D_n : ℝ := 48 * √2 * Real.log (2 * (n : ℝ)) + B
  have hDn_pos : 0 < D_n := by linarith [oversampleDim_denom_ge_24 hB hn1]
  have hDn_le : D_n ≤ M * √(n : ℝ) := by
    have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * √2 * √(n : ℝ) := by
      calc Real.log (2 * (n : ℝ)) ≤ 2 * √(2 * (n : ℝ)) :=
            log_le_two_mul_sqrt (by positivity)
        _ = 2 * √2 * √(n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
    have hmul : 48 * √2 * Real.log (2 * (n : ℝ)) ≤ 192 * √(n : ℝ) := by
      calc 48 * √2 * Real.log (2 * (n : ℝ))
          ≤ 48 * √2 * (2 * √2 * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 96 * (√2 * √2) * √(n : ℝ) := by ring
        _ = 192 * √(n : ℝ) := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    have hB_le : B ≤ B * √(n : ℝ) := le_mul_of_one_le_right hB hsqrt_one
    dsimp only [D_n, M]
    linarith
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hDn_pos]
  calc (K : ℝ) * D_n ≤ (K : ℝ) * (M * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hDn_le (Nat.cast_nonneg K)
    _ = ((K : ℝ) * M) * √(n : ℝ) := by ring
    _ ≤ √(n : ℝ) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)

private lemma exists_oversampleDim_eq {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ oversampleDim B n = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, le_rfl, oversampleDim_one hB⟩
  · set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ k ≤ oversampleDim B n}
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 (tendsto_oversampleDim_atTop hB)) k
    have hSne : S.Nonempty := ⟨max 1 N, le_max_left 1 N, hN (max 1 N) (le_max_right 1 N)⟩
    let n := sInf S
    have hn_mem : 1 ≤ n ∧ k ≤ oversampleDim B n := Nat.sInf_mem hSne
    have hn_ne_one : n ≠ 1 := by
      intro h1
      have h0 : k ≤ oversampleDim B 1 := h1 ▸ hn_mem.2
      rw [oversampleDim_one hB] at h0
      omega
    have hn2 : 2 ≤ n := by omega
    let p := n - 1
    have hp1 : 1 ≤ p := by omega
    have hnp : n = p + 1 := by omega
    have hp_not_mem : ¬ k ≤ oversampleDim B p := by
      intro hkp
      have hle : n ≤ p := Nat.sInf_le ⟨hp1, hkp⟩
      omega
    have hstep : oversampleDim B n ≤ oversampleDim B p + 1 := by
      rw [hnp]
      exact oversampleDim_succ_le hB hp1
    exact ⟨n, hn_mem.1, by omega⟩

private lemma dyadic_denom_eq_oversampleDim_denom {n : ℕ} (hn : 1 ≤ n) :
    48 * √2 * Real.log (4 * (n : ℝ)) =
      48 * √2 * Real.log (2 * (n : ℝ)) + 48 * √2 * Real.log 2 := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h4 : (4 : ℝ) * (n : ℝ) = 2 * (2 * (n : ℝ)) := by ring
  rw [h4, Real.log_mul two_ne_zero (by positivity)]
  ring

end AnalyticAndDiscreteHelpers

/-! ### 2. Minimal Average-Case Error Comparisons and Unconditional `.std` Convergence -/

section MinimalErrorComparisons

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Comparison between the `n`-th minimal average-case error for standard information and the
`m`-th minimal average-case error for arbitrary linear information when `1 ≤ d`, `1 ≤ n`,
`δ ∈ (0, 1)`, and `m = ⌊n / (48 (√2 ln(2n) - ln δ))⌋₊`. -/
theorem avgMinError_std_le_avgMinError_all [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_eq : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊) :
    avgMinError D ρ APP μ .std n ≤
      √(1 + 4 * (m : ℝ) / (n : ℝ)) * (1 / √(1 - δ)) * avgMinError D ρ APP μ .all m := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ.2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hstd_le : avgMinError D ρ APP μ .std n ≤ avgMinError D ρ APP μ .all 0 :=
      (avgMinError_le_initialError D ρ APP μ .std n).trans_eq
        (avgMinError_all_zero D ρ APP μ).symm
    have hsqrt_le_one : √(1 - δ) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hδ.1])
    have hone_le_inv : 1 ≤ 1 / √(1 - δ) :=
      (one_le_div (Real.sqrt_pos.2 h1δ_pos)).2 hsqrt_le_one
    have hfactor : 1 ≤ √(1 + 4 * ((0 : ℕ) : ℝ) / (n : ℝ)) * (1 / √(1 - δ)) := by
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Real.sqrt_one, one_mul]
      exact hone_le_inv
    calc avgMinError D ρ APP μ .std n
        ≤ 1 * avgMinError D ρ APP μ .all 0 := by linarith
      _ ≤ √(1 + 4 * ((0 : ℕ) : ℝ) / (n : ℝ)) * (1 / √(1 - δ)) *
            avgMinError D ρ APP μ .all 0 :=
          mul_le_mul_of_nonneg_right hfactor (avgMinError_nonneg D ρ APP μ .all 0)
  · obtain ⟨X, -, hX_int⟩ := exists_wls_nodes_integral_le APP μ
      (orthonormal_covEigenvec D ρ APP μ hd) hn hδ hm_eq hm
    have hsq_le :
        (avgMinError D ρ APP μ .std n) ^ 2 ≤
          (1 + 4 * (m : ℝ) / (n : ℝ)) * (1 / (1 - δ)) *
            (avgMinError D ρ APP μ .all m) ^ 2 := by
      refine (avgMinError_std_sq_le_integral_wlsEstimator D ρ APP μ
        (covEigenvec D ρ APP μ hd) m n X).trans (hX_int.trans_eq ?_)
      simp_rw [← optimalLinearAlgo_def D ρ APP μ hd m]
      rw [integral_norm_app_sub_optimalLinearAlgo_sq D ρ APP μ hd m,
        ← avgMinError_all_sq_eq_tsum_covEigenvalue D ρ APP μ hd m]
    have hC_nonneg : 0 ≤ 1 + 4 * (m : ℝ) / (n : ℝ) := by positivity
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (avgMinError_nonneg D ρ APP μ .std n),
      Real.sqrt_mul (mul_nonneg hC_nonneg (by positivity)),
      Real.sqrt_mul hC_nonneg, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (avgMinError_nonneg D ρ APP μ .all m)] at hsqrt
    exact hsqrt

/-- Specialization of the minimal average-case error comparison to `δ = 2 ^ (-√2)`, yielding
`m = ⌊n / (48 √2 ln(4n))⌋₊` and factor `√(1 + 4m / n) √(2 ^ √2 / (2 ^ √2 - 1))`. -/
theorem avgMinError_std_le_dyadic_avgMinError_all [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    {m n : ℕ} (hn : 1 ≤ n)
    (hm_eq : m = ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊) :
    avgMinError D ρ APP μ .std n ≤
      √(1 + 4 * (m : ℝ) / (n : ℝ)) * √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) *
        avgMinError D ρ APP μ .all m := by
  set δ : ℝ := (2 : ℝ) ^ (-√2)
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) (-√2)
  have hδ_lt_one : δ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hsqrt2_pos)
  have h2rpow_gt_one : 1 < (2 : ℝ) ^ √2 :=
    Real.one_lt_rpow (by norm_num) hsqrt2_pos
  have hden_eq :
      48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ) =
        48 * √2 * Real.log (4 * (n : ℝ)) := by
    have hlogδ : Real.log δ = -√2 * Real.log 2 := by
      dsimp only [δ]
      rw [Real.log_rpow (by norm_num)]
    rw [hlogδ, dyadic_denom_eq_oversampleDim_denom hn]
    ring
  have hm_δ : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊ := by
    rw [hden_eq, hm_eq]
  have hmain := avgMinError_std_le_avgMinError_all D ρ APP μ hd hn ⟨hδ_pos, hδ_lt_one⟩ hm_δ
  have hinv_eq : 1 / √(1 - δ) = √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) := by
    have hfrac : 1 / (1 - δ) = (2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1) := by
      dsimp only [δ]
      rw [Real.rpow_neg (by norm_num)]
      have hne1 : 1 - ((2 : ℝ) ^ √2)⁻¹ ≠ 0 := sub_ne_zero.2 (ne_of_gt
        (inv_lt_one_of_one_lt₀ h2rpow_gt_one))
      have hne2 : (2 : ℝ) ^ √2 - 1 ≠ 0 := sub_ne_zero.2 h2rpow_gt_one.ne'
      have hpos : (2 : ℝ) ^ √2 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) √2).ne'
      field_simp
    calc 1 / √(1 - δ) = √(1 / (1 - δ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ = √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) := by rw [hfrac]
  rwa [hinv_eq] at hmain

/-- Constant-factor minimal error bound: for `1 ≤ d`, `1 ≤ n`, and
`m = ⌊n / (48 √2 ln(4n))⌋₊`, `avgMinError D ρ APP μ .std n ≤ 4 * avgMinError D ρ APP μ .all m`. -/
theorem avgMinError_std_le_four_mul_avgMinError_all [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    {m n : ℕ} (hn : 1 ≤ n)
    (hm_eq : m = ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊) :
    avgMinError D ρ APP μ .std n ≤ 4 * avgMinError D ρ APP μ .all m := by
  have hdyadic := avgMinError_std_le_dyadic_avgMinError_all D ρ APP μ hd hn hm_eq
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden_ge : 24 ≤ 48 * √2 * Real.log (4 * (n : ℝ)) := by
    rw [dyadic_denom_eq_oversampleDim_denom hn]
    exact oversampleDim_denom_ge_24 (by positivity) hn
  have hm_le : (m : ℝ) ≤ (n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ))) := by
    rw [hm_eq]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (by linarith))
  have h4mn_le_one : 4 * (m : ℝ) / (n : ℝ) ≤ 1 := by
    have h1 : (m : ℝ) ≤ (n : ℝ) / 4 :=
      hm_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) (by linarith))
    rw [div_le_one hn_pos]
    linarith
  have hsqrt_left : √(1 + 4 * (m : ℝ) / (n : ℝ)) ≤ √2 :=
    Real.sqrt_le_sqrt (by linarith)
  have h2_le_rpow : (2 : ℝ) ≤ (2 : ℝ) ^ √2 := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ √2 := Real.rpow_le_rpow_of_exponent_le (by norm_num) one_le_sqrt_two
  have hfrac_le_two : (2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsqrt_right : √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) ≤ √2 :=
    Real.sqrt_le_sqrt hfrac_le_two
  have hprod_le_four :
      √(1 + 4 * (m : ℝ) / (n : ℝ)) * √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) ≤ 4 := by
    have hprod_le_two :
        √(1 + 4 * (m : ℝ) / (n : ℝ)) * √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1)) ≤ 2 := by
      calc √(1 + 4 * (m : ℝ) / (n : ℝ)) * √((2 : ℝ) ^ √2 / ((2 : ℝ) ^ √2 - 1))
          ≤ √2 * √2 := mul_le_mul hsqrt_left hsqrt_right (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  exact hdyadic.trans
    (mul_le_mul_of_nonneg_right hprod_le_four (avgMinError_nonneg D ρ APP μ .all m))

/-- For `1 ≤ d`, the minimal average-case error `avgMinError D ρ APP μ .std n` using standard
function evaluations converges to `0` as `n → ∞`. -/
theorem tendsto_avgMinError_std_atTop_nhds_zero [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    Tendsto (avgMinError D ρ APP μ .std) atTop (𝓝 0) := by
  let B : ℝ := 48 * √2 * Real.log 2
  have hB : 0 ≤ B := by positivity
  have hall_comp :
      Tendsto (fun n : ℕ ↦ 4 * avgMinError D ρ APP μ .all (oversampleDim B n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_avgMinError_all_atTop_nhds_zero D ρ APP μ hd).comp
        (tendsto_oversampleDim_atTop hB)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall_comp
    (Filter.Eventually.of_forall (avgMinError_nonneg D ρ APP μ .std)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm_eq : oversampleDim B n = ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊ := by
    dsimp only [oversampleDim, B]
    rw [← dyadic_denom_eq_oversampleDim_denom hn]
  exact avgMinError_std_le_four_mul_avgMinError_all D ρ APP μ hd hn hm_eq

/-- For `1 ≤ d`, every error criterion `crit`, and every positive accuracy `0 < ε`, there exists a
sample size `n : ℕ` achieving `avgMinError D ρ APP μ .std n ≤ ε * criValue D ρ APP μ crit`. -/
theorem nonempty_avgMinError_std_le_criValue [h : IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (crit : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | avgMinError D ρ APP μ .std n ≤ ε * criValue D ρ APP μ crit}.Nonempty := by
  have := h.toIsLinearFunctionSpace
  rcases eq_or_lt_of_le (criValue_nonneg D ρ APP μ crit) with h0 | hpos
  · cases crit with
    | abs => exfalso; rw [criValue_abs] at h0; norm_num at h0
    | nor =>
      refine ⟨0, ?_⟩
      rw [Set.mem_ofPred_eq, avgMinError_std_zero, ← criValue_nor, ← h0, mul_zero]
  · obtain ⟨n, hn⟩ := ((tendsto_avgMinError_std_atTop_nhds_zero D ρ APP μ hd).eventually
      (gt_mem_nhds (mul_pos hε hpos))).exists
    exact ⟨n, hn.le⟩

/-- For `1 ≤ d`, every error criterion `crit`, and every positive accuracy `0 < ε`, the
information complexity for arbitrary linear information is at most that for standard information.
-/
theorem infoComplexity_all_le_std [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (crit : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    infoComplexity D ρ APP μ crit .all ε ≤ infoComplexity D ρ APP μ crit .std ε :=
  infoComplexity_all_le_std_of_exists D ρ APP μ
    (nonempty_avgMinError_std_le_criValue D ρ APP μ hd crit hε)

end MinimalErrorComparisons

/-! ### 3. Oversampling Scale and Information Complexity Upper Bounds -/

section OversamplingAndComplexityBounds

/-- Oversampling error-inflation factor `√(1 + 1 / (12 ln(1 / δ))) * (1 / √(1 - δ))` governing the
accuracy ratio between standard and general linear information complexity for `δ ∈ (0, 1)`. -/
noncomputable def oversamplingScale (δ : ℝ) : ℝ :=
  √(1 + 1 / (12 * Real.log (1 / δ))) * (1 / √(1 - δ))

/-- Unfolded formula for `oversamplingScale`. -/
theorem oversamplingScale_def (δ : ℝ) :
    oversamplingScale δ = √(1 + 1 / (12 * Real.log (1 / δ))) * (1 / √(1 - δ)) := (rfl)

/-- For every `δ ∈ (0, 1)`, `1 < oversamplingScale δ`. -/
theorem one_lt_oversamplingScale {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 < oversamplingScale δ := by
  rw [oversamplingScale_def]
  have h1_lt_inv : 1 < 1 / δ := (one_lt_div hδ.1).2 hδ.2
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1_lt_inv
  have hterm_pos : 0 < 1 / (12 * Real.log (1 / δ)) := by positivity
  have hleft : 1 < √(1 + 1 / (12 * Real.log (1 / δ))) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ.2
  have hsqrt_lt_one : √(1 - δ) < 1 :=
    (Real.sqrt_lt_sqrt h1δ_pos.le (by linarith [hδ.1])).trans_eq Real.sqrt_one
  have hright : 1 < 1 / √(1 - δ) := (one_lt_div (Real.sqrt_pos.2 h1δ_pos)).2 hsqrt_lt_one
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ < √(1 + 1 / (12 * Real.log (1 / δ))) * (1 / √(1 - δ)) :=
        mul_lt_mul hleft hright.le zero_lt_one (by positivity)

/-- For every `δ ∈ (0, 1)`, `oversamplingScale δ` is strictly positive. -/
theorem oversamplingScale_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < oversamplingScale δ :=
  zero_lt_one.trans (one_lt_oversamplingScale hδ)

/-- On `(0, 1)`, `oversamplingScale` is monotone nondecreasing. -/
theorem monotoneOn_oversamplingScale : MonotoneOn oversamplingScale (Set.Ioo (0 : ℝ) 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  rw [oversamplingScale_def, oversamplingScale_def]
  have hlog₂_pos : 0 < Real.log (1 / δ₂) := Real.log_pos ((one_lt_div hδ₂.1).2 hδ₂.2)
  have hlog_le : Real.log (1 / δ₂) ≤ Real.log (1 / δ₁) :=
    Real.log_le_log (one_div_pos.2 hδ₂.1) (one_div_le_one_div_of_le hδ₁.1 hle)
  have hterm_le : 1 / (12 * Real.log (1 / δ₁)) ≤ 1 / (12 * Real.log (1 / δ₂)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
  have hleft_le :
      √(1 + 1 / (12 * Real.log (1 / δ₁))) ≤ √(1 + 1 / (12 * Real.log (1 / δ₂))) :=
    Real.sqrt_le_sqrt (by linarith)
  have h1δ₂_pos : 0 < 1 - δ₂ := sub_pos.2 hδ₂.2
  have hright_le : 1 / √(1 - δ₁) ≤ 1 / √(1 - δ₂) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 h1δ₂_pos) (Real.sqrt_le_sqrt (by linarith))
  exact mul_le_mul hleft_le hright_le (by positivity) (Real.sqrt_nonneg _)

/-- As `δ → 0⁺`, `oversamplingScale δ` converges to `1`. -/
theorem tendsto_oversamplingScale_nhdsWithin_zero :
    Tendsto oversamplingScale (𝓝[>] 0) (𝓝 1) := by
  have hfun : oversamplingScale =
      fun δ : ℝ ↦ √(1 + (12 * Real.log δ⁻¹)⁻¹) * (√(1 - δ))⁻¹ := by
    ext δ
    simp [oversamplingScale_def, one_div]
  rw [hfun]
  have hlog_atTop : Tendsto (fun δ : ℝ ↦ 12 * Real.log δ⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop (by norm_num)
  have hinv_zero : Tendsto (fun δ : ℝ ↦ (12 * Real.log δ⁻¹)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hleft : Tendsto (fun δ : ℝ ↦ √(1 + (12 * Real.log δ⁻¹)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (√(1 + 0))) :=
    (Real.continuous_sqrt.tendsto (1 + 0)).comp (tendsto_const_nhds.add hinv_zero)
  have hright_nhds : Tendsto (fun δ : ℝ ↦ (√(1 - δ))⁻¹) (𝓝 0) (𝓝 ((√(1 - 0))⁻¹)) := by
    refine Tendsto.inv₀ ?_ (by norm_num)
    exact (Real.continuous_sqrt.tendsto (1 - 0)).comp (tendsto_const_nhds.sub tendsto_id)
  simpa using hleft.mul (tendsto_nhdsWithin_of_tendsto_nhds hright_nhds)

section ComplexityBoundsWithSetting

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Uniform-in-`n` minimal error bound via `oversamplingScale`: for `1 ≤ d`, `1 ≤ n`,
`δ ∈ (0, 1)`, and `m = ⌊n / (48 (√2 ln(2n) - ln δ))⌋₊`,
`avgMinError .std n ≤ oversamplingScale δ * avgMinError .all m`. -/
theorem avgMinError_std_le_oversamplingScale_mul_avgMinError_all [IsAvgCaseL2Setting D ρ APP μ]
    (hd : 1 ≤ d) {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_eq : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊) :
    avgMinError D ρ APP μ .std n ≤ oversamplingScale δ * avgMinError D ρ APP μ .all m := by
  refine (avgMinError_std_le_avgMinError_all D ρ APP μ hd hn hδ hm_eq).trans ?_
  rw [oversamplingScale_def]
  refine mul_le_mul_of_nonneg_right ?_ (avgMinError_nonneg D ρ APP μ .all m)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine Real.sqrt_le_sqrt ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hlog_inv : -Real.log δ = Real.log (1 / δ) := by rw [one_div, Real.log_inv]
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).2 hδ.2)
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  set D_n : ℝ := 48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ)
  have hDn_ge : 48 * Real.log (1 / δ) ≤ D_n := by
    dsimp only [D_n]
    have : 0 ≤ √2 * Real.log (2 * (n : ℝ)) := by positivity
    linarith [hlog_inv]
  have hDn_pos : 0 < D_n := by linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) / D_n := by
    rw [hm_eq]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hDn_pos.le)
  have hquot : 4 * (m : ℝ) / (n : ℝ) ≤ 1 / (12 * Real.log (1 / δ)) := by
    calc 4 * (m : ℝ) / (n : ℝ)
        ≤ 4 * ((n : ℝ) / D_n) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hn_pos.le
      _ = 4 / D_n := by field_simp [hn_pos.ne']
      _ ≤ 4 / (48 * Real.log (1 / δ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hDn_ge
      _ = 1 / (12 * Real.log (1 / δ)) := by field_simp [hlog_inv_pos.ne']; ring
  linarith

private lemma natCast_le_dyadic_log_bound {m n : ℕ} (hn : 1 ≤ n)
    (hm_eq : m = ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊) :
    (n : ℝ) ≤ 96 * √2 * ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + Real.log (192 * √2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hlog4n_ge : 1 / 2 ≤ Real.log (4 * (n : ℝ)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog4n_pos : 0 < Real.log (4 * (n : ℝ)) := by linarith
  set D_n : ℝ := 48 * √2 * Real.log (4 * (n : ℝ))
  have hDn_pos : 0 < D_n := by positivity
  have hdiv_lt : (n : ℝ) / D_n < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one _
  have h4n_le : 4 * (n : ℝ) ≤ 192 * √2 * ((m : ℝ) + 1) * Real.log (4 * (n : ℝ)) := by
    have h1 : (n : ℝ) ≤ ((m : ℝ) + 1) * D_n := (div_le_iff₀ hDn_pos).1 hdiv_lt.le
    dsimp only [D_n] at h1
    linarith
  have hlog_both := Real.log_le_log (by positivity) h4n_le
  have hlog_rhs :
      Real.log (192 * √2 * ((m : ℝ) + 1) * Real.log (4 * (n : ℝ))) =
        Real.log (192 * √2) + Real.log ((m : ℝ) + 1) + Real.log (Real.log (4 * (n : ℝ))) := by
    rw [Real.log_mul (by positivity) hlog4n_pos.ne', Real.log_mul (by positivity) (by positivity)]
  rw [hlog_rhs] at hlog_both
  have hloglog : Real.log (Real.log (4 * (n : ℝ))) ≤ Real.log (4 * (n : ℝ)) / 2 :=
    log_le_half_self hlog4n_pos
  have hhalf_log :
      Real.log (4 * (n : ℝ)) ≤ 2 * (Real.log ((m : ℝ) + 1) + Real.log (192 * √2)) := by
    linarith
  have h4n_bound :
      4 * (n : ℝ) ≤
        192 * √2 * ((m : ℝ) + 1) * (2 * (Real.log ((m : ℝ) + 1) + Real.log (192 * √2))) :=
    h4n_le.trans (mul_le_mul_of_nonneg_left hhalf_log (by positivity))
  linarith

/-- Explicit logarithmic upper bound on `infoComplexity D ρ APP μ crit .std ε` in terms of
`infoComplexity D ρ APP μ crit .all (ε / 4)` for `1 ≤ d` and `0 < ε`. -/
theorem infoComplexity_std_le_log_bound_four [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (crit : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤
      96 * √2 * ((infoComplexity D ρ APP μ crit .all (ε / 4) : ℝ) + 1) *
        (Real.log ((infoComplexity D ρ APP μ crit .all (ε / 4) : ℝ) + 1) +
          Real.log (192 * √2)) := by
  let m_star := infoComplexity D ρ APP μ crit .all (ε / 4)
  have hm_err : avgMinError D ρ APP μ .all m_star ≤ (ε / 4) * criValue D ρ APP μ crit :=
    avgMinError_infoComplexity_le D ρ APP μ
      (nonempty_avgMinError_all_le_criValue D ρ APP μ hd crit (by positivity))
  let B : ℝ := 48 * √2 * Real.log 2
  obtain ⟨n, hn1, hn_eq⟩ := exists_oversampleDim_eq (B := B) (by positivity) m_star
  have hm_dyadic : m_star = ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊ := by
    rw [← hn_eq]
    dsimp only [oversampleDim, B]
    rw [← dyadic_denom_eq_oversampleDim_denom hn1]
  have hstd_err : avgMinError D ρ APP μ .std n ≤ ε * criValue D ρ APP μ crit := by
    calc avgMinError D ρ APP μ .std n
        ≤ 4 * avgMinError D ρ APP μ .all m_star :=
          avgMinError_std_le_four_mul_avgMinError_all D ρ APP μ hd hn1 hm_dyadic
      _ ≤ 4 * ((ε / 4) * criValue D ρ APP μ crit) :=
          mul_le_mul_of_nonneg_left hm_err (by norm_num)
      _ = ε * criValue D ρ APP μ crit := by ring
  have hcomp_le : (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast infoComplexity_le D ρ APP μ hstd_err
  exact hcomp_le.trans (natCast_le_dyadic_log_bound hn1 hm_dyadic)

private lemma sqrt_two_mul_log_two_mul_le {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (Real.exp (-2)))
    (hm_eq : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊) :
    √2 * Real.log (2 * (n : ℝ)) ≤
      4 * (Real.log 48 + Real.log (Real.log (1 / δ)) + Real.log ((m : ℝ) + 1)) := by
  set u : ℝ := √2 * Real.log (2 * (n : ℝ))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have htwo_le_loginv : 2 ≤ Real.log (1 / δ) := by
    have hexp2_le : Real.exp 2 ≤ 1 / δ := by
      calc Real.exp 2 = 1 / Real.exp (-2) := by rw [Real.exp_neg, one_div, inv_inv]
        _ ≤ 1 / δ := one_div_le_one_div_of_le hδ.1 hδ.2
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hexp2_le)
  have hlog_loginv_nonneg : 0 ≤ Real.log (Real.log (1 / δ)) :=
    Real.log_nonneg (by linarith)
  have hlog_m1_nonneg : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))])
  rcases lt_or_ge u 9 with hu_lt | hu_ge
  · linarith [three_le_log_48]
  · have hn_ge_nine : 9 ≤ n := by
      by_contra hlt
      have hn_le_8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
      have hlog16 : Real.log (2 * (n : ℝ)) ≤ 4 * Real.log 2 := by
        have h16 : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num; linarith
        exact (Real.log_le_log (by positivity) h16).trans_eq (Real.log_pow 2 4)
      have hsqrt2_le : √2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      have hu_small : u < 9 := by
        dsimp only [u]
        have hmul : √2 * Real.log (2 * (n : ℝ)) ≤ (3 / 2) * (4 * Real.log 2) :=
          mul_le_mul hsqrt2_le hlog16 (Real.log_nonneg (by linarith)) (by norm_num)
        linarith [log_two_le_one]
      linarith
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hlog_inv : -Real.log δ = Real.log (1 / δ) := by rw [one_div, Real.log_inv]
    set D_n : ℝ := 48 * (u + Real.log (1 / δ))
    have hDn_pos : 0 < D_n := by positivity
    have hdiv_lt : (n : ℝ) / D_n < (m : ℝ) + 1 := by
      have heq : 48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ) = D_n := by
        dsimp only [D_n, u]; linarith
      rw [← heq]
      exact hm_eq ▸ Nat.lt_floor_add_one _
    have hn_le : (n : ℝ) ≤ 48 * (u + Real.log (1 / δ)) * ((m : ℝ) + 1) := by
      have h1 := (div_le_iff₀ hDn_pos).1 hdiv_lt.le
      dsimp only [D_n] at h1
      linarith
    have hlog_n_le := Real.log_le_log hn_pos hn_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hlog_n_le
    have hsum_le_prod : u + Real.log (1 / δ) ≤ u * Real.log (1 / δ) := by
      nlinarith
    have hlog_sum_le :
        Real.log (u + Real.log (1 / δ)) ≤ Real.log u + Real.log (Real.log (1 / δ)) :=
      (Real.log_le_log (by positivity) hsum_le_prod).trans_eq
        (Real.log_mul (by linarith) (by linarith))
    have hlog_u_le : Real.log u ≤ u / 4 := log_le_quarter_self_of_nine_le hu_ge
    have hu_half_le_logn : u / 2 ≤ Real.log (n : ℝ) := by
      have hsqrt2_le : √2 ≤ 71 / 50 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      have hlogn_ge : 3 * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
          have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_nine
          norm_num; linarith
        exact (Real.log_pow 2 3).symm.trans_le (Real.log_le_log (by positivity) h8)
      have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
      have hexp_u : u = √2 * (Real.log 2 + Real.log (n : ℝ)) := by
        dsimp only [u]
        rw [Real.log_mul two_ne_zero hn_pos.ne']
      rw [hexp_u]
      have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
      have hstep : √2 * (Real.log 2 + Real.log (n : ℝ)) ≤
          (71 / 50) * (Real.log 2 + Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt2_le (by linarith)
      linarith
    linarith

/-- Explicit logarithmic upper bound on `infoComplexity D ρ APP μ crit .std ε` in terms of
`infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ)` for `1 ≤ d`, `0 < ε`, and
`δ ∈ (0, exp(-2)]`. -/
theorem infoComplexity_std_le_log_bound_oversamplingScale [IsAvgCaseL2Setting D ρ APP μ]
    (hd : 1 ≤ d) (crit : ErrorCriterion) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (Real.exp (-2)))
    {ε : ℝ} (hε : 0 < ε) :
    (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤
      48 * (4 * (Real.log 48 + Real.log (Real.log (1 / δ)) +
        Real.log ((infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ) : ℝ) + 1)) +
          Real.log (1 / δ)) *
        ((infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ) : ℝ) + 1) := by
  have hexp_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans_lt hexp_lt_one⟩
  have hA_pos : 0 < oversamplingScale δ := oversamplingScale_pos hδ_Ioo
  let m_star := infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ)
  have hm_err :
      avgMinError D ρ APP μ .all m_star ≤
        (ε / oversamplingScale δ) * criValue D ρ APP μ crit :=
    avgMinError_infoComplexity_le D ρ APP μ
      (nonempty_avgMinError_all_le_criValue D ρ APP μ hd crit (div_pos hε hA_pos))
  have hlog_inv : -Real.log δ = Real.log (1 / δ) := by rw [one_div, Real.log_inv]
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ_Ioo.1).2 hδ_Ioo.2)
  let B : ℝ := 48 * Real.log (1 / δ)
  obtain ⟨n, hn1, hn_eq⟩ := exists_oversampleDim_eq (B := B) (by positivity) m_star
  have hm_δ :
      m_star = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊ := by
    rw [← hn_eq]
    dsimp only [oversampleDim, B]
    congr 2
    linarith [hlog_inv]
  have hstd_err : avgMinError D ρ APP μ .std n ≤ ε * criValue D ρ APP μ crit := by
    calc avgMinError D ρ APP μ .std n
        ≤ oversamplingScale δ * avgMinError D ρ APP μ .all m_star :=
          avgMinError_std_le_oversamplingScale_mul_avgMinError_all D ρ APP μ hd hn1 hδ_Ioo hm_δ
      _ ≤ oversamplingScale δ * ((ε / oversamplingScale δ) * criValue D ρ APP μ crit) :=
          mul_le_mul_of_nonneg_left hm_err hA_pos.le
      _ = ε * criValue D ρ APP μ crit := by field_simp [hA_pos.ne']
  have hcomp_le : (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast infoComplexity_le D ρ APP μ hstd_err
  set D_n : ℝ := 48 * (√2 * Real.log (2 * (n : ℝ)) + Real.log (1 / δ))
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn1
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hDn_pos : 0 < D_n := by positivity
  have hdiv_lt : (n : ℝ) / D_n < (m_star : ℝ) + 1 := by
    have heq : 48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ) = D_n := by
      dsimp only [D_n]; linarith [hlog_inv]
    rw [← heq]
    exact hm_δ ▸ Nat.lt_floor_add_one _
  have hn_le_Dn : (n : ℝ) ≤ D_n * ((m_star : ℝ) + 1) := by
    have h1 := (div_le_iff₀ hDn_pos).1 hdiv_lt.le
    linarith
  have hu_le := sqrt_two_mul_log_two_mul_le hn1 hδ hm_δ
  refine hcomp_le.trans (hn_le_Dn.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  dsimp only [D_n]
  linarith

end ComplexityBoundsWithSetting

/-- For every `0 < ω`, there exists a constant `C > 0` depending only on `ω` such that for every
average-case `L_2`-approximation problem with `1 ≤ d`, every error criterion `crit`, and every
`0 < ε`, `infoComplexity .std ε ≤ C * (infoComplexity .all (ε / 4) + 1) ^ (1 + ω)`. -/
theorem exists_infoComplexity_std_le_rpow_four {ω : ℝ} (hω : 0 < ω) :
    ∃ C > (0 : ℝ), ∀ {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F]
      [FunLike F D ℝ] (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
      [IsAvgCaseL2Setting D ρ APP μ], 1 ≤ d → ∀ (crit : ErrorCriterion) {ε : ℝ}, 0 < ε →
      (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤
        C * ((infoComplexity D ρ APP μ crit .all (ε / 4) : ℝ) + 1) ^ (1 + ω) := by
  have h192 : 1 < 192 * √2 := by linarith [one_le_sqrt_two]
  have hlog192_pos : 0 < Real.log (192 * √2) := Real.log_pos h192
  refine ⟨96 * √2 * (1 / ω + Real.log (192 * √2)), by positivity, ?_⟩
  intro d D ρ F _ _ _ _ _ _ _ APP μ _ hd crit ε hε
  set x : ℝ := (infoComplexity D ρ APP μ crit .all (ε / 4) : ℝ) + 1
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    linarith [(Nat.cast_nonneg (infoComplexity D ρ APP μ crit .all (ε / 4)) : (0 : ℝ) ≤ _)]
  have hx_pos : 0 < x := by linarith
  have hlog_x : Real.log x ≤ (1 / ω) * x ^ ω := log_le_inv_mul_rpow hx_pos hω
  have hone_le_rpow : 1 ≤ x ^ ω := Real.one_le_rpow hx1 hω.le
  have hconst_le : Real.log (192 * √2) ≤ Real.log (192 * √2) * x ^ ω :=
    le_mul_of_one_le_right hlog192_pos.le hone_le_rpow
  refine (infoComplexity_std_le_log_bound_four D ρ APP μ hd crit hε).trans ?_
  calc 96 * √2 * x * (Real.log x + Real.log (192 * √2))
      ≤ 96 * √2 * x * ((1 / ω) * x ^ ω + Real.log (192 * √2) * x ^ ω) :=
        mul_le_mul_of_nonneg_left (add_le_add hlog_x hconst_le) (by positivity)
    _ = 96 * √2 * (1 / ω + Real.log (192 * √2)) * (x ^ (1 : ℝ) * x ^ ω) := by
        rw [Real.rpow_one]; ring
    _ = 96 * √2 * (1 / ω + Real.log (192 * √2)) * x ^ (1 + ω) := by
        rw [← Real.rpow_add hx_pos 1 ω]

/-- For every `0 < ω` and `δ ∈ (0, 1)`, there exists a constant `C > 0` depending only on `ω` and
`δ` such that for every average-case `L_2`-approximation problem with `1 ≤ d`, every error
criterion `crit`, and every `0 < ε`,
`infoComplexity .std ε ≤ C * (infoComplexity .all (ε / oversamplingScale δ) + 1) ^ (1 + ω)`. -/
theorem exists_infoComplexity_std_le_rpow_oversamplingScale {ω δ : ℝ} (hω : 0 < ω)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F]
      [FunLike F D ℝ] (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)
      [IsAvgCaseL2Setting D ρ APP μ], 1 ≤ d → ∀ (crit : ErrorCriterion) {ε : ℝ}, 0 < ε →
      (infoComplexity D ρ APP μ crit .std ε : ℝ) ≤
        C * ((infoComplexity D ρ APP μ crit .all
          (ε / oversamplingScale δ) : ℝ) + 1) ^ (1 + ω) := by
  set δ₀ : ℝ := min δ (Real.exp (-2))
  have hexp_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ.1 (Real.exp_pos (-2))
  have hδ₀_Ioc : δ₀ ∈ Set.Ioc (0 : ℝ) (Real.exp (-2)) := ⟨hδ₀_pos, min_le_right _ _⟩
  have hδ₀_Ioo : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ₀_pos, hδ₀_Ioc.2.trans_lt hexp_lt_one⟩
  have htwo_le_loginv : 2 ≤ Real.log (1 / δ₀) := by
    have hexp2_le : Real.exp 2 ≤ 1 / δ₀ := by
      calc Real.exp 2 = 1 / Real.exp (-2) := by rw [Real.exp_neg, one_div, inv_inv]
        _ ≤ 1 / δ₀ := one_div_le_one_div_of_le hδ₀_Ioc.1 hδ₀_Ioc.2
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hexp2_le)
  have hlog_loginv_nonneg : 0 ≤ Real.log (Real.log (1 / δ₀)) :=
    Real.log_nonneg (by linarith)
  set K₀ : ℝ := 4 * (Real.log 48 + Real.log (Real.log (1 / δ₀))) + Real.log (1 / δ₀)
  have hK₀_pos : 0 < K₀ := by
    dsimp only [K₀]
    linarith [three_le_log_48]
  set C : ℝ := 48 * (K₀ + 4 / ω)
  refine ⟨C, by positivity, ?_⟩
  intro d D ρ F _ _ _ _ _ _ _ APP μ _ hd crit ε hε
  have hscale_le : oversamplingScale δ₀ ≤ oversamplingScale δ :=
    monotoneOn_oversamplingScale hδ₀_Ioo hδ (min_le_left _ _)
  have hA₀_pos : 0 < oversamplingScale δ₀ := oversamplingScale_pos hδ₀_Ioo
  have hA_pos : 0 < oversamplingScale δ := oversamplingScale_pos hδ
  have hε_le : ε / oversamplingScale δ ≤ ε / oversamplingScale δ₀ :=
    div_le_div_of_nonneg_left hε.le hA₀_pos hscale_le
  let m₀ := infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ₀)
  let m₁ := infoComplexity D ρ APP μ crit .all (ε / oversamplingScale δ)
  have hm₁_err :
      avgMinError D ρ APP μ .all m₁ ≤
        (ε / oversamplingScale δ) * criValue D ρ APP μ crit :=
    avgMinError_infoComplexity_le D ρ APP μ
      (nonempty_avgMinError_all_le_criValue D ρ APP μ hd crit (div_pos hε hA_pos))
  have hm₀_le_m₁ : m₀ ≤ m₁ :=
    infoComplexity_le D ρ APP μ
      (hm₁_err.trans (mul_le_mul_of_nonneg_right hε_le (criValue_nonneg D ρ APP μ crit)))
  set x₀ : ℝ := (m₀ : ℝ) + 1
  set x₁ : ℝ := (m₁ : ℝ) + 1
  have hx₀_ge_one : 1 ≤ x₀ := by dsimp only [x₀]; linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ _)]
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_le_x₁ : x₀ ≤ x₁ := by
    dsimp only [x₀, x₁]
    linarith [show (m₀ : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast hm₀_le_m₁]
  have hlog_x₀ : Real.log x₀ ≤ (1 / ω) * x₀ ^ ω := log_le_inv_mul_rpow hx₀_pos hω
  have hone_le_rpow : 1 ≤ x₀ ^ ω := Real.one_le_rpow hx₀_ge_one hω.le
  have hK₀_le : K₀ ≤ K₀ * x₀ ^ ω := le_mul_of_one_le_right hK₀_pos.le hone_le_rpow
  have hbase := infoComplexity_std_le_log_bound_oversamplingScale D ρ APP μ hd crit hδ₀_Ioc hε
  have hstep1 :
      48 * (4 * (Real.log 48 + Real.log (Real.log (1 / δ₀)) + Real.log x₀) +
        Real.log (1 / δ₀)) * x₀ ≤ C * x₀ ^ (1 + ω) := by
    calc 48 * (4 * (Real.log 48 + Real.log (Real.log (1 / δ₀)) + Real.log x₀) +
            Real.log (1 / δ₀)) * x₀
        = 48 * (K₀ + 4 * Real.log x₀) * x₀ := by dsimp only [K₀]; ring
      _ ≤ 48 * (K₀ * x₀ ^ ω + 4 * ((1 / ω) * x₀ ^ ω)) * x₀ := by
          refine mul_le_mul_of_nonneg_right ?_ hx₀_pos.le
          linarith
      _ = C * (x₀ ^ (1 : ℝ) * x₀ ^ ω) := by dsimp only [C]; rw [Real.rpow_one]; ring
      _ = C * x₀ ^ (1 + ω) := by rw [← Real.rpow_add hx₀_pos 1 ω]
  have hstep2 : C * x₀ ^ (1 + ω) ≤ C * x₁ ^ (1 + ω) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx₀_pos.le hx₀_le_x₁ (by positivity)) (by positivity)
  exact (hbase.trans hstep1).trans hstep2

end OversamplingAndComplexityBounds

/-! ### 4. Sub-Exponential Standard-Information Decay Under Geometric Eigenvalue Decay -/

section GeometricEigenvalueDecay

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Geometric decay of `avgMinError D ρ APP μ .all m` whenever the square roots of the ordered
covariance eigenvalues satisfy `√(covEigenvalue k) ≤ A * q ^ (k + 1) * avgMinError .all 0` for
`1 ≤ A` and `q ∈ (0, 1)`. -/
theorem avgMinError_all_le_of_sqrt_covEigenvalue_le [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    {A q : ℝ} (hA : 1 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hdecay : ∀ k : ℕ,
      √(covEigenvalue D ρ APP μ k) ≤ A * q ^ (k + 1) * avgMinError D ρ APP μ .all 0)
    (m : ℕ) :
    avgMinError D ρ APP μ .all m ≤
      (A / (1 - q)) * q ^ (m + 1) * avgMinError D ρ APP μ .all 0 := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  set E₀ : ℝ := avgMinError D ρ APP μ .all 0
  have hE₀_nonneg : 0 ≤ E₀ := avgMinError_nonneg D ρ APP μ .all 0
  have hq2_lt_one : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hterm_le (k : ℕ) :
      covEigenvalue D ρ APP μ (m + k) ≤
        (A * q ^ (m + 1) * E₀) ^ 2 * (q ^ 2) ^ k := by
    have hlam_nonneg : 0 ≤ covEigenvalue D ρ APP μ (m + k) :=
      covEigenvalue_nonneg D ρ APP μ (m + k)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hdecay (m + k)) 2
    rw [Real.sq_sqrt hlam_nonneg] at hsq
    refine hsq.trans_eq ?_
    have hpow : q ^ (m + k + 1) = q ^ (m + 1) * q ^ k := by
      rw [show m + k + 1 = (m + 1) + k by omega, pow_add]
    rw [hpow]
    ring
  have hsum_geom : Summable (fun k : ℕ ↦ (A * q ^ (m + 1) * E₀) ^ 2 * (q ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2_lt_one).mul_left _
  have hsum_lam : Summable (fun k : ℕ ↦ covEigenvalue D ρ APP μ (m + k)) := by
    rw [show (fun k : ℕ ↦ covEigenvalue D ρ APP μ (m + k)) =
      fun k : ℕ ↦ covEigenvalue D ρ APP μ (k + m) from
      funext fun k ↦ congrArg (covEigenvalue D ρ APP μ) (Nat.add_comm m k)]
    exact (summable_covEigenvalue D ρ APP μ).comp_injective (add_left_injective m)
  have htsum_le :
      (∑' k : ℕ, covEigenvalue D ρ APP μ (m + k)) ≤
        ((A / (1 - q)) * q ^ (m + 1) * E₀) ^ 2 := by
    have h1 := hsum_lam.tsum_le_tsum hterm_le hsum_geom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt_one] at h1
    have hinv_le : (1 - q ^ 2)⁻¹ ≤ ((1 - q) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos h1q_pos) (by nlinarith [hq.1, hq.2])
    refine h1.trans ((mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)).trans_eq ?_)
    field_simp [h1q_pos.ne']
  rw [avgMinError_all_eq_sqrt_tsum_covEigenvalue D ρ APP μ hd m]
  have hAq_nonneg : 0 ≤ A / (1 - q) := div_nonneg hA0 h1q_pos.le
  have hrhs_nonneg : 0 ≤ (A / (1 - q)) * q ^ (m + 1) * E₀ :=
    mul_nonneg (mul_nonneg hAq_nonneg (pow_nonneg hq.1.le _)) hE₀_nonneg
  exact (Real.sqrt_le_sqrt htsum_le).trans_eq (Real.sqrt_sq hrhs_nonneg)

/-- Sub-exponential decay of `avgMinError D ρ APP μ .std n` under geometric covariance eigenvalue
decay: for `1 ≤ d`, `1 ≤ n`, `1 ≤ A`, and `q ∈ (0, 1)`, `q ^ (1 / (48 √2)) ∈ (q, 1)` and
`avgMinError .std n ≤ (4 A / (1 - q)) * (q ^ (1 / (48 √2))) ^ (n / ln(4n)) * avgMinError .all 0`.
-/
theorem avgMinError_std_le_of_sqrt_covEigenvalue_le [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) {A q : ℝ} (hA : 1 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hdecay : ∀ k : ℕ,
      √(covEigenvalue D ρ APP μ k) ≤ A * q ^ (k + 1) * avgMinError D ρ APP μ .all 0) :
    q ^ (1 / (48 * √2)) ∈ Set.Ioo q 1 ∧
      avgMinError D ρ APP μ .std n ≤
        (4 * A / (1 - q)) * (q ^ (1 / (48 * √2))) ^ ((n : ℝ) / Real.log (4 * (n : ℝ))) *
          avgMinError D ρ APP μ .all 0 := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hexp_pos : 0 < 1 / (48 * √2) := by positivity
  have hexp_lt_one : 1 / (48 * √2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [one_le_sqrt_two]
  have hq2_mem : q ^ (1 / (48 * √2)) ∈ Set.Ioo q 1 := by
    refine ⟨?_, Real.rpow_lt_one hq.1.le hq.2 hexp_pos⟩
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ < q ^ (1 / (48 * √2)) := Real.rpow_lt_rpow_of_exponent_gt hq.1 hq.2 hexp_lt_one
  refine ⟨hq2_mem, ?_⟩
  let m := ⌊(n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ)))⌋₊
  have hstd := avgMinError_std_le_four_mul_avgMinError_all D ρ APP μ hd hn (m := m) rfl
  have hall := avgMinError_all_le_of_sqrt_covEigenvalue_le D ρ APP μ hd hA hq hdecay m
  have hexp_le : (n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ))) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hpow_le :
      q ^ (m + 1) ≤ (q ^ (1 / (48 * √2))) ^ ((n : ℝ) / Real.log (4 * (n : ℝ))) := by
    rw [← Real.rpow_natCast q (m + 1), ← Real.rpow_mul hq.1.le]
    have hexp_eq :
        1 / (48 * √2) * ((n : ℝ) / Real.log (4 * (n : ℝ))) =
          (n : ℝ) / (48 * √2 * Real.log (4 * (n : ℝ))) := by ring
    rw [hexp_eq]
    exact Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le hexp_le
  have h4Aq_nonneg : 0 ≤ 4 * A / (1 - q) :=
    div_nonneg (mul_nonneg (by norm_num) hA0) h1q_pos.le
  calc avgMinError D ρ APP μ .std n
      ≤ 4 * avgMinError D ρ APP μ .all m := hstd
    _ ≤ 4 * ((A / (1 - q)) * q ^ (m + 1) * avgMinError D ρ APP μ .all 0) :=
        mul_le_mul_of_nonneg_left hall (by norm_num)
    _ = (4 * A / (1 - q)) * q ^ (m + 1) * avgMinError D ρ APP μ .all 0 := by ring
    _ ≤ (4 * A / (1 - q)) * (q ^ (1 / (48 * √2))) ^ ((n : ℝ) / Real.log (4 * (n : ℝ))) *
          avgMinError D ρ APP μ .all 0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le h4Aq_nonneg)
          (avgMinError_nonneg D ρ APP μ .all 0)

end GeometricEigenvalueDecay

end Papers.arxiv_2101_05200
