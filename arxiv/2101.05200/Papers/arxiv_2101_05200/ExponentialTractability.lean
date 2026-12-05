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

public import Papers.arxiv_2101_05200.ErrorComplexity
public import Papers.arxiv_2101_05200.TractabilityDefs

/-!
# Equivalence of Exponential Tractability Notions for Standard and General Linear Information

This module establishes the unconditional equivalences between standard function evaluations
(`InfoClass.std`) and arbitrary continuous linear information (`InfoClass.all`) across all six
exponential tractability notions (`EXP-SPT`, `EXP-PT`, `EXP-QPT`, `EXP-WT`, `EXP-(s, t)-WT`, and
`EXP-UWT`), the equality of the strong polynomial and quasi-polynomial exponential tractability
exponents (`expSptExponent` and `expQptExponent`), and the solution to Open Problem 115 (2) of
Novak and Woźniakowski under uniform and sharp geometric covariance eigenvalue decay, following Lu
and Wang, *On the power of standard information for tractability for `L_2`-approximation in the
average case setting* (`arXiv:2101.05200`), under standard Lean axioms:

1. **Exponential polynomial and strong polynomial tractability**: unconditional equivalence of
   `IsExpPT` and `IsExpSPT` between `InfoClass.all` and `InfoClass.std`, together with equality of
   `expSptExponent` for both absolute and normalized error criteria.
2. **Normalized `EXP-SPT` exponent under geometric eigenvalue decay**: when the square roots of
   the ordered covariance eigenvalues decay uniformly as `A q ^ (k + 1)` times the initial error,
   normalized `EXP-SPT` holds for both `InfoClass.all` and `InfoClass.std` with exponent at most
   `1`, and equals `1` whenever a matching geometric lower bound holds on at least one nontrivial
   dimension.
3. **Exponential quasi-polynomial tractability**: unconditional equivalence of `IsExpQPT` between
   `InfoClass.all` and `InfoClass.std`, together with equality of `expQptExponent` via the limit
   `oversamplingScale δ → 1` as `δ → 0⁺`.
4. **Exponential `(s, t)`-weak, weak, and uniform weak tractability**: unconditional equivalence
   of `IsExpSTWT` (for `s, t > 0`), `IsExpWT`, and `IsExpUWT` between `InfoClass.all` and
   `InfoClass.std`, assembled into the full exponential tractability equivalence theorem.

## Main declarations

- **Exponential polynomial and strong polynomial tractability**:
  `Papers.«arxiv-2101.05200».isExpPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpSPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».expSptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».exp_pt_and_spt_equiv`.
- **Normalized `EXP-SPT` exponent under geometric eigenvalue decay**:
  `Papers.«arxiv-2101.05200».isExpSPT_nor_and_exponent_le_one_of_uniform_eigenvalue_decay`,
  `Papers.«arxiv-2101.05200».expSptExponent_nor_eq_one_of_sharp_eigenvalue_decay`.
- **Exponential quasi-polynomial tractability**:
  `Papers.«arxiv-2101.05200».isExpQPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».expQptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».exp_qpt_equiv`.
- **Exponential weak tractability hierarchy and combined equivalence**:
  `Papers.«arxiv-2101.05200».isExpSTWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».exp_stwt_and_wt_abs_equiv`,
  `Papers.«arxiv-2101.05200».isExpUWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpUWT_abs_all_iff_std`,
  `Papers.«arxiv-2101.05200».exponential_tractability_equiv`.

## Source correspondence

`main.tex` (Subsection 2.3 and Section 5):

- Section 5, Theorem 5.2, `\label{5.1}` (lines 1495–1558):
  `Papers.«arxiv-2101.05200».isExpPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpSPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».expSptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».exp_pt_and_spt_equiv`.
- Section 5, Remark 5.3 & Open Problem 115 (2), `\label{5.01}` (lines 1425–1452, 1561–1575):
  `Papers.«arxiv-2101.05200».isExpSPT_nor_and_exponent_le_one_of_uniform_eigenvalue_decay`,
  `Papers.«arxiv-2101.05200».expSptExponent_nor_eq_one_of_sharp_eigenvalue_decay`.
- Section 5, Theorem 5.4, `\label{5.2}`, `\label{5.2-10}` (lines 1595–1651):
  `Papers.«arxiv-2101.05200».isExpQPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».expQptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».exp_qpt_equiv`.
- Section 5, Theorem 5.5, `\label{5.3}` (lines 1678–1730):
  `Papers.«arxiv-2101.05200».isExpSTWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».exp_stwt_and_wt_abs_equiv`.
- Section 5, Theorem 5.6 (lines 1744–1755):
  `Papers.«arxiv-2101.05200».isExpUWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isExpUWT_abs_all_iff_std`.
- Subsection 2.3 & Section 5, Theorem 2.4 (lines 737–756, 1760–1763):
  `Papers.«arxiv-2101.05200».exponential_tractability_equiv`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Real-Analytic Rescaling Helpers for Exponential Tractability -/

section AnalyticHelpers

private lemma div_four_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ε / 4 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hε.1], by linarith [hε.2]⟩

private lemma div_scale_mem_Ioo {ε A : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hA : 1 < A) :
    ε / A ∈ Set.Ioo (0 : ℝ) 1 := by
  have hA_pos : 0 < A := zero_lt_one.trans hA
  exact ⟨div_pos hε.1 hA_pos, (div_lt_one hA_pos).2 (hε.2.trans hA)⟩

private lemma log_inv_nonneg_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.log ε⁻¹ :=
  Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)

private lemma log_div_four_inv_add_one_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (ε / 4)⁻¹ + 1 ≤ (1 + Real.log 4) * (Real.log ε⁻¹ + 1) := by
  have hε_inv_pos : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hlog_ε : 0 ≤ Real.log ε⁻¹ := log_inv_nonneg_of_mem_Ioo hε
  have hlog_4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hinv : (ε / 4)⁻¹ = 4 * ε⁻¹ := by ring
  rw [hinv, Real.log_mul (by norm_num) hε_inv_pos.ne']
  nlinarith

private lemma log_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + a + b) ≤ Real.log (1 + a) + Real.log (1 + b) := by
  have hprod : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith
  exact (Real.log_le_log (by linarith) hprod).trans_eq
    (Real.log_mul (by linarith) (by linarith))

private lemma one_add_log_log_div_scale_inv_add_one_le {ε A : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hA : 1 < A) :
    1 + Real.log (Real.log (ε / A)⁻¹ + 1) ≤
      (1 + Real.log (Real.log A + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)) := by
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hε_inv_pos : 0 < ε⁻¹ := inv_pos.2 hε.1
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA.le
  have hb : 0 ≤ Real.log ε⁻¹ := log_inv_nonneg_of_mem_Ioo hε
  have hinv : (ε / A)⁻¹ = A * ε⁻¹ := by field_simp [hA_pos.ne', hε.1.ne']
  have hlog_inv : Real.log (ε / A)⁻¹ + 1 = 1 + Real.log A + Real.log ε⁻¹ := by
    rw [hinv, Real.log_mul hA_pos.ne' hε_inv_pos.ne']
    ring
  have hsub := log_one_add_add_le ha hb
  have hu : 0 ≤ Real.log (Real.log A + 1) := Real.log_nonneg (by linarith)
  have hv : 0 ≤ Real.log (Real.log ε⁻¹ + 1) := Real.log_nonneg (by linarith)
  rw [hlog_inv]
  have hrew1 : Real.log (1 + Real.log A) = Real.log (Real.log A + 1) := by ring_nf
  have hrew2 : Real.log (1 + Real.log ε⁻¹) = Real.log (Real.log ε⁻¹ + 1) := by ring_nf
  rw [hrew1, hrew2] at hsub
  nlinarith

private lemma natCast_add_one_le_two_mul_max (k : ℕ) :
    (k : ℝ) + 1 ≤ 2 * max (k : ℝ) 1 := by
  linarith [le_max_left (k : ℝ) 1, le_max_right (k : ℝ) 1]

private lemma tendsto_qpt_factor_nhdsWithin_zero (t : ℝ) :
    Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal ((1 + δ) * (1 + Real.log (Real.log (oversamplingScale δ) + 1)) * t))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal t)) := by
  have hlog1 : Tendsto (fun δ : ℝ ↦ Real.log (oversamplingScale δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_oversamplingScale_nhdsWithin_zero
  have hadd1 : Tendsto (fun δ : ℝ ↦ Real.log (oversamplingScale δ) + 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hlog1.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog2 : Tendsto (fun δ : ℝ ↦ Real.log (Real.log (oversamplingScale δ) + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hadd1
  have hfactor2 : Tendsto (fun δ : ℝ ↦ 1 + Real.log (Real.log (oversamplingScale δ) + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog2
  have hfactor1 : Tendsto (fun δ : ℝ ↦ 1 + δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun δ : ℝ ↦ 1 + δ) := continuous_const.add continuous_id'
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun δ : ℝ ↦
      (1 + δ) * (1 + Real.log (Real.log (oversamplingScale δ) + 1)) * t)
      (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    simpa using (hfactor1.mul hfactor2).mul (tendsto_const_nhds (x := t))
  exact (ENNReal.continuous_ofReal.tendsto t).comp hreal

end AnalyticHelpers

/-! ### 2. Exponential Tractability Equivalences and Exponents -/

section ExponentialTractabilityResults

variable (D : ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d))) (ρ : ∀ d : ℕ, D d → ℝ)
  {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, TopologicalSpace.SeparableSpace (F d)]
  [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  [∀ d, FunLike (F d) (D d) ℝ]
  (APP : ∀ d, F d →L[ℝ] Lp ℝ 2 (weightedL2Measure (D d) (ρ d)))
  (μ : ∀ d, Measure (F d))
  [∀ d, IsAvgCaseL2Setting (D d) (ρ d) (APP d) (μ d)]

/-! #### 2.1 `EXP-PT`, `EXP-SPT`, and `expSptExponent` -/

private lemma exists_std_exp_pt_bound_of_all (crit : ErrorCriterion)
    {C p q ω : ℝ} (hC : 0 < C) (hp : 0 ≤ p) (hq : 0 ≤ q) (hω : 0 < ω)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p) :
    ∃ C' > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) ≤
        C' * (d : ℝ) ^ (q * (1 + ω)) * (Real.log ε⁻¹ + 1) ^ (p * (1 + ω)) := by
  obtain ⟨C_ω, hC_ω_pos, hstd_rpow⟩ := exists_infoComplexity_std_le_rpow_four hω
  set C₁ : ℝ := max C 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right C 1
  have hC_le_C₁ : C ≤ C₁ := le_max_left C 1
  have h1log4_pos : 0 < 1 + Real.log 4 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  set K : ℝ := 2 * C₁ * (1 + Real.log 4) ^ p
  have hK_pos : 0 < K := by positivity
  refine ⟨C_ω * K ^ (1 + ω), by positivity, fun d hd ε hε ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hε4 : ε / 4 ∈ Set.Ioo (0 : ℝ) 1 := div_four_mem_Ioo hε
  have hlog_ε_pos : 0 < Real.log ε⁻¹ + 1 := by linarith [log_inv_nonneg_of_mem_Ioo hε]
  have hlog_ε4_ge_one : 1 ≤ Real.log (ε / 4)⁻¹ + 1 := by linarith [log_inv_nonneg_of_mem_Ioo hε4]
  have hdq_ge_one : 1 ≤ (d : ℝ) ^ q := Real.one_le_rpow hd1 hq
  have hlp_ge_one : 1 ≤ (Real.log (ε / 4)⁻¹ + 1) ^ p := Real.one_le_rpow hlog_ε4_ge_one hp
  have hprod_ge_one : 1 ≤ C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p :=
          mul_le_mul (mul_le_mul hC₁_ge_one hdq_ge_one zero_le_one (by positivity))
            hlp_ge_one zero_le_one (by positivity)
  have hall_ε4 :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) ≤
        C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p := by
    refine (hall d hd (ε / 4) hε4).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_le_C₁ (by positivity)) (by positivity)
  have hlog_shift :
      (Real.log (ε / 4)⁻¹ + 1) ^ p ≤ (1 + Real.log 4) ^ p * (Real.log ε⁻¹ + 1) ^ p := by
    calc (Real.log (ε / 4)⁻¹ + 1) ^ p
        ≤ ((1 + Real.log 4) * (Real.log ε⁻¹ + 1)) ^ p :=
          Real.rpow_le_rpow (by linarith) (log_div_four_inv_add_one_le hε) hp
      _ = (1 + Real.log 4) ^ p * (Real.log ε⁻¹ + 1) ^ p :=
          Real.mul_rpow h1log4_pos.le hlog_ε_pos.le
  have hbase_le :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) + 1 ≤
        K * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p := by
    calc (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) + 1
        ≤ C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p +
            C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p :=
          add_le_add hall_ε4 hprod_ge_one
      _ = 2 * C₁ * (d : ℝ) ^ q * (Real.log (ε / 4)⁻¹ + 1) ^ p := by ring
      _ ≤ 2 * C₁ * (d : ℝ) ^ q * ((1 + Real.log 4) ^ p * (Real.log ε⁻¹ + 1) ^ p) :=
          mul_le_mul_of_nonneg_left hlog_shift (by positivity)
      _ = K * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p := by dsimp only [K]; ring
  have hstep1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
  refine hstep1.trans ?_
  have hrpow_le :
      ((infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) + 1) ^ (1 + ω) ≤
        (K * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p) ^ (1 + ω) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  refine (mul_le_mul_of_nonneg_left hrpow_le hC_ω_pos.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
    ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hlog_ε_pos.le]
  ring

/-- Exponential polynomial tractability (`IsExpPT`) for arbitrary continuous linear information is
equivalent to exponential polynomial tractability for standard function evaluations under any
error criterion. -/
theorem isExpPT_all_iff_std (crit : ErrorCriterion) :
    IsExpPT D ρ APP μ crit .all ↔ IsExpPT D ρ APP μ crit .std := by
  rw [isExpPT_iff, isExpPT_iff]
  refine ⟨fun ⟨C, hC, p, hp, q, hq, hall⟩ ↦ ?_, fun ⟨C, hC, p, hp, q, hq, hstd⟩ ↦ ?_⟩
  · obtain ⟨C', hC', hbound⟩ :=
      exists_std_exp_pt_bound_of_all D ρ APP μ crit hC hp hq zero_lt_one hall
    exact ⟨C', hC', p * (1 + 1), by positivity, q * (1 + 1), by positivity, hbound⟩
  · refine ⟨C, hC, p, hp, q, hq, fun d hd ε hε ↦ ?_⟩
    exact (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1)).trans
      (hstd d hd ε hε)

/-- Exponential strong polynomial tractability (`IsExpSPT`) for arbitrary continuous linear
information is equivalent to exponential strong polynomial tractability for standard function
evaluations under any error criterion. -/
theorem isExpSPT_all_iff_std (crit : ErrorCriterion) :
    IsExpSPT D ρ APP μ crit .all ↔ IsExpSPT D ρ APP μ crit .std := by
  rw [isExpSPT_iff, isExpSPT_iff]
  refine ⟨fun ⟨C, hC, p, hp, hall⟩ ↦ ?_, fun ⟨C, hC, p, hp, hstd⟩ ↦ ?_⟩
  · have hall0 : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
          C * (d : ℝ) ^ (0 : ℝ) * (Real.log ε⁻¹ + 1) ^ p :=
      fun d hd ε hε ↦ by simpa using hall d hd ε hε
    obtain ⟨C', hC', hbound⟩ :=
      exists_std_exp_pt_bound_of_all D ρ APP μ crit hC hp le_rfl zero_lt_one hall0
    refine ⟨C', hC', p * (1 + 1), by positivity, fun d hd ε hε ↦ ?_⟩
    simpa using hbound d hd ε hε
  · refine ⟨C, hC, p, hp, fun d hd ε hε ↦ ?_⟩
    exact (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1)).trans
      (hstd d hd ε hε)

/-- For every error criterion, the exponential strong polynomial tractability exponents for
arbitrary continuous linear information and standard function evaluations coincide in `ℝ≥0∞`. -/
theorem expSptExponent_all_eq_std (crit : ErrorCriterion) :
    expSptExponent D ρ APP μ crit .all = expSptExponent D ρ APP μ crit .std := by
  refine le_antisymm ?_ ?_
  · rw [le_expSptExponent_iff]
    intro p hp ⟨C, hC, hstd⟩
    refine expSptExponent_le_ofReal D ρ APP μ hp ⟨C, hC, fun d hd ε hε ↦ ?_⟩
    exact (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1)).trans
      (hstd d hd ε hε)
  · rw [le_expSptExponent_iff]
    intro p hp ⟨C, hC, hall⟩
    have hall0 : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
          C * (d : ℝ) ^ (0 : ℝ) * (Real.log ε⁻¹ + 1) ^ p :=
      fun d hd ε hε ↦ by simpa using hall d hd ε hε
    have htend : Tendsto (fun ω : ℝ ↦ ENNReal.ofReal (p * (1 + ω)))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal p)) := by
      have hcont : Continuous (fun ω : ℝ ↦ ENNReal.ofReal (p * (1 + ω))) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.add continuous_id'))
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    obtain ⟨C', hC', hbound⟩ :=
      exists_std_exp_pt_bound_of_all D ρ APP μ crit hC hp le_rfl hω hall0
    refine expSptExponent_le_ofReal D ρ APP μ (by positivity) ⟨C', hC', fun d hd ε hε ↦ ?_⟩
    have h := hbound d hd ε hε
    rwa [zero_mul, Real.rpow_zero, mul_one] at h

/-- Combined equivalence of `IsExpPT` and `IsExpSPT` under the absolute error criterion together
with equality of `expSptExponent` under both absolute and normalized error criteria. -/
theorem exp_pt_and_spt_equiv :
    (IsExpPT D ρ APP μ .abs .all ↔ IsExpPT D ρ APP μ .abs .std) ∧
      (IsExpSPT D ρ APP μ .abs .all ↔ IsExpSPT D ρ APP μ .abs .std) ∧
      ∀ crit : ErrorCriterion,
        expSptExponent D ρ APP μ crit .all = expSptExponent D ρ APP μ crit .std :=
  ⟨isExpPT_all_iff_std D ρ APP μ .abs,
    isExpSPT_all_iff_std D ρ APP μ .abs,
    expSptExponent_all_eq_std D ρ APP μ⟩

/-! #### 2.2 Normalized `EXP-SPT` Exponent Under Geometric Covariance Eigenvalue Decay -/

/-- Under uniform geometric decay of the square roots of the covariance eigenvalues across all
dimensions `d ≥ 1`, normalized exponential strong polynomial tractability holds for both arbitrary
continuous linear information and standard function evaluations, with both `EXP-SPT` exponents at
most `1`. -/
theorem isExpSPT_nor_and_exponent_le_one_of_uniform_eigenvalue_decay
    {A q : ℝ} (hA : 1 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hdecay : ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ,
      √(covEigenvalue (D d) (ρ d) (APP d) (μ d) k) ≤
        A * q ^ (k + 1) * initialError (D d) (ρ d) (APP d) (μ d)) :
    IsExpSPT D ρ APP μ .nor .all ∧
      IsExpSPT D ρ APP μ .nor .std ∧
      expSptExponent D ρ APP μ .nor .all ≤ 1 ∧
      expSptExponent D ρ APP μ .nor .std ≤ 1 := by
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hAq_gt_one : 1 < A / (1 - q) := by
    rw [one_lt_div h1q_pos]
    linarith [hq.1]
  have h1_lt_qinv : 1 < q⁻¹ := (one_lt_inv₀ hq.1).2 hq.2
  set K : ℝ := Real.log (A / (1 - q))
  have hK_pos : 0 < K := Real.log_pos hAq_gt_one
  set L : ℝ := Real.log q⁻¹
  have hL_pos : 0 < L := Real.log_pos h1_lt_qinv
  set C : ℝ := (K + 1) / L + 1
  have hC_pos : 0 < C := by positivity
  have hall_bound : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) .nor .all ε : ℝ) ≤
        C * (Real.log ε⁻¹ + 1) ^ (1 : ℝ) := by
    intro d hd ε hε
    have hlog_ε : 0 ≤ Real.log ε⁻¹ := log_inv_nonneg_of_mem_Ioo hε
    set x : ℝ := (K + Real.log ε⁻¹) / L
    have hx_nonneg : 0 ≤ x := by positivity
    let m : ℕ := ⌈x⌉₊
    have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
    have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have hlog_qm : Real.log (q ^ m) ≤ Real.log ((1 - q) / A * ε) := by
      have hmL : K + Real.log ε⁻¹ ≤ (m : ℝ) * L := (div_le_iff₀ hL_pos).1 hx_le_m
      have h1 : Real.log (q ^ m) = -(m : ℝ) * L := by
        dsimp only [L]
        rw [Real.log_pow, Real.log_inv]
        ring
      have h2 : Real.log ((1 - q) / A * ε) = -(K + Real.log ε⁻¹) := by
        dsimp only [K]
        rw [Real.log_mul (by positivity) hε.1.ne',
          Real.log_div h1q_pos.ne' hA_pos.ne', Real.log_div hA_pos.ne' h1q_pos.ne',
          Real.log_inv]
        ring
      linarith
    have hqm_le : q ^ m ≤ (1 - q) / A * ε :=
      (Real.log_le_log_iff (pow_pos hq.1 m) (mul_pos (div_pos h1q_pos hA_pos) hε.1)).1 hlog_qm
    have hqm1_le : (A / (1 - q)) * q ^ (m + 1) ≤ ε := by
      have hqm1 : q ^ (m + 1) ≤ q ^ m := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq.1.le m) hq.2.le
      calc (A / (1 - q)) * q ^ (m + 1)
          ≤ (A / (1 - q)) * q ^ m := mul_le_mul_of_nonneg_left hqm1 (by positivity)
        _ ≤ (A / (1 - q)) * ((1 - q) / A * ε) :=
            mul_le_mul_of_nonneg_left hqm_le (by positivity)
        _ = ε := by field_simp [hA_pos.ne', h1q_pos.ne']
    have hdecay_d : ∀ k : ℕ,
        √(covEigenvalue (D d) (ρ d) (APP d) (μ d) k) ≤
          A * q ^ (k + 1) * avgMinError (D d) (ρ d) (APP d) (μ d) .all 0 := by
      intro k
      rw [avgMinError_all_zero]
      exact hdecay d hd k
    have herr_m :
        avgMinError (D d) (ρ d) (APP d) (μ d) .all m ≤
          ε * criValue (D d) (ρ d) (APP d) (μ d) .nor := by
      calc avgMinError (D d) (ρ d) (APP d) (μ d) .all m
          ≤ (A / (1 - q)) * q ^ (m + 1) * avgMinError (D d) (ρ d) (APP d) (μ d) .all 0 :=
            avgMinError_all_le_of_sqrt_covEigenvalue_le (D d) (ρ d) (APP d) (μ d) hd hA hq
              hdecay_d m
        _ = (A / (1 - q)) * q ^ (m + 1) * initialError (D d) (ρ d) (APP d) (μ d) := by
            rw [avgMinError_all_zero]
        _ ≤ ε * initialError (D d) (ρ d) (APP d) (μ d) :=
            mul_le_mul_of_nonneg_right hqm1_le
              (initialError_nonneg (D d) (ρ d) (APP d) (μ d))
        _ = ε * criValue (D d) (ρ d) (APP d) (μ d) .nor := by rw [criValue_nor]
    have hcomp_le : (infoComplexity (D d) (ρ d) (APP d) (μ d) .nor .all ε : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast infoComplexity_le (D d) (ρ d) (APP d) (μ d) herr_m
    rw [Real.rpow_one]
    refine hcomp_le.trans (hm_lt.le.trans ?_)
    have hlin : x + 1 = K / L + 1 + (1 / L) * Real.log ε⁻¹ := by
      dsimp only [x]
      ring
    have hrhs : C * (Real.log ε⁻¹ + 1) =
        K / L + 1 + 1 / L + ((K + 1) / L + 1) * Real.log ε⁻¹ := by
      dsimp only [C]
      ring
    have hKL_pos : 0 ≤ K / L := by positivity
    have h1L_pos : 0 ≤ 1 / L := by positivity
    have hcoeff : (1 / L) * Real.log ε⁻¹ ≤ ((K + 1) / L + 1) * Real.log ε⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ hlog_ε
      have hsplit : (K + 1) / L = K / L + 1 / L := add_div K 1 L
      linarith
    linarith
  have hspt_all : IsExpSPT D ρ APP μ .nor .all :=
    (isExpSPT_iff D ρ APP μ .nor .all).2 ⟨C, hC_pos, 1, zero_le_one, hall_bound⟩
  have hspt_std : IsExpSPT D ρ APP μ .nor .std :=
    (isExpSPT_all_iff_std D ρ APP μ .nor).1 hspt_all
  have hexp_all : expSptExponent D ρ APP μ .nor .all ≤ 1 := by
    simpa using expSptExponent_le_ofReal D ρ APP μ zero_le_one ⟨C, hC_pos, hall_bound⟩
  have hexp_std : expSptExponent D ρ APP μ .nor .std ≤ 1 := by
    rwa [← expSptExponent_all_eq_std D ρ APP μ .nor]
  exact ⟨hspt_all, hspt_std, hexp_all, hexp_std⟩

/-- When the covariance eigenvalues satisfy both a uniform geometric upper bound across all
dimensions `d ≥ 1` and a matching geometric lower bound on at least one dimension `d₀ ≥ 1` with
strictly positive initial error, the normalized `EXP-SPT` exponents for both arbitrary continuous
linear information and standard function evaluations are equal to `1`. -/
theorem expSptExponent_nor_eq_one_of_sharp_eigenvalue_decay
    {A q : ℝ} (hA : 1 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hdecay : ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ,
      √(covEigenvalue (D d) (ρ d) (APP d) (μ d) k) ≤
        A * q ^ (k + 1) * initialError (D d) (ρ d) (APP d) (μ d))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hinit : 0 < initialError (D d₀) (ρ d₀) (APP d₀) (μ d₀))
    {B q₀ : ℝ} (hB : 0 < B) (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hsharp : ∀ k : ℕ,
      B * q₀ ^ (k + 1) * initialError (D d₀) (ρ d₀) (APP d₀) (μ d₀) ≤
        √(covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) k)) :
    expSptExponent D ρ APP μ .nor .all = 1 ∧
      expSptExponent D ρ APP μ .nor .std = 1 := by
  obtain ⟨-, -, hexp_le_one, -⟩ :=
    isExpSPT_nor_and_exponent_le_one_of_uniform_eigenvalue_decay D ρ APP μ hA hq hdecay
  have hone_le_all : 1 ≤ expSptExponent D ρ APP μ .nor .all := by
    rw [le_expSptExponent_iff]
    intro p hp ⟨C, hC, hall⟩
    suffices h1p : 1 ≤ p by
      simpa using ENNReal.ofReal_le_ofReal h1p
    by_contra hlt
    push Not at hlt
    have h1mp_pos : 0 < 1 - p := sub_pos.2 hlt
    have h1_lt_q0inv : 1 < q₀⁻¹ := (one_lt_inv₀ hq₀.1).2 hq₀.2
    set L₀ : ℝ := Real.log q₀⁻¹
    have hL₀_pos : 0 < L₀ := Real.log_pos h1_lt_q0inv
    set M : ℝ := max 2 (2 * (L₀ + 1 - Real.log B) + 1)
    set x : ℝ := max M ((2 * C * L₀) ^ (1 / (1 - p)))
    have hx_ge_M : M ≤ x := le_max_left _ _
    have hx_ge_two : 2 ≤ x := (le_max_left 2 _).trans hx_ge_M
    have hx_pos : 0 < x := by linarith
    set ε : ℝ := Real.exp (-(x - 1))
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    have hlog_ε_inv : Real.log ε⁻¹ = x - 1 := by
      dsimp only [ε]
      rw [← Real.exp_neg, neg_neg, Real.log_exp]
    have hlog_ε_add_one : Real.log ε⁻¹ + 1 = x := by linarith
    let n : ℕ := infoComplexity (D d₀) (ρ d₀) (APP d₀) (μ d₀) .nor .all ε
    have hn_err :
        avgMinError (D d₀) (ρ d₀) (APP d₀) (μ d₀) .all n ≤
          ε * initialError (D d₀) (ρ d₀) (APP d₀) (μ d₀) := by
      simpa [criValue_nor] using avgMinError_infoComplexity_le (D d₀) (ρ d₀) (APP d₀) (μ d₀)
        (nonempty_avgMinError_all_le_criValue (D d₀) (ρ d₀) (APP d₀) (μ d₀) hd₀ .nor hε_mem.1)
    have hsum_shift :
        Summable (fun k : ℕ ↦ covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) (n + k)) := by
      rw [show (fun k : ℕ ↦ covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) (n + k)) =
        fun k : ℕ ↦ covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) (k + n) from
        funext fun k ↦ congrArg _ (Nat.add_comm n k)]
      exact (summable_covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀)).comp_injective
        (add_left_injective n)
    have hlam_le_sq :
        covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) n ≤
          (avgMinError (D d₀) (ρ d₀) (APP d₀) (μ d₀) .all n) ^ 2 := by
      rw [avgMinError_all_sq_eq_tsum_covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) hd₀ n]
      simpa using hsum_shift.le_tsum 0
        (fun k _ ↦ covEigenvalue_nonneg (D d₀) (ρ d₀) (APP d₀) (μ d₀) (n + k))
    have hsqrt_le :
        √(covEigenvalue (D d₀) (ρ d₀) (APP d₀) (μ d₀) n) ≤
          avgMinError (D d₀) (ρ d₀) (APP d₀) (μ d₀) .all n :=
      (Real.sqrt_le_sqrt hlam_le_sq).trans_eq
        (Real.sqrt_sq (avgMinError_nonneg (D d₀) (ρ d₀) (APP d₀) (μ d₀) .all n))
    have hBq_le : B * q₀ ^ (n + 1) ≤ ε :=
      le_of_mul_le_mul_right ((hsharp n).trans (hsqrt_le.trans hn_err)) hinit
    have hB_inv_le : B * ε⁻¹ ≤ (q₀⁻¹) ^ (n + 1) := by
      rw [inv_pow]
      have hq_pow_pos : 0 < q₀ ^ (n + 1) := pow_pos hq₀.1 (n + 1)
      rw [le_inv_comm₀ (mul_pos hB (inv_pos.2 hε_mem.1)) hq_pow_pos]
      calc q₀ ^ (n + 1) ≤ ε / B := (le_div_iff₀' hB).2 hBq_le
        _ = (B * ε⁻¹)⁻¹ := by field_simp [hB.ne', hε_mem.1.ne']
    have hlog_low : Real.log B + (x - 1) ≤ ((n : ℝ) + 1) * L₀ := by
      have h1 := Real.log_le_log (mul_pos hB (inv_pos.2 hε_mem.1)) hB_inv_le
      rw [Real.log_mul hB.ne' (inv_pos.2 hε_mem.1).ne', hlog_ε_inv, Real.log_pow] at h1
      simpa [L₀] using h1
    have hn_upper : (n : ℝ) ≤ C * x ^ p := by
      have h := hall d₀ hd₀ ε hε_mem
      rwa [hlog_ε_add_one] at h
    have hineq1 : Real.log B + x - 1 ≤ C * L₀ * x ^ p + L₀ := by
      have hmul : ((n : ℝ) + 1) * L₀ ≤ (C * x ^ p + 1) * L₀ :=
        mul_le_mul_of_nonneg_right (by linarith) hL₀_pos.le
      linarith
    have hx_rpow_ge : 2 * C * L₀ ≤ x ^ (1 - p) := by
      have hbase_le : (2 * C * L₀) ^ (1 / (1 - p)) ≤ x := le_max_right _ _
      have hr := Real.rpow_le_rpow (by positivity) hbase_le h1mp_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mp_pos.ne',
        Real.rpow_one] at hr
      exact hr
    have hCL_le_half : C * L₀ * x ^ p ≤ x / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hx_rpow_ge (Real.rpow_pos_of_pos hx_pos p).le
      have hrpow_add : x ^ (1 - p) * x ^ p = x := by
        rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
      rw [hrpow_add] at hmul
      linarith
    have hx_gt : 2 * (L₀ + 1 - Real.log B) + 1 ≤ x :=
      (le_max_right 2 _).trans hx_ge_M
    linarith
  have hall_eq_one : expSptExponent D ρ APP μ .nor .all = 1 :=
    le_antisymm hexp_le_one hone_le_all
  exact ⟨hall_eq_one, (expSptExponent_all_eq_std D ρ APP μ .nor).symm.trans hall_eq_one⟩

/-! #### 2.3 `EXP-QPT` and `expQptExponent` -/

private lemma exists_std_exp_qpt_bound_of_all (crit : ErrorCriterion)
    {C t ω δ : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (hω : 0 < ω) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))) :
    ∃ C' > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) ≤
        C' * Real.exp (((1 + ω) * (1 + Real.log (Real.log (oversamplingScale δ) + 1)) * t) *
          (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1))) := by
  obtain ⟨C_ωδ, hC_ωδ_pos, hstd_rpow⟩ :=
    exists_infoComplexity_std_le_rpow_oversamplingScale hω hδ
  set A_δ : ℝ := oversamplingScale δ
  have h1_lt_A : 1 < A_δ := one_lt_oversamplingScale hδ
  set C₁ : ℝ := max C 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right C 1
  have hC_le_C₁ : C ≤ C₁ := le_max_left C 1
  refine ⟨C_ωδ * (2 * C₁) ^ (1 + ω), by positivity, fun d hd ε hε ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hε_scaled : ε / A_δ ∈ Set.Ioo (0 : ℝ) 1 := div_scale_mem_Ioo hε h1_lt_A
  have hlog_scaled_nonneg : 0 ≤ Real.log (Real.log (ε / A_δ)⁻¹ + 1) :=
    Real.log_nonneg (by linarith [log_inv_nonneg_of_mem_Ioo hε_scaled])
  set E_scaled : ℝ :=
    Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log (ε / A_δ)⁻¹ + 1)))
  have hE_ge_one : 1 ≤ E_scaled := by
    dsimp only [E_scaled]
    exact Real.one_le_exp (by positivity)
  have hC₁E_ge_one : 1 ≤ C₁ * E_scaled :=
    (mul_le_mul hC₁_ge_one hE_ge_one zero_le_one (by positivity)).trans_eq' (by norm_num)
  have hall_scaled :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / A_δ) : ℝ) ≤ C₁ * E_scaled :=
    (hall d hd (ε / A_δ) hε_scaled).trans
      (mul_le_mul_of_nonneg_right hC_le_C₁ (Real.exp_pos _).le)
  have hexp_le :
      E_scaled ≤
        Real.exp (t * (1 + Real.log d) *
          ((1 + Real.log (Real.log A_δ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)))) := by
    dsimp only [E_scaled]
    refine Real.exp_le_exp.2 ?_
    exact mul_le_mul_of_nonneg_left
      (one_add_log_log_div_scale_inv_add_one_le hε h1_lt_A) (by positivity)
  have hbase_le :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / A_δ) : ℝ) + 1 ≤
        2 * C₁ *
          Real.exp (t * (1 + Real.log d) *
            ((1 + Real.log (Real.log A_δ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)))) := by
    calc (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / A_δ) : ℝ) + 1
        ≤ C₁ * E_scaled + C₁ * E_scaled := add_le_add hall_scaled hC₁E_ge_one
      _ = 2 * C₁ * E_scaled := by ring
      _ ≤ 2 * C₁ *
            Real.exp (t * (1 + Real.log d) *
              ((1 + Real.log (Real.log A_δ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hstep1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
  refine hstep1.trans ?_
  have hrpow_le := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : 0 ≤ 1 + ω)
  refine (mul_le_mul_of_nonneg_left hrpow_le hC_ωδ_pos.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
  congr 1
  congr 1
  ring

/-- Exponential quasi-polynomial tractability (`IsExpQPT`) for arbitrary continuous linear
information is equivalent to exponential quasi-polynomial tractability for standard function
evaluations under any error criterion. -/
theorem isExpQPT_all_iff_std (crit : ErrorCriterion) :
    IsExpQPT D ρ APP μ crit .all ↔ IsExpQPT D ρ APP μ crit .std := by
  rw [isExpQPT_iff, isExpQPT_iff]
  refine ⟨fun ⟨C, hC, t, ht, hall⟩ ↦ ?_, fun ⟨C, hC, t, ht, hstd⟩ ↦ ?_⟩
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1_lt : 1 < oversamplingScale (1 / 2) := one_lt_oversamplingScale hhalf
    have hlog_nonneg : 0 ≤ Real.log (Real.log (oversamplingScale (1 / 2)) + 1) :=
      Real.log_nonneg (by linarith [Real.log_pos h1_lt])
    obtain ⟨C', hC', hbound⟩ :=
      exists_std_exp_qpt_bound_of_all D ρ APP μ crit hC ht zero_lt_one hhalf hall
    exact ⟨C', hC', (1 + 1) * (1 + Real.log (Real.log (oversamplingScale (1 / 2)) + 1)) * t,
      by positivity, hbound⟩
  · refine ⟨C, hC, t, ht, fun d hd ε hε ↦ ?_⟩
    exact (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1)).trans
      (hstd d hd ε hε)

/-- For every error criterion, the exponential quasi-polynomial tractability exponents for
arbitrary continuous linear information and standard function evaluations coincide in `ℝ≥0∞`. -/
theorem expQptExponent_all_eq_std (crit : ErrorCriterion) :
    expQptExponent D ρ APP μ crit .all = expQptExponent D ρ APP μ crit .std := by
  refine le_antisymm ?_ ?_
  · rw [le_expQptExponent_iff]
    intro t ht ⟨C, hC, hstd⟩
    refine expQptExponent_le_ofReal D ρ APP μ ht ⟨C, hC, fun d hd ε hε ↦ ?_⟩
    exact (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1)).trans
      (hstd d hd ε hε)
  · rw [le_expQptExponent_iff]
    intro t ht ⟨C, hC, hall⟩
    have htend := tendsto_qpt_factor_nhdsWithin_zero t
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hlog_nonneg : 0 ≤ Real.log (Real.log (oversamplingScale δ) + 1) :=
      Real.log_nonneg (by linarith [Real.log_pos (one_lt_oversamplingScale hδ)])
    have ht_pos : 0 ≤ (1 + δ) * (1 + Real.log (Real.log (oversamplingScale δ) + 1)) * t :=
      mul_nonneg (mul_nonneg (by linarith [hδ.1]) (by linarith)) ht
    obtain ⟨C', hC', hbound⟩ :=
      exists_std_exp_qpt_bound_of_all D ρ APP μ crit hC ht hδ.1 hδ hall
    exact expQptExponent_le_ofReal D ρ APP μ ht_pos ⟨C', hC', hbound⟩

/-- Combined equivalence of `IsExpQPT` under the absolute error criterion together with equality
of `expQptExponent` under both absolute and normalized error criteria. -/
theorem exp_qpt_equiv :
    (IsExpQPT D ρ APP μ .abs .all ↔ IsExpQPT D ρ APP μ .abs .std) ∧
      ∀ crit : ErrorCriterion,
        expQptExponent D ρ APP μ crit .all = expQptExponent D ρ APP μ crit .std :=
  ⟨isExpQPT_all_iff_std D ρ APP μ .abs, expQptExponent_all_eq_std D ρ APP μ⟩

/-! #### 2.4 `EXP-(s, t)-WT`, `EXP-WT`, `EXP-UWT`, and Combined Equivalence -/

/-- For every error criterion and fixed exponents `s, t > 0`, exponential `(s, t)`-weak
tractability (`IsExpSTWT`) for arbitrary continuous linear information is equivalent to
exponential `(s, t)`-weak tractability for standard function evaluations. -/
theorem isExpSTWT_all_iff_std (crit : ErrorCriterion) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsExpSTWT D ρ APP μ crit .all s t ↔ IsExpSTWT D ρ APP μ crit .std s t := by
  rw [isExpSTWT_iff_forall_pos, isExpSTWT_iff_forall_pos]
  refine ⟨fun hall η hη ↦ ?_, fun hstd η hη ↦ ?_⟩
  · obtain ⟨C₀, hC₀_pos, hstd_rpow⟩ := exists_infoComplexity_std_le_rpow_four (ω := 1) zero_lt_one
    set C : ℝ := max C₀ 1
    have hC_ge_one : 1 ≤ C := le_max_right C₀ 1
    have hC₀_le_C : C₀ ≤ C := le_max_left C₀ 1
    have h4C_gt_one : 1 < 4 * C := by linarith
    have hlog4C_pos : 0 < Real.log (4 * C) := Real.log_pos h4C_gt_one
    have h1log4_gt_one : 1 < 1 + Real.log 4 := by
      linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
    set B : ℝ := 2 * (1 + Real.log 4) ^ s
    have hB_pos : 0 < B := by positivity
    obtain ⟨M₁, hM₁⟩ := hall (η / (2 * B)) (div_pos hη (by positivity))
    set K : ℝ := 2 * Real.log (4 * C) / η + 1
    have hK_pos : 0 < K := by positivity
    set M₂ : ℝ := 2 * max (K ^ (1 / t)) (Real.exp (K ^ (1 / s)))
    refine ⟨max M₁ M₂, fun d hd ε hε hM ↦ ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hε4 : ε / 4 ∈ Set.Ioo (0 : ℝ) 1 := div_four_mem_Ioo hε
    have hlog_ε : 0 ≤ Real.log ε⁻¹ := log_inv_nonneg_of_mem_Ioo hε
    have h1log_ε_pos : 0 < 1 + Real.log ε⁻¹ := by linarith
    have h1log_ε4_pos : 0 < 1 + Real.log (ε / 4)⁻¹ := by
      linarith [log_inv_nonneg_of_mem_Ioo hε4]
    have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos h1log_ε_pos s) (Real.rpow_pos_of_pos hd_pos t)
    have hden4_pos : 0 < (1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos h1log_ε4_pos s) (Real.rpow_pos_of_pos hd_pos t)
    let m : ℕ := infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4)
    let n : ℕ := infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε
    have hn_le : (n : ℝ) ≤ 4 * C * (max (m : ℝ) 1) ^ (2 : ℕ) := by
      have h1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
      have h1plus1 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
      rw [h1plus1, Real.rpow_natCast] at h1
      have hm_step : ((m : ℝ) + 1) ^ 2 ≤ (2 * max (m : ℝ) 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (natCast_add_one_le_two_mul_max m) 2
      calc (n : ℝ)
          ≤ C₀ * ((m : ℝ) + 1) ^ 2 := h1
        _ ≤ C * (2 * max (m : ℝ) 1) ^ 2 :=
            mul_le_mul hC₀_le_C hm_step (by positivity) (by positivity)
        _ = 4 * C * (max (m : ℝ) 1) ^ 2 := by ring
    have hmax_n_le : max (n : ℝ) 1 ≤ 4 * C * (max (m : ℝ) 1) ^ (2 : ℕ) := by
      refine max_le hn_le ?_
      have hsq_ge_one : 1 ≤ (max (m : ℝ) 1) ^ (2 : ℕ) :=
        one_le_pow₀ (le_max_right (m : ℝ) 1)
      nlinarith
    have hlog_n_le :
        Real.log (max (n : ℝ) 1) ≤ Real.log (4 * C) + 2 * Real.log (max (m : ℝ) 1) := by
      have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_n_le
      have hmax_pos : 0 < max (m : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Real.log_mul (by positivity) (pow_pos hmax_pos 2).ne', Real.log_pow] at h1
      simpa using h1
    have hden4_le :
        (1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t ≤
          (1 + Real.log 4) ^ s * ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) := by
      have h1 : 1 + Real.log (ε / 4)⁻¹ ≤ (1 + Real.log 4) * (1 + Real.log ε⁻¹) := by
        linarith [log_div_four_inv_add_one_le hε]
      have hr1 : (1 + Real.log (ε / 4)⁻¹) ^ s ≤
          (1 + Real.log 4) ^ s * (1 + Real.log ε⁻¹) ^ s := by
        calc (1 + Real.log (ε / 4)⁻¹) ^ s
            ≤ ((1 + Real.log 4) * (1 + Real.log ε⁻¹)) ^ s :=
              Real.rpow_le_rpow h1log_ε4_pos.le h1 hs.le
          _ = (1 + Real.log 4) ^ s * (1 + Real.log ε⁻¹) ^ s :=
              Real.mul_rpow (by positivity) h1log_ε_pos.le
      have hr2 : (d : ℝ) ^ t ≤ (1 + Real.log 4) ^ s * (d : ℝ) ^ t :=
        le_mul_of_one_le_left (Real.rpow_pos_of_pos hd_pos t).le
          (Real.one_le_rpow h1log4_gt_one.le hs.le)
      linarith
    have hquot_split :
        Real.log (max (n : ℝ) 1) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) ≤
          Real.log (4 * C) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) +
            B * (Real.log (max (m : ℝ) 1) / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t)) := by
      have hdiv1 := div_le_div_of_nonneg_right hlog_n_le hden_pos.le
      rw [add_div] at hdiv1
      refine hdiv1.trans (add_le_add le_rfl ?_)
      have hlog_m_nonneg : 0 ≤ Real.log (max (m : ℝ) 1) :=
        Real.log_nonneg (le_max_right (m : ℝ) 1)
      have hinv_den :
          1 / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) ≤
            (1 + Real.log 4) ^ s / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t) := by
        rw [div_le_div_iff₀ hden_pos hden4_pos, one_mul]
        exact hden4_le
      calc 2 * Real.log (max (m : ℝ) 1) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)
          = 2 * Real.log (max (m : ℝ) 1) * (1 / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)) := by
            ring
        _ ≤ 2 * Real.log (max (m : ℝ) 1) *
              ((1 + Real.log 4) ^ s / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t)) :=
            mul_le_mul_of_nonneg_left hinv_den (by positivity)
        _ = B * (Real.log (max (m : ℝ) 1) / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t)) := by
            dsimp only [B]; ring
    have hterm2_lt :
        B * (Real.log (max (m : ℝ) 1) / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t)) <
          η / 2 := by
      have hM₁_le : M₁ ≤ (ε / 4)⁻¹ + (d : ℝ) := by
        have h1 : M₁ ≤ ε⁻¹ + (d : ℝ) := (le_max_left M₁ M₂).trans hM
        have hinv : (ε / 4)⁻¹ = 4 * ε⁻¹ := by ring
        have hε_inv_pos : 0 < ε⁻¹ := inv_pos.2 hε.1
        linarith
      have hall_step := hM₁ d hd (ε / 4) hε4 hM₁_le
      calc B * (Real.log (max (m : ℝ) 1) / ((1 + Real.log (ε / 4)⁻¹) ^ s + (d : ℝ) ^ t))
          < B * (η / (2 * B)) := mul_lt_mul_of_pos_left hall_step hB_pos
        _ = η / 2 := by field_simp [hB_pos.ne']
    have hden_ge_K : K ≤ (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
      have hM₂_le : M₂ ≤ ε⁻¹ + (d : ℝ) := (le_max_right M₁ M₂).trans hM
      have hor : M₂ / 2 ≤ (d : ℝ) ∨ M₂ / 2 ≤ ε⁻¹ := by
        by_contra! h
        linarith
      rcases hor with hd_big | hε_big
      · have hd_K : K ^ (1 / t) ≤ (d : ℝ) := by
          have : M₂ / 2 = max (K ^ (1 / t)) (Real.exp (K ^ (1 / s))) := by
            dsimp only [M₂]; ring
          exact (le_max_left _ _).trans (this ▸ hd_big)
        have hdt_ge : K ≤ (d : ℝ) ^ t := by
          have hr := Real.rpow_le_rpow (by positivity) hd_K ht.le
          rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hr
          exact hr
        linarith [Real.rpow_pos_of_pos h1log_ε_pos s]
      · have hε_K : Real.exp (K ^ (1 / s)) ≤ ε⁻¹ := by
          have : M₂ / 2 = max (K ^ (1 / t)) (Real.exp (K ^ (1 / s))) := by
            dsimp only [M₂]; ring
          exact (le_max_right _ _).trans (this ▸ hε_big)
        have hlog_ge : K ^ (1 / s) ≤ 1 + Real.log ε⁻¹ := by
          have hl := (Real.log_exp (K ^ (1 / s))).symm.trans_le
            (Real.log_le_log (Real.exp_pos _) hε_K)
          linarith
        have hrs_ge : K ≤ (1 + Real.log ε⁻¹) ^ s := by
          have hr := Real.rpow_le_rpow (by positivity) hlog_ge hs.le
          rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one] at hr
          exact hr
        linarith [Real.rpow_pos_of_pos hd_pos t]
    have hterm1_lt : Real.log (4 * C) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) < η / 2 := by
      have hle : Real.log (4 * C) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) ≤
          Real.log (4 * C) / K :=
        div_le_div_of_nonneg_left hlog4C_pos.le hK_pos hden_ge_K
      refine hle.trans_lt ?_
      rw [div_lt_iff₀ hK_pos]
      have hK_def : K * (η / 2) = Real.log (4 * C) + η / 2 := by
        dsimp only [K]
        field_simp [hη.ne']
      linarith
    linarith
  · obtain ⟨M, hM⟩ := hstd η hη
    refine ⟨M, fun d hd ε hε hle ↦ ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have h1log_ε_pos : 0 < 1 + Real.log ε⁻¹ := by linarith [log_inv_nonneg_of_mem_Ioo hε]
    have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos h1log_ε_pos s) (Real.rpow_pos_of_pos hd_pos t)
    have hcomp_le :
        max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) 1 ≤
          max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) 1 :=
      max_le_max_right 1
        (Nat.cast_le.2 (infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1))
    have hlog_le :
        Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) 1) ≤
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) 1) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hcomp_le
    exact (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_lt (hM d hd ε hε hle)

/-- Exponential weak tractability (`IsExpWT`) for arbitrary continuous linear information is
equivalent to exponential weak tractability for standard function evaluations under any error
criterion. -/
theorem isExpWT_all_iff_std (crit : ErrorCriterion) :
    IsExpWT D ρ APP μ crit .all ↔ IsExpWT D ρ APP μ crit .std := by
  rw [← isExpSTWT_one_one_iff_isExpWT, ← isExpSTWT_one_one_iff_isExpWT]
  exact isExpSTWT_all_iff_std D ρ APP μ crit zero_lt_one zero_lt_one

/-- Combined equivalence of `IsExpSTWT` (for all `s, t > 0`) and `IsExpWT` between arbitrary
continuous linear information and standard function evaluations under the absolute error
criterion. -/
theorem exp_stwt_and_wt_abs_equiv :
    (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
      IsExpSTWT D ρ APP μ .abs .all s t ↔ IsExpSTWT D ρ APP μ .abs .std s t) ∧
      (IsExpWT D ρ APP μ .abs .all ↔ IsExpWT D ρ APP μ .abs .std) :=
  ⟨fun _ hs _ ht ↦ isExpSTWT_all_iff_std D ρ APP μ .abs hs ht,
    isExpWT_all_iff_std D ρ APP μ .abs⟩

/-- Exponential uniform weak tractability (`IsExpUWT`) for arbitrary continuous linear information
is equivalent to exponential uniform weak tractability for standard function evaluations under any
error criterion. -/
theorem isExpUWT_all_iff_std (crit : ErrorCriterion) :
    IsExpUWT D ρ APP μ crit .all ↔ IsExpUWT D ρ APP μ crit .std := by
  rw [isExpUWT_iff_forall_isExpSTWT, isExpUWT_iff_forall_isExpSTWT]
  exact forall₂_congr fun _ hs ↦ forall₂_congr fun _ ht ↦
    isExpSTWT_all_iff_std D ρ APP μ crit hs ht

/-- Equivalence of `IsExpUWT` between arbitrary continuous linear information and standard
function evaluations under the absolute error criterion. -/
theorem isExpUWT_abs_all_iff_std :
    IsExpUWT D ρ APP μ .abs .all ↔ IsExpUWT D ρ APP μ .abs .std :=
  isExpUWT_all_iff_std D ρ APP μ .abs

/-- Full equivalence of all six exponential tractability notions (`IsExpSPT`, `IsExpPT`,
`IsExpQPT`, `IsExpWT`, `IsExpSTWT` for `s, t > 0`, and `IsExpUWT`) under the absolute error
criterion, together with equality of `expSptExponent` and `expQptExponent` under both absolute and
normalized error criteria. -/
theorem exponential_tractability_equiv :
    (IsExpSPT D ρ APP μ .abs .all ↔ IsExpSPT D ρ APP μ .abs .std) ∧
      (IsExpPT D ρ APP μ .abs .all ↔ IsExpPT D ρ APP μ .abs .std) ∧
      (IsExpQPT D ρ APP μ .abs .all ↔ IsExpQPT D ρ APP μ .abs .std) ∧
      (IsExpWT D ρ APP μ .abs .all ↔ IsExpWT D ρ APP μ .abs .std) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsExpSTWT D ρ APP μ .abs .all s t ↔ IsExpSTWT D ρ APP μ .abs .std s t) ∧
      (IsExpUWT D ρ APP μ .abs .all ↔ IsExpUWT D ρ APP μ .abs .std) ∧
      ∀ crit : ErrorCriterion,
        expSptExponent D ρ APP μ crit .all = expSptExponent D ρ APP μ crit .std ∧
          expQptExponent D ρ APP μ crit .all = expQptExponent D ρ APP μ crit .std :=
  ⟨isExpSPT_all_iff_std D ρ APP μ .abs,
    isExpPT_all_iff_std D ρ APP μ .abs,
    isExpQPT_all_iff_std D ρ APP μ .abs,
    isExpWT_all_iff_std D ρ APP μ .abs,
    fun _ hs _ ht ↦ isExpSTWT_all_iff_std D ρ APP μ .abs hs ht,
    isExpUWT_abs_all_iff_std D ρ APP μ,
    fun crit ↦ ⟨expSptExponent_all_eq_std D ρ APP μ crit,
      expQptExponent_all_eq_std D ρ APP μ crit⟩⟩

end ExponentialTractabilityResults

end Papers.arxiv_2101_05200
