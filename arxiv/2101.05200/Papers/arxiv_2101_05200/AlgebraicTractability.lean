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
# Equivalence of Algebraic Tractability Between Standard and General Linear Information

This module proves that standard function evaluations (`InfoClass.std`) and arbitrary continuous
linear information (`InfoClass.all`) are unconditionally equivalent across all algebraic
tractability notions (`ALG-SPT`, `ALG-PT`, `ALG-QPT`, `ALG-WT`, `ALG-(s, t)-WT` for `s, t > 0`,
`ALG-UWT`, and intractability) for multivariate `L_2`-approximation in the average-case setting,
and that the exponents `algSptExponent` and `algQptExponent` coincide for `.all` and `.std`,
following Lu and Wang, *On the power of standard information for tractability for
`L_2`-approximation in the average case setting* (`arXiv:2101.05200`), under standard Lean axioms:

1. **Polynomial and strong polynomial tractability**: unconditional equivalence of `IsAlgPT` and
   `IsAlgSPT` between `InfoClass.all` and `InfoClass.std`, together with equality of the strong
   polynomial tractability exponent `algSptExponent` in `ℝ≥0∞`.
2. **Quasi-polynomial tractability**: unconditional equivalence of `IsAlgQPT` between
   `InfoClass.all` and `InfoClass.std`, together with equality of the quasi-polynomial exponent
   `algQptExponent` in `ℝ≥0∞` via the limit `oversamplingScale δ → 1` as `δ → 0⁺`.
3. **Weak, `(s, t)`-weak, uniform weak tractability, and intractability**: unconditional
   equivalences of `IsAlgSTWT` (for `0 < s` and `0 < t`), `IsAlgWT`, `IsIntractable`, and
   `IsAlgUWT` between `InfoClass.all` and `InfoClass.std`.
4. **Full algebraic tractability equivalence**: combined equivalence across the entire algebraic
   tractability hierarchy and equality of both algebraic tractability exponents for general error
   criteria as well as the absolute error criterion (`ErrorCriterion.abs`).

## Main declarations

- **Polynomial and strong polynomial tractability**:
  `Papers.«arxiv-2101.05200».isAlgPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».algSptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».isAlgSPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».alg_pt_and_spt_abs_equiv`.
- **Quasi-polynomial tractability**:
  `Papers.«arxiv-2101.05200».algQptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».isAlgQPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».alg_qpt_abs_equiv`.
- **Weak, `(s, t)`-weak, uniform weak tractability, and intractability**:
  `Papers.«arxiv-2101.05200».isAlgSTWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgSTWT_abs_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgWT_abs_all_iff_std`,
  `Papers.«arxiv-2101.05200».isIntractable_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgUWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgUWT_abs_all_iff_std`.
- **Combined algebraic tractability equivalence**:
  `Papers.«arxiv-2101.05200».algebraic_tractability_equiv`,
  `Papers.«arxiv-2101.05200».algebraic_tractability_abs_equiv`.

## Source correspondence

`main.tex` (Subsection 2.3 and Section 4):

- Section 4, Theorem 4.1, `\label{4.6-0}` (lines 1172–1218):
  `Papers.«arxiv-2101.05200».isAlgPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».algSptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».isAlgSPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».alg_pt_and_spt_abs_equiv`.
- Section 4, Theorem 4.2, `\label{4.9}` (lines 1246–1301):
  `Papers.«arxiv-2101.05200».algQptExponent_all_eq_std`,
  `Papers.«arxiv-2101.05200».isAlgQPT_all_iff_std`,
  `Papers.«arxiv-2101.05200».alg_qpt_abs_equiv`.
- Section 4, Theorem 4.3 (lines 1325–1332):
  `Papers.«arxiv-2101.05200».isAlgWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgWT_abs_all_iff_std`,
  `Papers.«arxiv-2101.05200».isIntractable_all_iff_std`.
- Section 4, Theorem 4.4, `\label{4.10}` (lines 1356–1399):
  `Papers.«arxiv-2101.05200».isAlgSTWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgSTWT_abs_all_iff_std`.
- Section 4, Theorem 4.5 (lines 1401–1415):
  `Papers.«arxiv-2101.05200».isAlgUWT_all_iff_std`,
  `Papers.«arxiv-2101.05200».isAlgUWT_abs_all_iff_std`.
- Subsection 2.3, Theorem 2.3 & Corollary 2.5 (lines 681–699, 761–794, 1417–1420):
  `Papers.«arxiv-2101.05200».algebraic_tractability_equiv`,
  `Papers.«arxiv-2101.05200».algebraic_tractability_abs_equiv`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Real-Power and Asymptotic Helpers for Algebraic Tractability -/

section AlgebraicHelpers

private lemma quarter_mul_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ε / 4 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hε.1], by linarith [hε.2]⟩

private lemma div_four_rpow_neg {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    (ε / 4) ^ (-p) = (4 : ℝ) ^ p * ε ^ (-p) := by
  rw [div_eq_mul_inv, Real.mul_rpow hε.le (by norm_num),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]

private lemma one_le_rpow_neg_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 0 ≤ p) :
    1 ≤ ε ^ (-p) := by
  rw [Real.rpow_neg hε.1.le]
  exact (one_le_inv₀ (Real.rpow_pos_of_pos hε.1 p)).2 (Real.rpow_le_one hε.1.le hε.2.le hp)

private lemma rpow_sum_ge_of_inv_add_ge {s t K : ℝ} (hs : 0 < s) (ht : 0 < t) (hK : 0 < K)
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hM : 2 * max (K ^ (1 / s)) (K ^ (1 / t)) ≤ ε⁻¹ + (d : ℝ)) :
    K ≤ ε ^ (-s) + (d : ℝ) ^ t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_rpow_pos : 0 < (d : ℝ) ^ t := Real.rpow_pos_of_pos hd_pos t
  have hε_rpow_pos : 0 < ε ^ (-s) := Real.rpow_pos_of_pos hε.1 (-s)
  rcases le_total (max (K ^ (1 / s)) (K ^ (1 / t))) ε⁻¹ with hleft | hright
  · have hKs : K ^ (1 / s) ≤ ε⁻¹ := (le_max_left _ _).trans hleft
    have hpow : (K ^ (1 / s)) ^ s ≤ (ε⁻¹) ^ s :=
      Real.rpow_le_rpow (by positivity) hKs hs.le
    rw [← Real.rpow_mul hK.le, one_div_mul_cancel hs.ne', Real.rpow_one,
      Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le] at hpow
    linarith
  · have hd_ge : max (K ^ (1 / s)) (K ^ (1 / t)) ≤ (d : ℝ) := by linarith
    have hKt : K ^ (1 / t) ≤ (d : ℝ) := (le_max_right _ _).trans hd_ge
    have hpow : (K ^ (1 / t)) ^ t ≤ (d : ℝ) ^ t :=
      Real.rpow_le_rpow (by positivity) hKt ht.le
    rw [← Real.rpow_mul hK.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hpow
    linarith

end AlgebraicHelpers

/-! ### 2. Algebraic Polynomial, Strong Polynomial, and Quasi-Polynomial Tractability -/

section AlgebraicTractabilityResults

variable (D : ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d))) (ρ : ∀ d : ℕ, D d → ℝ)
  {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, TopologicalSpace.SeparableSpace (F d)]
  [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  [∀ d, FunLike (F d) (D d) ℝ]
  (APP : ∀ d, F d →L[ℝ] Lp ℝ 2 (weightedL2Measure (D d) (ρ d)))
  (μ : ∀ d, Measure (F d))
  [∀ d, IsAvgCaseL2Setting (D d) (ρ d) (APP d) (μ d)]

private lemma exists_std_poly_bound_of_all_poly_bound (crit : ErrorCriterion)
    {C₀ p q ω : ℝ} (hC₀ : 0 < C₀) (hp : 0 ≤ p) (hq : 0 ≤ q) (hω : 0 < ω)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        C₀ * (d : ℝ) ^ q * ε ^ (-p)) :
    ∃ C' > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) ≤
        C' * (d : ℝ) ^ (q * (1 + ω)) * ε ^ (-(p * (1 + ω))) := by
  obtain ⟨Cω, hCω, hstd_rpow⟩ := exists_infoComplexity_std_le_rpow_four hω
  set C₁ : ℝ := max C₀ 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  have h4p_ge_one : 1 ≤ (4 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp
  set K : ℝ := 2 * C₁ * (4 : ℝ) ^ p
  have hK_pos : 0 < K := by positivity
  refine ⟨Cω * K ^ (1 + ω), by positivity, fun d hd ε hε ↦ ?_⟩
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hd_rpow_ge_one : 1 ≤ (d : ℝ) ^ q := Real.one_le_rpow hd_one hq
  have hε_rpow_ge_one : 1 ≤ ε ^ (-p) := one_le_rpow_neg_of_mem_Ioo hε hp
  have hprod_ge_one : 1 ≤ (d : ℝ) ^ q * ε ^ (-p) :=
    one_le_mul_of_one_le_of_one_le hd_rpow_ge_one hε_rpow_ge_one
  have hall_quarter := hall d hd (ε / 4) (quarter_mul_mem_Ioo hε)
  rw [div_four_rpow_neg hε.1 p] at hall_quarter
  have hbase_le :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) + 1 ≤
        K * (d : ℝ) ^ q * ε ^ (-p) := by
    have h1 : C₀ * (d : ℝ) ^ q * ((4 : ℝ) ^ p * ε ^ (-p)) ≤
        C₁ * (4 : ℝ) ^ p * ((d : ℝ) ^ q * ε ^ (-p)) := by
      calc C₀ * (d : ℝ) ^ q * ((4 : ℝ) ^ p * ε ^ (-p))
          = C₀ * (4 : ℝ) ^ p * ((d : ℝ) ^ q * ε ^ (-p)) := by ring
        _ ≤ C₁ * (4 : ℝ) ^ p * ((d : ℝ) ^ q * ε ^ (-p)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hC₀_le (by positivity)
    have h2 : (1 : ℝ) ≤ C₁ * (4 : ℝ) ^ p * ((d : ℝ) ^ q * ε ^ (-p)) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC₁_ge_one h4p_ge_one) hprod_ge_one
    dsimp only [K]
    linarith
  have hstep1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
  have hrpow_le :
      ((infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4) : ℝ) + 1) ^ (1 + ω) ≤
        (K * (d : ℝ) ^ q * ε ^ (-p)) ^ (1 + ω) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hrpow_le hCω.le).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hK_pos.le (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_mul hε.1.le, neg_mul]
  ring

/-- Algebraic polynomial tractability (`IsAlgPT`) holds for arbitrary continuous linear
information (`InfoClass.all`) if and only if it holds for standard function evaluations
(`InfoClass.std`). -/
theorem isAlgPT_all_iff_std (crit : ErrorCriterion) :
    IsAlgPT D ρ APP μ crit .all ↔ IsAlgPT D ρ APP μ crit .std := by
  rw [isAlgPT_iff, isAlgPT_iff]
  refine ⟨fun ⟨C₀, hC₀, p, hp, q, hq, hall⟩ ↦ ?_, fun ⟨C, hC, p, hp, q, hq, hstd⟩ ↦ ?_⟩
  · obtain ⟨C', hC', hstd⟩ :=
      exists_std_poly_bound_of_all_poly_bound D ρ APP μ crit hC₀ hp hq zero_lt_one hall
    exact ⟨C', hC', p * (1 + 1), by positivity, q * (1 + 1), by positivity, hstd⟩
  · refine ⟨C, hC, p, hp, q, hq, fun d hd ε hε ↦ ?_⟩
    have hle : (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) := by
      exact_mod_cast infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1
    exact hle.trans (hstd d hd ε hε)

/-- The strong polynomial tractability exponent `algSptExponent` in `ℝ≥0∞` coincides for
arbitrary continuous linear information (`InfoClass.all`) and standard function evaluations
(`InfoClass.std`). -/
theorem algSptExponent_all_eq_std (crit : ErrorCriterion) :
    algSptExponent D ρ APP μ crit .all = algSptExponent D ρ APP μ crit .std := by
  refine le_antisymm ?_ ?_
  · rw [le_algSptExponent_iff]
    intro p hp ⟨C, hC, hstd⟩
    refine algSptExponent_le_ofReal D ρ APP μ hp ⟨C, hC, fun d hd ε hε ↦ ?_⟩
    have hle : (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) := by
      exact_mod_cast infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1
    exact hle.trans (hstd d hd ε hε)
  · rw [le_algSptExponent_iff]
    intro p hp ⟨C₀, hC₀, hall⟩
    have hall_q0 : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
          C₀ * (d : ℝ) ^ (0 : ℝ) * ε ^ (-p) := by
      intro d hd ε hε
      simpa using hall d hd ε hε
    have hbound_ω : ∀ ω : ℝ, 0 < ω →
        algSptExponent D ρ APP μ crit .std ≤ ENNReal.ofReal (p * (1 + ω)) := by
      intro ω hω
      obtain ⟨C', hC', hstd⟩ :=
        exists_std_poly_bound_of_all_poly_bound D ρ APP μ crit hC₀ hp le_rfl hω hall_q0
      refine algSptExponent_le_ofReal D ρ APP μ (by positivity) ⟨C', hC', fun d hd ε hε ↦ ?_⟩
      simpa using hstd d hd ε hε
    have htend :
        Tendsto (fun ω : ℝ ↦ ENNReal.ofReal (p * (1 + ω)))
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal p)) := by
      have hcont : Continuous (fun ω : ℝ ↦ ENNReal.ofReal (p * (1 + ω))) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall hbound_ω))

/-- Algebraic strong polynomial tractability (`IsAlgSPT`) holds for arbitrary continuous linear
information (`InfoClass.all`) if and only if it holds for standard function evaluations
(`InfoClass.std`). -/
theorem isAlgSPT_all_iff_std (crit : ErrorCriterion) :
    IsAlgSPT D ρ APP μ crit .all ↔ IsAlgSPT D ρ APP μ crit .std := by
  rw [isAlgSPT_iff_algSptExponent_lt_top, isAlgSPT_iff_algSptExponent_lt_top,
    algSptExponent_all_eq_std]

/-- For the absolute error criterion (`ErrorCriterion.abs`), `IsAlgPT` and `IsAlgSPT` are
equivalent for `InfoClass.all` and `InfoClass.std`, and the strong polynomial tractability
exponents `algSptExponent` for `.all` and `.std` are equal. -/
theorem alg_pt_and_spt_abs_equiv :
    (IsAlgPT D ρ APP μ .abs .all ↔ IsAlgPT D ρ APP μ .abs .std) ∧
      (IsAlgSPT D ρ APP μ .abs .all ↔ IsAlgSPT D ρ APP μ .abs .std) ∧
      algSptExponent D ρ APP μ .abs .all = algSptExponent D ρ APP μ .abs .std :=
  ⟨isAlgPT_all_iff_std D ρ APP μ .abs,
    isAlgSPT_all_iff_std D ρ APP μ .abs,
    algSptExponent_all_eq_std D ρ APP μ .abs⟩

private lemma exists_std_qpt_bound_of_all_qpt_bound (crit : ErrorCriterion)
    {C₀ t ω δ : ℝ} (hC₀ : 0 < C₀) (ht : 0 ≤ t) (hω : 0 < ω) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        C₀ * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))) :
    ∃ C' > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) ≤
        C' * Real.exp (((1 + ω) * (1 + Real.log (oversamplingScale δ)) * t) *
          (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
  obtain ⟨Cωδ, hCωδ, hstd_rpow⟩ := exists_infoComplexity_std_le_rpow_oversamplingScale hω hδ
  set Aδ : ℝ := oversamplingScale δ
  have hA_gt_one : 1 < Aδ := one_lt_oversamplingScale hδ
  have hA_pos : 0 < Aδ := oversamplingScale_pos hδ
  have hlogA_pos : 0 < Real.log Aδ := Real.log_pos hA_gt_one
  set C₁ : ℝ := max C₀ 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  refine ⟨Cωδ * (2 * C₁) ^ (1 + ω), by positivity, fun d hd ε hε ↦ ?_⟩
  have hεA_mem : ε / Aδ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hε.1 hA_pos, (div_lt_self hε.1 hA_gt_one).trans hε.2⟩
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hlogd_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_one
  have hlog_ε_pos : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).2 hε.2)
  have hlog_div_eq : Real.log (ε / Aδ)⁻¹ = Real.log Aδ + Real.log ε⁻¹ := by
    rw [inv_div, div_eq_mul_inv, Real.log_mul hA_pos.ne' (inv_pos.2 hε.1).ne']
  set E : ℝ := Real.exp (t * (1 + Real.log d) * (1 + Real.log (ε / Aδ)⁻¹))
  have hE_ge_one : 1 ≤ E := by
    dsimp only [E]
    refine Real.one_le_exp ?_
    rw [hlog_div_eq]
    exact mul_nonneg (mul_nonneg ht (by linarith)) (by linarith)
  have hall_scaled : (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / Aδ) : ℝ) ≤ C₀ * E :=
    hall d hd (ε / Aδ) hεA_mem
  have hbase_le :
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / Aδ) : ℝ) + 1 ≤ 2 * C₁ * E := by
    have h1 : C₀ * E ≤ C₁ * E := mul_le_mul_of_nonneg_right hC₀_le (by linarith)
    have h2 : 1 ≤ C₁ * E := one_le_mul_of_one_le_of_one_le hC₁_ge_one hE_ge_one
    linarith
  have hstep1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
  have hrpow_le :
      ((infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / Aδ) : ℝ) + 1) ^ (1 + ω) ≤
        (2 * C₁ * E) ^ (1 + ω) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have hexp_le :
      E ^ (1 + ω) ≤
        Real.exp (((1 + ω) * (1 + Real.log Aδ) * t) *
          (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
    dsimp only [E]
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    rw [hlog_div_eq]
    have hprod_log : 1 + Real.log Aδ + Real.log ε⁻¹ ≤ (1 + Real.log Aδ) * (1 + Real.log ε⁻¹) := by
      nlinarith
    have hnonneg : 0 ≤ (1 + ω) * t * (1 + Real.log (d : ℝ)) := by positivity
    calc t * (1 + Real.log (d : ℝ)) * (1 + (Real.log Aδ + Real.log ε⁻¹)) * (1 + ω)
        = (1 + ω) * t * (1 + Real.log (d : ℝ)) * (1 + Real.log Aδ + Real.log ε⁻¹) := by ring
      _ ≤ (1 + ω) * t * (1 + Real.log (d : ℝ)) * ((1 + Real.log Aδ) * (1 + Real.log ε⁻¹)) :=
          mul_le_mul_of_nonneg_left hprod_log hnonneg
      _ = ((1 + ω) * (1 + Real.log Aδ) * t) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by
          ring
  calc (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ)
      ≤ Cωδ * (2 * C₁ * E) ^ (1 + ω) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hrpow_le hCωδ.le)
    _ = Cωδ * (2 * C₁) ^ (1 + ω) * E ^ (1 + ω) := by
        rw [Real.mul_rpow (by positivity) (by linarith), mul_assoc]
    _ ≤ Cωδ * (2 * C₁) ^ (1 + ω) *
          Real.exp (((1 + ω) * (1 + Real.log Aδ) * t) *
            (1 + Real.log d) * (1 + Real.log ε⁻¹)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- The quasi-polynomial tractability exponent `algQptExponent` in `ℝ≥0∞` coincides for
arbitrary continuous linear information (`InfoClass.all`) and standard function evaluations
(`InfoClass.std`). -/
theorem algQptExponent_all_eq_std (crit : ErrorCriterion) :
    algQptExponent D ρ APP μ crit .all = algQptExponent D ρ APP μ crit .std := by
  refine le_antisymm ?_ ?_
  · rw [le_algQptExponent_iff]
    intro t ht ⟨C, hC, hstd⟩
    refine algQptExponent_le_ofReal D ρ APP μ ht ⟨C, hC, fun d hd ε hε ↦ ?_⟩
    have hle : (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) := by
      exact_mod_cast infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1
    exact hle.trans (hstd d hd ε hε)
  · rw [le_algQptExponent_iff]
    intro t ht ⟨C₀, hC₀, hall⟩
    have hbound_δ : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        algQptExponent D ρ APP μ crit .std ≤
          ENNReal.ofReal ((1 + δ) * (1 + Real.log (oversamplingScale δ)) * t) := by
      intro δ hδ
      have hlogA_pos : 0 < Real.log (oversamplingScale δ) :=
        Real.log_pos (one_lt_oversamplingScale hδ)
      have ht_star_nonneg : 0 ≤ (1 + δ) * (1 + Real.log (oversamplingScale δ)) * t :=
        mul_nonneg (mul_nonneg (by linarith [hδ.1]) (by linarith)) ht
      obtain ⟨C', hC', hstd⟩ :=
        exists_std_qpt_bound_of_all_qpt_bound D ρ APP μ crit hC₀ ht hδ.1 hδ hall
      exact algQptExponent_le_ofReal D ρ APP μ ht_star_nonneg ⟨C', hC', hstd⟩
    have hlog_tend :
        Tendsto (fun δ : ℝ ↦ Real.log (oversamplingScale δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
        tendsto_oversamplingScale_nhdsWithin_zero
    have hreal_tend :
        Tendsto (fun δ : ℝ ↦ (1 + δ) * (1 + Real.log (oversamplingScale δ)) * t)
          (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h1 : Tendsto (fun δ : ℝ ↦ 1 + δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
        (continuous_const.add continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun δ : ℝ ↦ 1 + Real.log (oversamplingScale δ))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hlog_tend
      simpa using (h1.mul h2).mul tendsto_const_nhds
    have htend :
        Tendsto (fun δ : ℝ ↦
          ENNReal.ofReal ((1 + δ) * (1 + Real.log (oversamplingScale δ)) * t))
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal t)) :=
      (ENNReal.continuous_ofReal.tendsto t).comp hreal_tend
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        algQptExponent D ρ APP μ crit .std ≤
          ENNReal.ofReal ((1 + δ) * (1 + Real.log (oversamplingScale δ)) * t) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact hbound_δ δ hδ
    exact ge_of_tendsto htend hev

/-- Algebraic quasi-polynomial tractability (`IsAlgQPT`) holds for arbitrary continuous linear
information (`InfoClass.all`) if and only if it holds for standard function evaluations
(`InfoClass.std`). -/
theorem isAlgQPT_all_iff_std (crit : ErrorCriterion) :
    IsAlgQPT D ρ APP μ crit .all ↔ IsAlgQPT D ρ APP μ crit .std := by
  rw [isAlgQPT_iff_algQptExponent_lt_top, isAlgQPT_iff_algQptExponent_lt_top,
    algQptExponent_all_eq_std]

/-- For the absolute error criterion (`ErrorCriterion.abs`), `IsAlgQPT` is equivalent for
`InfoClass.all` and `InfoClass.std`, and the quasi-polynomial tractability exponents
`algQptExponent` for `.all` and `.std` are equal. -/
theorem alg_qpt_abs_equiv :
    (IsAlgQPT D ρ APP μ .abs .all ↔ IsAlgQPT D ρ APP μ .abs .std) ∧
      algQptExponent D ρ APP μ .abs .all = algQptExponent D ρ APP μ .abs .std :=
  ⟨isAlgQPT_all_iff_std D ρ APP μ .abs, algQptExponent_all_eq_std D ρ APP μ .abs⟩

/-! ### 3. Algebraic `(s, t)`-Weak, Weak, Uniform Weak Tractability, and Intractability -/

/-- For positive parameters `0 < s` and `0 < t`, algebraic `(s, t)`-weak tractability
(`IsAlgSTWT`) holds for arbitrary continuous linear information (`InfoClass.all`) if and only if
it holds for standard function evaluations (`InfoClass.std`). -/
theorem isAlgSTWT_all_iff_std (crit : ErrorCriterion) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgSTWT D ρ APP μ crit .all s t ↔ IsAlgSTWT D ρ APP μ crit .std s t := by
  rw [isAlgSTWT_iff_forall_pos, isAlgSTWT_iff_forall_pos]
  refine ⟨fun hall η hη ↦ ?_, fun hstd η hη ↦ ?_⟩
  · obtain ⟨C₁, hC₁, hstd_rpow⟩ := exists_infoComplexity_std_le_rpow_four (ω := 1) zero_lt_one
    set C : ℝ := max C₁ 1
    have hC_ge_one : 1 ≤ C := le_max_right C₁ 1
    have hC₁_le : C₁ ≤ C := le_max_left C₁ 1
    have h4C_ge_one : 1 ≤ 4 * C := by linarith
    have hlog4C_nonneg : 0 ≤ Real.log (4 * C) := Real.log_nonneg h4C_ge_one
    have h4s_pos : 0 < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have h4s_ge_one : 1 ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
    set η₁ : ℝ := (η / 2) / (2 * (4 : ℝ) ^ s)
    obtain ⟨M₁, hM₁⟩ := hall η₁ (by positivity)
    set K : ℝ := (Real.log (4 * C) + 1) / (η / 2)
    have hK_pos : 0 < K := div_pos (by linarith) (half_pos hη)
    set M₂ : ℝ := 2 * max (K ^ (1 / s)) (K ^ (1 / t))
    refine ⟨max M₁ M₂, fun d hd ε hε hM ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hden_pos : 0 < ε ^ (-s) + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos hε.1 (-s)) (Real.rpow_pos_of_pos hd_pos t)
    set n_std := infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε
    set n_all := infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all (ε / 4)
    set m : ℝ := max (n_all : ℝ) 1
    have hm_ge_one : 1 ≤ m := le_max_right _ _
    have hm_pos : 0 < m := by linarith
    have hn_all_le_m : (n_all : ℝ) ≤ m := le_max_left _ _
    have hn_std_le : (n_std : ℝ) ≤ (4 * C) * m ^ 2 := by
      have h1 := hstd_rpow (D d) (ρ d) (APP d) (μ d) hd crit hε.1
      have hpow_eq : ((n_all : ℝ) + 1) ^ ((1 : ℝ) + 1) = ((n_all : ℝ) + 1) ^ 2 := by
        rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow_eq] at h1
      have hbase2 : (n_all : ℝ) + 1 ≤ 2 * m := by linarith
      have hsq_le : ((n_all : ℝ) + 1) ^ 2 ≤ (2 * m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase2 2
      calc (n_std : ℝ) ≤ C₁ * ((n_all : ℝ) + 1) ^ 2 := h1
        _ ≤ C * (2 * m) ^ 2 := mul_le_mul hC₁_le hsq_le (sq_nonneg _) (by positivity)
        _ = (4 * C) * m ^ 2 := by ring
    have hmax_std_le : max (n_std : ℝ) 1 ≤ (4 * C) * m ^ 2 :=
      max_le hn_std_le (one_le_mul_of_one_le_of_one_le h4C_ge_one (one_le_pow₀ hm_ge_one))
    have hlog_std_le : Real.log (max (n_std : ℝ) 1) ≤ Real.log (4 * C) + 2 * Real.log m := by
      have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_std_le
      rw [Real.log_mul (by positivity) (pow_pos hm_pos 2).ne', Real.log_pow] at hlog
      simpa using hlog
    have hden_quarter_le :
        (ε / 4) ^ (-s) + (d : ℝ) ^ t ≤ (4 : ℝ) ^ s * (ε ^ (-s) + (d : ℝ) ^ t) := by
      rw [div_four_rpow_neg hε.1 s]
      have hd_scale : (d : ℝ) ^ t ≤ (4 : ℝ) ^ s * (d : ℝ) ^ t :=
        le_mul_of_one_le_left (Real.rpow_pos_of_pos hd_pos t).le h4s_ge_one
      linarith
    have hden_quarter_pos : 0 < (ε / 4) ^ (-s) + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos (quarter_mul_mem_Ioo hε).1 (-s))
        (Real.rpow_pos_of_pos hd_pos t)
    have hterm2_scale :
        (2 * Real.log m) / (ε ^ (-s) + (d : ℝ) ^ t) ≤
          2 * (4 : ℝ) ^ s * (Real.log m / ((ε / 4) ^ (-s) + (d : ℝ) ^ t)) := by
      have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg hm_ge_one
      rw [div_le_iff₀ hden_pos]
      have h1 :
          2 * Real.log m * ((ε / 4) ^ (-s) + (d : ℝ) ^ t) ≤
            2 * Real.log m * ((4 : ℝ) ^ s * (ε ^ (-s) + (d : ℝ) ^ t)) :=
        mul_le_mul_of_nonneg_left hden_quarter_le (by positivity)
      have h2 := (le_div_iff₀ hden_quarter_pos).2 h1
      calc 2 * Real.log m
          ≤ 2 * Real.log m * ((4 : ℝ) ^ s * (ε ^ (-s) + (d : ℝ) ^ t)) /
              ((ε / 4) ^ (-s) + (d : ℝ) ^ t) := h2
        _ = 2 * (4 : ℝ) ^ s * (Real.log m / ((ε / 4) ^ (-s) + (d : ℝ) ^ t)) *
              (ε ^ (-s) + (d : ℝ) ^ t) := by ring
    have hM₁_quarter : M₁ ≤ (ε / 4)⁻¹ + (d : ℝ) := by
      have hM₁_le : M₁ ≤ ε⁻¹ + (d : ℝ) := (le_max_left M₁ M₂).trans hM
      have hinv4 : (ε / 4)⁻¹ = 4 * ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have hinv_pos : 0 < ε⁻¹ := inv_pos.2 hε.1
      linarith
    have hterm2_lt :
        2 * (4 : ℝ) ^ s * (Real.log m / ((ε / 4) ^ (-s) + (d : ℝ) ^ t)) < η / 2 := by
      have hall_lt := hM₁ d hd (ε / 4) (quarter_mul_mem_Ioo hε) hM₁_quarter
      have hmul := mul_lt_mul_of_pos_left hall_lt (show 0 < 2 * (4 : ℝ) ^ s by positivity)
      dsimp only [η₁] at hmul
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    have hK_le_den : K ≤ ε ^ (-s) + (d : ℝ) ^ t :=
      rpow_sum_ge_of_inv_add_ge hs ht hK_pos hd hε ((le_max_right M₁ M₂).trans hM)
    have hterm1_lt : Real.log (4 * C) / (ε ^ (-s) + (d : ℝ) ^ t) < η / 2 := by
      rw [div_lt_iff₀ hden_pos]
      have hK_eq : K * (η / 2) = Real.log (4 * C) + 1 :=
        div_mul_cancel₀ _ (half_pos hη).ne'
      have hK_mul : K * (η / 2) ≤ (ε ^ (-s) + (d : ℝ) ^ t) * (η / 2) :=
        mul_le_mul_of_nonneg_right hK_le_den (half_pos hη).le
      linarith
    calc Real.log (max (n_std : ℝ) 1) / (ε ^ (-s) + (d : ℝ) ^ t)
        ≤ (Real.log (4 * C) + 2 * Real.log m) / (ε ^ (-s) + (d : ℝ) ^ t) :=
          div_le_div_of_nonneg_right hlog_std_le hden_pos.le
      _ = Real.log (4 * C) / (ε ^ (-s) + (d : ℝ) ^ t) +
            (2 * Real.log m) / (ε ^ (-s) + (d : ℝ) ^ t) := add_div _ _ _
      _ ≤ Real.log (4 * C) / (ε ^ (-s) + (d : ℝ) ^ t) +
            2 * (4 : ℝ) ^ s * (Real.log m / ((ε / 4) ^ (-s) + (d : ℝ) ^ t)) :=
          add_le_add le_rfl hterm2_scale
      _ < η / 2 + η / 2 := add_lt_add hterm1_lt hterm2_lt
      _ = η := add_halves η
  · obtain ⟨M, hM⟩ := hstd η hη
    refine ⟨M, fun d hd ε hε hle ↦ ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hden_pos : 0 < ε ^ (-s) + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos hε.1 (-s)) (Real.rpow_pos_of_pos hd_pos t)
    have hcomp_le : (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) ≤
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) := by
      exact_mod_cast infoComplexity_all_le_std (D d) (ρ d) (APP d) (μ d) hd crit hε.1
    have hlog_le :
        Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .all ε : ℝ) 1) ≤
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit .std ε : ℝ) 1) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (max_le_max_right 1 hcomp_le)
    exact (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_lt (hM d hd ε hε hle)

/-- For the absolute error criterion (`ErrorCriterion.abs`) and positive parameters `0 < s` and
`0 < t`, algebraic `(s, t)`-weak tractability (`IsAlgSTWT`) is equivalent for `InfoClass.all` and
`InfoClass.std`. -/
theorem isAlgSTWT_abs_all_iff_std {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgSTWT D ρ APP μ .abs .all s t ↔ IsAlgSTWT D ρ APP μ .abs .std s t :=
  isAlgSTWT_all_iff_std D ρ APP μ .abs hs ht

/-- Algebraic weak tractability (`IsAlgWT`) holds for arbitrary continuous linear information
(`InfoClass.all`) if and only if it holds for standard function evaluations (`InfoClass.std`). -/
theorem isAlgWT_all_iff_std (crit : ErrorCriterion) :
    IsAlgWT D ρ APP μ crit .all ↔ IsAlgWT D ρ APP μ crit .std := by
  rw [← isAlgSTWT_one_one_iff_isAlgWT, ← isAlgSTWT_one_one_iff_isAlgWT]
  exact isAlgSTWT_all_iff_std D ρ APP μ crit zero_lt_one zero_lt_one

/-- For the absolute error criterion (`ErrorCriterion.abs`), algebraic weak tractability
(`IsAlgWT`) is equivalent for `InfoClass.all` and `InfoClass.std`. -/
theorem isAlgWT_abs_all_iff_std :
    IsAlgWT D ρ APP μ .abs .all ↔ IsAlgWT D ρ APP μ .abs .std :=
  isAlgWT_all_iff_std D ρ APP μ .abs

/-- Intractability (`IsIntractable`) holds for arbitrary continuous linear information
(`InfoClass.all`) if and only if it holds for standard function evaluations (`InfoClass.std`). -/
theorem isIntractable_all_iff_std (crit : ErrorCriterion) :
    IsIntractable D ρ APP μ crit .all ↔ IsIntractable D ρ APP μ crit .std := by
  rw [isIntractable_iff, isIntractable_iff, isAlgWT_all_iff_std]

/-- Algebraic uniform weak tractability (`IsAlgUWT`) holds for arbitrary continuous linear
information (`InfoClass.all`) if and only if it holds for standard function evaluations
(`InfoClass.std`). -/
theorem isAlgUWT_all_iff_std (crit : ErrorCriterion) :
    IsAlgUWT D ρ APP μ crit .all ↔ IsAlgUWT D ρ APP μ crit .std := by
  rw [isAlgUWT_iff_forall_isAlgSTWT, isAlgUWT_iff_forall_isAlgSTWT]
  exact forall₂_congr fun _ hs ↦ forall₂_congr fun _ ht ↦
    isAlgSTWT_all_iff_std D ρ APP μ crit hs ht

/-- For the absolute error criterion (`ErrorCriterion.abs`), algebraic uniform weak tractability
(`IsAlgUWT`) is equivalent for `InfoClass.all` and `InfoClass.std`. -/
theorem isAlgUWT_abs_all_iff_std :
    IsAlgUWT D ρ APP μ .abs .all ↔ IsAlgUWT D ρ APP μ .abs .std :=
  isAlgUWT_all_iff_std D ρ APP μ .abs

/-! ### 4. Combined Algebraic Tractability Equivalence -/

/-- Complete equivalence of the algebraic tractability hierarchy (`IsAlgSPT`, `IsAlgPT`,
`IsAlgQPT`, `IsAlgWT`, `IsAlgSTWT` for `s, t > 0`, and `IsAlgUWT`) and equality of the strong
polynomial and quasi-polynomial tractability exponents (`algSptExponent` and `algQptExponent`)
between `InfoClass.all` and `InfoClass.std` for any error criterion `crit`. -/
theorem algebraic_tractability_equiv (crit : ErrorCriterion) :
    (IsAlgSPT D ρ APP μ crit .all ↔ IsAlgSPT D ρ APP μ crit .std) ∧
      (IsAlgPT D ρ APP μ crit .all ↔ IsAlgPT D ρ APP μ crit .std) ∧
      (IsAlgQPT D ρ APP μ crit .all ↔ IsAlgQPT D ρ APP μ crit .std) ∧
      (IsAlgWT D ρ APP μ crit .all ↔ IsAlgWT D ρ APP μ crit .std) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsAlgSTWT D ρ APP μ crit .all s t ↔ IsAlgSTWT D ρ APP μ crit .std s t) ∧
      (IsAlgUWT D ρ APP μ crit .all ↔ IsAlgUWT D ρ APP μ crit .std) ∧
      algSptExponent D ρ APP μ crit .all = algSptExponent D ρ APP μ crit .std ∧
      algQptExponent D ρ APP μ crit .all = algQptExponent D ρ APP μ crit .std :=
  ⟨isAlgSPT_all_iff_std D ρ APP μ crit,
    isAlgPT_all_iff_std D ρ APP μ crit,
    isAlgQPT_all_iff_std D ρ APP μ crit,
    isAlgWT_all_iff_std D ρ APP μ crit,
    fun _ hs _ ht ↦ isAlgSTWT_all_iff_std D ρ APP μ crit hs ht,
    isAlgUWT_all_iff_std D ρ APP μ crit,
    algSptExponent_all_eq_std D ρ APP μ crit,
    algQptExponent_all_eq_std D ρ APP μ crit⟩

/-- Complete equivalence of the algebraic tractability hierarchy (`IsAlgSPT`, `IsAlgPT`,
`IsAlgQPT`, `IsAlgWT`, `IsAlgSTWT` for `s, t > 0`, and `IsAlgUWT`) and equality of the strong
polynomial and quasi-polynomial tractability exponents (`algSptExponent` and `algQptExponent`)
between `InfoClass.all` and `InfoClass.std` for the absolute error criterion
(`ErrorCriterion.abs`). -/
theorem algebraic_tractability_abs_equiv :
    (IsAlgSPT D ρ APP μ .abs .all ↔ IsAlgSPT D ρ APP μ .abs .std) ∧
      (IsAlgPT D ρ APP μ .abs .all ↔ IsAlgPT D ρ APP μ .abs .std) ∧
      (IsAlgQPT D ρ APP μ .abs .all ↔ IsAlgQPT D ρ APP μ .abs .std) ∧
      (IsAlgWT D ρ APP μ .abs .all ↔ IsAlgWT D ρ APP μ .abs .std) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsAlgSTWT D ρ APP μ .abs .all s t ↔ IsAlgSTWT D ρ APP μ .abs .std s t) ∧
      (IsAlgUWT D ρ APP μ .abs .all ↔ IsAlgUWT D ρ APP μ .abs .std) ∧
      algSptExponent D ρ APP μ .abs .all = algSptExponent D ρ APP μ .abs .std ∧
      algQptExponent D ρ APP μ .abs .all = algQptExponent D ρ APP μ .abs .std :=
  algebraic_tractability_equiv D ρ APP μ .abs

end AlgebraicTractabilityResults

end Papers.arxiv_2101_05200
