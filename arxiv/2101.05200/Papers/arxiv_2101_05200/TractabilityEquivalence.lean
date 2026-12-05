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

public import Papers.arxiv_2101_05200.AlgebraicTractability
public import Papers.arxiv_2101_05200.ExponentialTractability
public import Papers.arxiv_2101_05200.Witnesses

/-!
# Full Tractability Equivalence and Intended-Domain Witness Verification

This module unifies the unconditional equivalences between standard function evaluations
(`InfoClass.std`) and arbitrary continuous linear information (`InfoClass.all`) across the entire
algebraic and exponential tractability hierarchies and all four tractability exponents, and
verifies joint intended-domain non-vacuity, exponent sharpness, and intractability on concrete
infinite-dimensional Gaussian cosine processes on `C([0, 1]^d, ℝ)`, following Lu and Wang, *On
the power of standard information for tractability for `L_2`-approximation in the average case
setting* (`arXiv:2101.05200`), under standard Lean axioms:

1. **Full algebraic and exponential tractability equivalence**: for any multivariate problem
   family satisfying `IsAvgCaseL2Setting` and any error criterion `crit : ErrorCriterion` (`ABS`
   or `NOR`), all six algebraic tractability notions (`IsAlgSPT`, `IsAlgPT`, `IsAlgQPT`,
   `IsAlgWT`, `IsAlgSTWT` for `s, t > 0`, `IsAlgUWT`) and all six exponential tractability
   notions (`IsExpSPT`, `IsExpPT`, `IsExpQPT`, `IsExpWT`, `IsExpSTWT` for `s, t > 0`, `IsExpUWT`)
   are unconditionally equivalent between `InfoClass.all` and `InfoClass.std`, and all four
   strong polynomial and quasi-polynomial exponents (`algSptExponent`, `algQptExponent`,
   `expSptExponent`, `expQptExponent`) coincide for `.all` and `.std`.
2. **Positive exponentially tractable unit-cube Gaussian witness (`expCosineGaussianMeasure`)**:
   on the infinite-dimensional Banach space `UnitCubeContinuousSpace d = C([0, 1]^d, ℝ)` with
   nondegenerate Gaussian measure (`ker covOp = ⊥`), both `IsExpSPT` and `IsAlgSPT` hold for all
   error criteria and information classes, with exact exponents `expSptExponent = 1` (for both
   `.nor` and `.abs`) and `algSptExponent = 0`.
3. **Negative intractable unit-cube Gaussian witness (`flatBlockGaussianMeasure`)**: on the same
   infinite-dimensional function space `C([0, 1]^d, ℝ)` with `2^d` unit covariance eigenvalues and
   trivial covariance kernel (`ker covOp = ⊥`), the problem is intractable (`IsIntractable`) and
   fails exponential weak tractability (`¬ IsExpWT`) for every error criterion and information
   class.

## Main declarations

- **Full tractability and exponent equivalence**:
  `Papers.«arxiv-2101.05200».full_tractability_equiv_all_std`.
- **Exponentially tractable unit-cube witness and sharp exponents**:
  `Papers.«arxiv-2101.05200».expSptExponent_nor_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».expSptExponent_abs_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».isExpSPT_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».algSptExponent_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».isAlgSPT_expCosineGaussianMeasure`.
- **Intractable flat-block unit-cube witness**:
  `Papers.«arxiv-2101.05200».isIntractable_flatBlockGaussianMeasure`,
  `Papers.«arxiv-2101.05200».not_isExpWT_flatBlockGaussianMeasure`.

## Source correspondence

`main.tex` (Subsection 2.2, Subsection 2.3, and Section 5):

- Subsection 2.3, Corollary 2.5 (lines 761–794):
  `Papers.«arxiv-2101.05200».full_tractability_equiv_all_std`.
- Subsection 2.2, `\label{2.7}`–`\label{2.10}` (lines 454–570) and Section 5, Remark 5.3,
  `\label{5.01}` (lines 1425–1452, 1561–1575):
  `Papers.«arxiv-2101.05200».expSptExponent_nor_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».expSptExponent_abs_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».isExpSPT_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».algSptExponent_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».isAlgSPT_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».isIntractable_flatBlockGaussianMeasure`,
  `Papers.«arxiv-2101.05200».not_isExpWT_flatBlockGaussianMeasure`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory Real

/-! ### 1. Full Equivalence of Algebraic and Exponential Tractability -/

section FullTractabilityEquivalence

variable (D : ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d))) (ρ : ∀ d : ℕ, D d → ℝ)
  {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, TopologicalSpace.SeparableSpace (F d)]
  [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  [∀ d, FunLike (F d) (D d) ℝ]
  (APP : ∀ d, F d →L[ℝ] Lp ℝ 2 (weightedL2Measure (D d) (ρ d)))
  (μ : ∀ d, Measure (F d))
  [∀ d, IsAvgCaseL2Setting (D d) (ρ d) (APP d) (μ d)]

/-- For every multivariate average-case `L_2`-approximation problem family and every error
criterion `crit` (absolute or normalized), standard function evaluations (`InfoClass.std`) and
arbitrary continuous linear information (`InfoClass.all`) are unconditionally equivalent across
all six algebraic tractability notions (`IsAlgSPT`, `IsAlgPT`, `IsAlgQPT`, `IsAlgWT`, `IsAlgSTWT`
for `s, t > 0`, and `IsAlgUWT`) and all six exponential tractability notions (`IsExpSPT`,
`IsExpPT`, `IsExpQPT`, `IsExpWT`, `IsExpSTWT` for `s, t > 0`, and `IsExpUWT`), and all four
strong polynomial and quasi-polynomial tractability exponents (`algSptExponent`,
`algQptExponent`, `expSptExponent`, and `expQptExponent`) coincide for `.all` and `.std`. -/
theorem full_tractability_equiv_all_std (crit : ErrorCriterion) :
    (IsAlgSPT D ρ APP μ crit .all ↔ IsAlgSPT D ρ APP μ crit .std) ∧
      (IsAlgPT D ρ APP μ crit .all ↔ IsAlgPT D ρ APP μ crit .std) ∧
      (IsAlgQPT D ρ APP μ crit .all ↔ IsAlgQPT D ρ APP μ crit .std) ∧
      (IsAlgWT D ρ APP μ crit .all ↔ IsAlgWT D ρ APP μ crit .std) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsAlgSTWT D ρ APP μ crit .all s t ↔ IsAlgSTWT D ρ APP μ crit .std s t) ∧
      (IsAlgUWT D ρ APP μ crit .all ↔ IsAlgUWT D ρ APP μ crit .std) ∧
      (IsExpSPT D ρ APP μ crit .all ↔ IsExpSPT D ρ APP μ crit .std) ∧
      (IsExpPT D ρ APP μ crit .all ↔ IsExpPT D ρ APP μ crit .std) ∧
      (IsExpQPT D ρ APP μ crit .all ↔ IsExpQPT D ρ APP μ crit .std) ∧
      (IsExpWT D ρ APP μ crit .all ↔ IsExpWT D ρ APP μ crit .std) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsExpSTWT D ρ APP μ crit .all s t ↔ IsExpSTWT D ρ APP μ crit .std s t) ∧
      (IsExpUWT D ρ APP μ crit .all ↔ IsExpUWT D ρ APP μ crit .std) ∧
      algSptExponent D ρ APP μ crit .all = algSptExponent D ρ APP μ crit .std ∧
      algQptExponent D ρ APP μ crit .all = algQptExponent D ρ APP μ crit .std ∧
      expSptExponent D ρ APP μ crit .all = expSptExponent D ρ APP μ crit .std ∧
      expQptExponent D ρ APP μ crit .all = expQptExponent D ρ APP μ crit .std :=
  ⟨isAlgSPT_all_iff_std D ρ APP μ crit,
    isAlgPT_all_iff_std D ρ APP μ crit,
    isAlgQPT_all_iff_std D ρ APP μ crit,
    isAlgWT_all_iff_std D ρ APP μ crit,
    fun _ hs _ ht ↦ isAlgSTWT_all_iff_std D ρ APP μ crit hs ht,
    isAlgUWT_all_iff_std D ρ APP μ crit,
    isExpSPT_all_iff_std D ρ APP μ crit,
    isExpPT_all_iff_std D ρ APP μ crit,
    isExpQPT_all_iff_std D ρ APP μ crit,
    isExpWT_all_iff_std D ρ APP μ crit,
    fun _ hs _ ht ↦ isExpSTWT_all_iff_std D ρ APP μ crit hs ht,
    isExpUWT_all_iff_std D ρ APP μ crit,
    algSptExponent_all_eq_std D ρ APP μ crit,
    algQptExponent_all_eq_std D ρ APP μ crit,
    expSptExponent_all_eq_std D ρ APP μ crit,
    expQptExponent_all_eq_std D ρ APP μ crit⟩

end FullTractabilityEquivalence

/-! ### 2. Cross-Hierarchy Comparison Helpers -/

section CrossHierarchyHelpers

variable (D : ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d))) (ρ : ∀ d : ℕ, D d → ℝ)
  {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)]
  [∀ d, FunLike (F d) (D d) ℝ] [∀ d, IsLinearFunctionSpace (F d) (D d)]
  [∀ d, MeasurableSpace (F d)]
  (APP : ∀ d, F d →L[ℝ] Lp ℝ 2 (weightedL2Measure (D d) (ρ d)))
  (μ : ∀ d, Measure (F d))

private lemma log_inv_add_one_rpow_le_rpow_neg {ε p δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) :
    (Real.log ε⁻¹ + 1) ^ p ≤ (1 / (δ / max p 1) + 1) ^ (max p 1) * ε ^ (-δ) := by
  set q : ℝ := max p 1
  have hq_ge_one : 1 ≤ q := le_max_right p 1
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  have hp_le_q : p ≤ q := le_max_left p 1
  set η : ℝ := δ / q
  have hη_pos : 0 < η := div_pos hδ hq_pos
  have hε_inv_gt_one : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).2 hε.2
  have hε_inv_pos : 0 < ε⁻¹ := zero_lt_one.trans hε_inv_gt_one
  have hlog_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hε_inv_gt_one.le
  have hpow_mono : (Real.log ε⁻¹ + 1) ^ p ≤ (Real.log ε⁻¹ + 1) ^ q :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le_q
  have hlog_le : Real.log ε⁻¹ ≤ (1 / η) * (ε⁻¹) ^ η := by
    have hrpos : 0 < (ε⁻¹) ^ η := Real.rpow_pos_of_pos hε_inv_pos η
    have hsub := Real.log_le_sub_one_of_pos hrpos
    rw [Real.log_rpow hε_inv_pos η] at hsub
    have hmul_le : η * Real.log ε⁻¹ ≤ (ε⁻¹) ^ η := by linarith
    exact ((le_div_iff₀' hη_pos).2 hmul_le).trans_eq (one_div_mul_eq_div η ((ε⁻¹) ^ η)).symm
  have hone_le : 1 ≤ (ε⁻¹) ^ η := Real.one_le_rpow hε_inv_gt_one.le hη_pos.le
  have hsum_le : Real.log ε⁻¹ + 1 ≤ (1 / η + 1) * (ε⁻¹) ^ η := by linarith
  have hrpow_le :
      (Real.log ε⁻¹ + 1) ^ q ≤ ((1 / η + 1) * (ε⁻¹) ^ η) ^ q :=
    Real.rpow_le_rpow (by linarith) hsum_le hq_pos.le
  refine hpow_mono.trans (hrpow_le.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε_inv_pos.le,
    div_mul_cancel₀ δ hq_pos.ne', Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]

private lemma algSptExponent_eq_zero_of_isExpSPT {crit : ErrorCriterion} {Λ : InfoClass}
    (h : IsExpSPT D ρ APP μ crit Λ) :
    algSptExponent D ρ APP μ crit Λ = 0 := by
  obtain ⟨C, hC, p, -, hbound⟩ := (isExpSPT_iff D ρ APP μ crit Λ).1 h
  refine nonpos_iff_eq_zero.1 ?_
  have htend : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  set K : ℝ := (1 / (δ / max p 1) + 1) ^ (max p 1)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hq_pos : 0 < max p 1 := lt_of_lt_of_le zero_lt_one (le_max_right p 1)
    have hη_pos : 0 < δ / max p 1 := div_pos hδ hq_pos
    positivity
  refine algSptExponent_le_ofReal D ρ APP μ hδ.le ⟨C * K, mul_pos hC hK_pos, fun d hd ε hε ↦ ?_⟩
  calc (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ)
      ≤ C * (Real.log ε⁻¹ + 1) ^ p := hbound d hd ε hε
    _ ≤ C * (K * ε ^ (-δ)) :=
        mul_le_mul_of_nonneg_left (log_inv_add_one_rpow_le_rpow_neg hε hδ) hC.le
    _ = (C * K) * ε ^ (-δ) := by ring

private lemma isAlgWT_of_isExpWT {crit : ErrorCriterion} {Λ : InfoClass}
    (h : IsExpWT D ρ APP μ crit Λ) :
    IsAlgWT D ρ APP μ crit Λ := by
  rw [isAlgWT_iff_forall_pos]
  rw [isExpWT_iff_forall_pos] at h
  intro η hη
  obtain ⟨M, hM⟩ := h η hη
  refine ⟨M, fun d hd ε hε hle ↦ ?_⟩
  have hε_inv_pos : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hlog_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hden_exp_pos : 0 < 1 + Real.log ε⁻¹ + (d : ℝ) := by linarith
  have hlog_le_inv : 1 + Real.log ε⁻¹ ≤ ε⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos hε_inv_pos]
  have hden_le : 1 + Real.log ε⁻¹ + (d : ℝ) ≤ ε⁻¹ + (d : ℝ) := by linarith
  have hnum_nonneg :
      0 ≤ Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) :=
    Real.log_nonneg (le_max_right _ _)
  exact (div_le_div_of_nonneg_left hnum_nonneg hden_exp_pos hden_le).trans_lt (hM d hd ε hε hle)

end CrossHierarchyHelpers

/-! ### 3. Exponentially Tractable Unit-Cube Gaussian Witness (`expCosineGaussianMeasure`) -/

section ExpCosineWitnessTractability

private lemma infoComplexity_nor_eq_abs_mul_expCosineGaussianMeasure {d : ℕ} (hd : 1 ≤ d)
    (Λ : InfoClass) (ε : ℝ) :
    infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (expCosineGaussianMeasure d) .nor Λ ε =
      infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (expCosineGaussianMeasure d) .abs Λ (ε * √(1 / 15)) := by
  rw [infoComplexity_def, infoComplexity_def, criValue_nor, criValue_abs,
    initialError_expCosineGaussianMeasure hd, mul_one]

/-- On the infinite-dimensional unit-cube continuous-function space `C([0, 1]^d, ℝ)` equipped with
the nondegenerate exponentially-decaying Gaussian cosine measure `expCosineGaussianMeasure`, the
normalized `EXP-SPT` exponent equals `1` for both arbitrary continuous linear information and
standard function evaluations. -/
theorem expSptExponent_nor_expCosineGaussianMeasure (Λ : InfoClass) :
    expSptExponent unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure .nor Λ =
      1 := by
  have hboth := expSptExponent_nor_eq_one_of_sharp_eigenvalue_decay
    unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure
    (A := √15) (q := 4⁻¹)
    (Real.le_sqrt_of_sq_le (by norm_num))
    ⟨by norm_num, by norm_num⟩
    (fun _ hd k ↦ (sqrt_covEigenvalue_expCosineGaussianMeasure hd k).le)
    (d₀ := 1) le_rfl
    (by rw [initialError_expCosineGaussianMeasure le_rfl]; positivity)
    (B := √15) (q₀ := 4⁻¹)
    (by positivity)
    ⟨by norm_num, by norm_num⟩
    (fun k ↦ (sqrt_covEigenvalue_expCosineGaussianMeasure le_rfl k).ge)
  cases Λ with
  | all => exact hboth.1
  | std => exact hboth.2

/-- On the infinite-dimensional unit-cube continuous-function space `C([0, 1]^d, ℝ)` equipped with
the nondegenerate exponentially-decaying Gaussian cosine measure `expCosineGaussianMeasure`, the
absolute `EXP-SPT` exponent equals `1` for both arbitrary continuous linear information and
standard function evaluations. -/
theorem expSptExponent_abs_expCosineGaussianMeasure (Λ : InfoClass) :
    expSptExponent unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure .abs Λ =
      1 := by
  have hall_eq :
      expSptExponent unitCubeDomain unitCubeDensity unitCubeAPP
          expCosineGaussianMeasure .abs .all =
        expSptExponent unitCubeDomain unitCubeDensity unitCubeAPP
          expCosineGaussianMeasure .nor .all := by
    refine le_antisymm ?_ ?_
    · rw [le_expSptExponent_iff]
      intro p hp ⟨C, hC, hnor⟩
      refine expSptExponent_le_ofReal unitCubeDomain unitCubeDensity unitCubeAPP
        expCosineGaussianMeasure hp ⟨C, hC, fun d hd ε hε ↦ ?_⟩
      let n := infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (expCosineGaussianMeasure d) .nor .all ε
      have hn_err :
          avgMinError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
              (expCosineGaussianMeasure d) .all n ≤
            ε * criValue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
              (expCosineGaussianMeasure d) .abs := by
        have h1 := avgMinError_infoComplexity_le (unitCubeDomain d) (unitCubeDensity d)
          (unitCubeAPP d) (expCosineGaussianMeasure d)
          (nonempty_avgMinError_all_le_criValue (unitCubeDomain d) (unitCubeDensity d)
            (unitCubeAPP d) (expCosineGaussianMeasure d) hd .nor hε.1)
        have hinit_le_one : √(1 / 15 : ℝ) ≤ 1 := by
          calc √(1 / 15 : ℝ) ≤ √1 := Real.sqrt_le_sqrt (by norm_num)
            _ = 1 := Real.sqrt_one
        rw [criValue_nor, initialError_expCosineGaussianMeasure hd] at h1
        rw [criValue_abs, mul_one]
        exact h1.trans (mul_le_of_le_one_right hε.1.le hinit_le_one)
      have hcomp_le :
          (infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
              (expCosineGaussianMeasure d) .abs .all ε : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast infoComplexity_le (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (expCosineGaussianMeasure d) hn_err
      exact hcomp_le.trans (hnor d hd ε hε)
    · rw [le_expSptExponent_iff]
      intro p hp ⟨C, hC, habs⟩
      set c : ℝ := √(1 / 15)
      have hc_pos : 0 < c := by positivity
      have hc_lt_one : c < 1 := by
        calc √(1 / 15 : ℝ) < √1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 1 := Real.sqrt_one
      have hc_inv_gt_one : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).2 hc_lt_one
      have hlog_c_pos : 0 < Real.log c⁻¹ := Real.log_pos hc_inv_gt_one
      set K : ℝ := (1 + Real.log c⁻¹) ^ p
      have hK_pos : 0 < K := by positivity
      refine expSptExponent_le_ofReal unitCubeDomain unitCubeDensity unitCubeAPP
        expCosineGaussianMeasure hp ⟨C * K, mul_pos hC hK_pos, fun d hd ε hε ↦ ?_⟩
      have hεc_mem : ε * c ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hε.1 hc_pos,
          (mul_lt_mul'' hε.2 hc_lt_one hε.1.le hc_pos.le).trans_eq (by norm_num)⟩
      rw [infoComplexity_nor_eq_abs_mul_expCosineGaussianMeasure hd .all ε]
      have hlog_ε : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)
      have hlog_mul : Real.log (ε * c)⁻¹ + 1 ≤ (1 + Real.log c⁻¹) * (Real.log ε⁻¹ + 1) := by
        rw [mul_inv_rev, Real.log_mul (inv_pos.2 hc_pos).ne' (inv_pos.2 hε.1).ne']
        nlinarith
      have hrpow_le : (Real.log (ε * c)⁻¹ + 1) ^ p ≤ K * (Real.log ε⁻¹ + 1) ^ p := by
        calc (Real.log (ε * c)⁻¹ + 1) ^ p
            ≤ ((1 + Real.log c⁻¹) * (Real.log ε⁻¹ + 1)) ^ p :=
              Real.rpow_le_rpow
                (by linarith [Real.log_nonneg ((one_le_inv₀ hεc_mem.1).2 hεc_mem.2.le)])
                hlog_mul hp
          _ = K * (Real.log ε⁻¹ + 1) ^ p :=
              Real.mul_rpow (by positivity) (by linarith)
      calc (infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
              (expCosineGaussianMeasure d) .abs .all (ε * c) : ℝ)
          ≤ C * (Real.log (ε * c)⁻¹ + 1) ^ p := habs d hd (ε * c) hεc_mem
        _ ≤ C * (K * (Real.log ε⁻¹ + 1) ^ p) := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = (C * K) * (Real.log ε⁻¹ + 1) ^ p := by ring
  have hall_one :
      expSptExponent unitCubeDomain unitCubeDensity unitCubeAPP
          expCosineGaussianMeasure .abs .all = 1 :=
    hall_eq.trans (expSptExponent_nor_expCosineGaussianMeasure .all)
  cases Λ with
  | all => exact hall_one
  | std =>
    exact (expSptExponent_all_eq_std unitCubeDomain unitCubeDensity unitCubeAPP
      expCosineGaussianMeasure .abs).symm.trans hall_one

/-- The infinite-dimensional unit-cube Gaussian cosine process `expCosineGaussianMeasure`
satisfies exponential strong polynomial tractability (`IsExpSPT`) for every error criterion and
every information class. -/
theorem isExpSPT_expCosineGaussianMeasure (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpSPT unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure crit Λ := by
  rw [isExpSPT_iff_expSptExponent_lt_top]
  cases crit with
  | abs =>
    rw [expSptExponent_abs_expCosineGaussianMeasure]
    exact ENNReal.one_lt_top
  | nor =>
    rw [expSptExponent_nor_expCosineGaussianMeasure]
    exact ENNReal.one_lt_top

/-- On `expCosineGaussianMeasure`, the algebraic strong polynomial tractability exponent
`algSptExponent` equals `0` for every error criterion and every information class. -/
theorem algSptExponent_expCosineGaussianMeasure (crit : ErrorCriterion) (Λ : InfoClass) :
    algSptExponent unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure crit Λ =
      0 :=
  algSptExponent_eq_zero_of_isExpSPT unitCubeDomain unitCubeDensity unitCubeAPP
    expCosineGaussianMeasure (isExpSPT_expCosineGaussianMeasure crit Λ)

/-- The infinite-dimensional unit-cube Gaussian cosine process `expCosineGaussianMeasure`
satisfies algebraic strong polynomial tractability (`IsAlgSPT`) for every error criterion and
every information class. -/
theorem isAlgSPT_expCosineGaussianMeasure (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgSPT unitCubeDomain unitCubeDensity unitCubeAPP expCosineGaussianMeasure crit Λ := by
  rw [isAlgSPT_iff_algSptExponent_lt_top, algSptExponent_expCosineGaussianMeasure]
  exact ENNReal.zero_lt_top

end ExpCosineWitnessTractability

/-! ### 4. Intractable Flat-Block Unit-Cube Gaussian Witness (`flatBlockGaussianMeasure`) -/

section FlatBlockWitnessIntractability

private lemma two_pow_pred_lt_infoComplexity_flatBlockGaussianMeasure {d : ℕ} (hd : 2 ≤ d)
    (crit : ErrorCriterion) :
    2 ^ (d - 1) <
      infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (flatBlockGaussianMeasure d) crit .all (1 / 2) := by
  have hd1 : 1 ≤ d := by omega
  let n := infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (flatBlockGaussianMeasure d) crit .all (1 / 2)
  by_contra! hn_le
  have hsum_shift :
      Summable (fun k : ℕ ↦
        covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) (n + k)) := by
    rw [show (fun k : ℕ ↦ covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) (n + k)) =
        fun k : ℕ ↦ covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) (k + n) from
      funext fun k ↦ congrArg _ (Nat.add_comm n k)]
    exact (summable_covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d)).comp_injective (add_left_injective n)
  have hpow_split : 2 ^ (d - 1) + 2 ^ (d - 1) = 2 ^ d := by
    have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd1).symm
    conv_rhs => rw [hd_eq, pow_succ]
    omega
  have hsum_ge :
      (2 : ℝ) ^ (d - 1) ≤
        (avgMinError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) .all n) ^ 2 := by
    rw [avgMinError_all_sq_eq_tsum_covEigenvalue (unitCubeDomain d) (unitCubeDensity d)
      (unitCubeAPP d) (flatBlockGaussianMeasure d) hd1 n]
    have hfin_le := hsum_shift.sum_le_tsum (Finset.range (2 ^ (d - 1))) fun k _ ↦
      covEigenvalue_nonneg (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (flatBlockGaussianMeasure d) (n + k)
    have hfin_eq :
        (∑ k ∈ Finset.range (2 ^ (d - 1)),
            covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
              (flatBlockGaussianMeasure d) (n + k)) =
          (2 : ℝ) ^ (d - 1) := by
      have hcongr : ∀ k ∈ Finset.range (2 ^ (d - 1)),
          covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
            (flatBlockGaussianMeasure d) (n + k) = 1 := by
        intro k hk
        have hk_lt : k < 2 ^ (d - 1) := Finset.mem_range.1 hk
        exact covEigenvalue_flatBlockGaussianMeasure_of_lt hd1 (by omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_cast
    linarith
  have herr_le :
      avgMinError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) .all n ≤
        (1 / 2) * criValue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) crit :=
    avgMinError_infoComplexity_le (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d)
      (nonempty_avgMinError_all_le_criValue (unitCubeDomain d) (unitCubeDensity d)
        (unitCubeAPP d) (flatBlockGaussianMeasure d) hd1 crit (by norm_num))
  have herr_sq_le :
      (avgMinError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) .all n) ^ 2 ≤
        (1 / 4) * (criValue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) crit) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (avgMinError_nonneg (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (flatBlockGaussianMeasure d) .all n) herr_le 2
    linarith
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ d - 1 by omega)
  cases crit with
  | abs =>
    rw [criValue_abs] at herr_sq_le
    linarith
  | nor =>
    rw [criValue_nor, initialError_sq] at herr_sq_le
    have hinit_le := (initialErrorSq_flatBlockGaussianMeasure_bounds hd1).2
    have hpow_real : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd1).symm
      conv_lhs => rw [hd_eq, pow_succ']
    linarith

/-- On the infinite-dimensional unit-cube continuous-function space `C([0, 1]^d, ℝ)`, the
nondegenerate flat-block Gaussian cosine process `flatBlockGaussianMeasure` is intractable
(`IsIntractable`) for every error criterion and every information class. -/
theorem isIntractable_flatBlockGaussianMeasure (crit : ErrorCriterion) (Λ : InfoClass) :
    IsIntractable unitCubeDomain unitCubeDensity unitCubeAPP flatBlockGaussianMeasure crit Λ := by
  have hall :
      IsIntractable unitCubeDomain unitCubeDensity unitCubeAPP
        flatBlockGaussianMeasure crit .all := by
    rw [isIntractable_iff, isAlgWT_iff_forall_pos]
    intro hwt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨M, hM⟩ := hwt (Real.log 2 / 4) (by positivity)
    let d : ℕ := max 2 ⌈M⌉₊
    have hd2 : 2 ≤ d := le_max_left 2 ⌈M⌉₊
    have hd1 : 1 ≤ d := by omega
    have hM_le_d : M ≤ (d : ℝ) :=
      (Nat.le_ceil M).trans (Nat.cast_le.2 (le_max_right 2 ⌈M⌉₊))
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hM_le_sum : M ≤ (1 / 2 : ℝ)⁻¹ + (d : ℝ) := by linarith
    have hlt := hM d hd1 (1 / 2) hhalf_mem hM_le_sum
    let n := infoComplexity (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d) crit .all (1 / 2)
    have hn_gt := two_pow_pred_lt_infoComplexity_flatBlockGaussianMeasure hd2 crit
    have hpow_le_max : (2 : ℝ) ^ (d - 1) ≤ max (n : ℝ) 1 := by
      refine le_trans ?_ (le_max_left (n : ℝ) 1)
      exact_mod_cast hn_gt.le
    have hlog_ge : ((d - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (max (n : ℝ) 1) := by
      have h := Real.log_le_log (by positivity) hpow_le_max
      rwa [Real.log_pow] at h
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.2 hd2
    have hsub_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hsub_cast] at hlog_ge
    have hden_pos : 0 < (1 / 2 : ℝ)⁻¹ + (d : ℝ) := by linarith
    have hupper : Real.log (max (n : ℝ) 1) < (Real.log 2 / 4) * (2 + (d : ℝ)) := by
      have h1 := (div_lt_iff₀ hden_pos).1 hlt
      have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      rw [hinv] at h1
      linarith
    have hlower : (Real.log 2 / 4) * (2 + (d : ℝ)) ≤ ((d : ℝ) - 1) * Real.log 2 := by
      have hlin : (2 + (d : ℝ)) / 4 ≤ (d : ℝ) - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hlog2_pos.le
      linarith
    linarith
  cases Λ with
  | all => exact hall
  | std =>
    exact (isIntractable_all_iff_std unitCubeDomain unitCubeDensity unitCubeAPP
      flatBlockGaussianMeasure crit).1 hall

/-- On the infinite-dimensional unit-cube continuous-function space `C([0, 1]^d, ℝ)`, the
nondegenerate flat-block Gaussian cosine process `flatBlockGaussianMeasure` fails exponential weak
tractability (`¬ IsExpWT`) for every error criterion and every information class. -/
theorem not_isExpWT_flatBlockGaussianMeasure (crit : ErrorCriterion) (Λ : InfoClass) :
    ¬ IsExpWT unitCubeDomain unitCubeDensity unitCubeAPP flatBlockGaussianMeasure crit Λ := by
  intro hexp
  have halg := isAlgWT_of_isExpWT unitCubeDomain unitCubeDensity unitCubeAPP
    flatBlockGaussianMeasure hexp
  exact (isIntractable_iff unitCubeDomain unitCubeDensity unitCubeAPP
    flatBlockGaussianMeasure crit Λ).1 (isIntractable_flatBlockGaussianMeasure crit Λ) halg

end FlatBlockWitnessIntractability

end Papers.arxiv_2101_05200
