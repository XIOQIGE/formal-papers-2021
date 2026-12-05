/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Barnabé Monnot, Daniël
   Reijsbergen, Stratis Skoulakis, Georgios Piliouras, "Dynamical Analysis of the EIP-1559
   Ethereum Fee Market", arXiv:2102.10567 (v3), https://arxiv.org/abs/2102.10567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2102_10567.Model
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Threshold for Non-Atomic EIP-1559 Base Fee Dynamics

This module formalizes the global convergence threshold theorem (Theorem 3.6),
uniform distribution examples (Example 3.7), and counterexamples documenting domain and endpoint
conditions from Section 3.2 of Leonardos et al. (`arXiv:2102.10567v3`).

## Main declarations

* `Papers.«arxiv-2102.10567».logPotential`: the squared log-ratio Lyapunov function
  $\Phi(b) = (\ln b - \ln b^*)^2$.
* `Papers.«arxiv-2102.10567».isStrictLyapunovFn_logPotential`: strict decrease of `logPotential`
  along `nonAtomicMap μ d 1 0` on $(0, \infty)$ when $0 < d < d_F$.
* `Papers.«arxiv-2102.10567».threshold_convergence`: global convergence of $(g^t(b_0))_{t \ge 0}$
  to $b^* = F^{-1}(1/2)$ for every $b_0 > 0$ and $0 < d < d_F$ (Theorem 3.6).
* `Papers.«arxiv-2102.10567».thresholdStepSize_uniform_zero_one` and
  `Papers.«arxiv-2102.10567».thresholdStepSize_uniform_symm`: exact step-size thresholds $3/4$ for
  $\mathrm{Uniform}[0, 1]$ and $w(4 + w)/(2 + w)^2$ for $\mathrm{Uniform}[1 - w/2, 1 + w/2]$.
* `Papers.«arxiv-2102.10567».closedEndpointCounterexample_not_tendsto`: 4-piece uniform mixture
  showing non-convergence at the closed endpoint $d = d_F = 11/25$ via a period-2 orbit
  $5/6 \leftrightarrow 6/5$.
* `Papers.«arxiv-2102.10567».unrestricted_thresholdStepSize_neg_witness`: witness showing negative
  ratios when $b < 0$ is allowed in $d_F$.
-/

public section

namespace Papers.arxiv_2102_10567

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology

section PotentialAndThreshold

/-- Squared logarithmic potential $\Phi(b) = (\ln b - \ln b^*)^2$ used to prove global
convergence in Theorem 3.6. -/
noncomputable def logPotential (bStar b : ℝ) : ℝ :=
  (Real.log b - Real.log bStar) ^ 2

/-- Definitional unfolding of `logPotential`. -/
theorem logPotential_def (bStar : ℝ) :
    logPotential bStar = fun b ↦ (Real.log b - Real.log bStar) ^ 2 := by
  rfl

/-- Evaluation lemma for `logPotential`. -/
@[simp, grind =]
theorem logPotential_apply (bStar b : ℝ) :
    logPotential bStar b = (Real.log b - Real.log bStar) ^ 2 := by
  rfl

/-- Nonnegativity of `logPotential`. -/
theorem logPotential_nonneg (bStar b : ℝ) : 0 ≤ logPotential bStar b := by
  rw [logPotential_apply]
  exact sq_nonneg _

/-- `logPotential bStar` vanishes at `bStar`. -/
theorem logPotential_self (bStar : ℝ) : logPotential bStar bStar = 0 := by
  rw [logPotential_apply, sub_self, sq_eq_zero_iff]

/-- Continuity of `logPotential bStar` away from zero. -/
theorem continuousAt_logPotential {bStar b : ℝ} (hb : b ≠ 0) :
    ContinuousAt (logPotential bStar) b := by
  rw [logPotential_def]
  exact (((Real.continuousAt_log hb).sub continuousAt_const).pow 2)

/-- Log-potential difference identity for positive arguments:
$\Phi(y) - \Phi(b) = \ln(y / b) \cdot \ln(b y / (b^*)^2)$ (`theoretical_analysis.tex`,
Theorem 3.6). -/
theorem logPotential_sub_logPotential {bStar b y : ℝ}
    (hbStar : 0 < bStar) (hb : 0 < b) (hy : 0 < y) :
    logPotential bStar y - logPotential bStar b =
      Real.log (y / b) * Real.log (b * y / bStar ^ 2) := by
  rw [logPotential_apply, logPotential_apply]
  have hdiv1 : Real.log (y / b) = Real.log y - Real.log b :=
    Real.log_div hy.ne' hb.ne'
  have hdiv2 : Real.log (b * y / bStar ^ 2) =
      Real.log y + Real.log b - 2 * Real.log bStar := by
    rw [Real.log_div (mul_pos hb hy).ne' (pow_pos hbStar 2).ne',
      Real.log_mul hb.ne' hy.ne', Real.log_pow]
    ring
  rw [hdiv1, hdiv2]
  ring

/-- A continuous CDF strictly increasing on `[L, U]` with `cdf μ L = 0` and `cdf μ U = 1` is
strictly increasing on the preimage `cdf μ ⁻¹' Ioo 0 1`. -/
theorem strictMonoOn_cdf_preimage_Ioo {μ : Measure ℝ} {L U : ℝ}
    (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) (hmono : StrictMonoOn (cdf μ) (Icc L U)) :
    StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) := by
  refine hmono.mono fun x hx ↦ ?_
  rcases hx with ⟨hx0, hx1⟩
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hle' : x ≤ L := (not_le.mp hle).le
    have hcdf : cdf μ x ≤ 0 := (monotone_cdf μ hle').trans_eq hcdfL
    linarith
  · by_contra hle
    have hle' : U ≤ x := (not_le.mp hle).le
    have hcdf : 1 ≤ cdf μ x := hcdfU.symm.trans_le (monotone_cdf μ hle')
    linarith

/-- For a continuous CDF vanishing at `L` and reaching `1` at `U`, the median `μ.quantile (1 / 2)`
lies in the open interval `(L, U)`. -/
theorem quantile_half_mem_Ioo {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {L U : ℝ}
    (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) :
    μ.quantile (1 / 2) ∈ Ioo L U := by
  have hhalf : cdf μ (μ.quantile (1 / 2)) = 1 / 2 :=
    Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hcdf : cdf μ (μ.quantile (1 / 2)) ≤ 0 :=
      (monotone_cdf μ (not_lt.mp hle)).trans_eq hcdfL
    linarith
  · by_contra hle
    have hcdf : 1 ≤ cdf μ (μ.quantile (1 / 2)) :=
      hcdfU.symm.trans_le (monotone_cdf μ (not_lt.mp hle))
    linarith

/-- Below the median `μ.quantile (1 / 2)`, a continuous CDF strictly increasing on `[L, U]` takes
values strictly less than `1 / 2`. -/
theorem cdf_lt_half_of_lt_quantile {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {L U : ℝ}
    (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) (hmono : StrictMonoOn (cdf μ) (Icc L U))
    {b : ℝ} (hb : b < μ.quantile (1 / 2)) : cdf μ b < 1 / 2 := by
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hhalf : cdf μ (μ.quantile (1 / 2)) = 1 / 2 :=
    Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)
  by_cases hbL : b ≤ L
  · exact ((monotone_cdf μ hbL).trans_eq hcdfL).trans_lt (by norm_num)
  · have hbL' : L < b := lt_of_not_ge hbL
    have hlt := hmono ⟨hbL'.le, hb.le.trans hmem.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hb
    linarith

/-- Above the median `μ.quantile (1 / 2)`, a continuous CDF strictly increasing on `[L, U]` takes
values strictly greater than `1 / 2`. -/
theorem half_lt_cdf_of_quantile_lt {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {L U : ℝ}
    (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) (hmono : StrictMonoOn (cdf μ) (Icc L U))
    {b : ℝ} (hb : μ.quantile (1 / 2) < b) : 1 / 2 < cdf μ b := by
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hhalf : cdf μ (μ.quantile (1 / 2)) = 1 / 2 :=
    Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)
  by_cases hbU : U ≤ b
  · exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le (hcdfU.symm.trans_le (monotone_cdf μ hbU))
  · have hbU' : b < U := lt_of_not_ge hbU
    have hlt := hmono ⟨hmem.1.le, hmem.2.le⟩ ⟨hmem.1.le.trans hb.le, hbU'.le⟩ hb
    linarith

/-- Under continuity and strict monotonicity on `[L, U]`, `cdf μ b = 1 / 2` iff
`b = μ.quantile (1 / 2)`. -/
theorem cdf_eq_half_iff {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {L U : ℝ}
    (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) (hmono : StrictMonoOn (cdf μ) (Icc L U))
    {b : ℝ} : cdf μ b = 1 / 2 ↔ b = μ.quantile (1 / 2) := by
  constructor
  · intro hcdf
    rcases lt_trichotomy b (μ.quantile (1 / 2)) with hlt | heq | hgt
    · exact absurd hcdf (cdf_lt_half_of_lt_quantile hcont hcdfL hcdfU hmono hlt).ne
    · exact heq
    · exact absurd hcdf (half_lt_cdf_of_quantile_lt hcont hcdfL hcdfU hmono hgt).ne'
  · rintro rfl
    exact Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)

/-- Every ratio in the defining set of `thresholdStepSize μ` is strictly positive when `0 ≤ L`
and `cdf μ` is continuous and strictly increasing on `[L, U]`. -/
theorem thresholdStepSize_set_pos {μ : Measure ℝ} (hcont : Continuous (cdf μ)) {L U : ℝ}
    (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) {b : ℝ} (hb0 : 0 < b)
    (hbne : b ≠ μ.quantile (1 / 2)) :
    0 < ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) := by
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < μ.quantile (1 / 2) := hL0.trans_lt hmem.1
  rcases lt_or_gt_of_ne hbne with hlt | hgt
  · have hcdf : cdf μ b < 1 / 2 := cdf_lt_half_of_lt_quantile hcont hcdfL hcdfU hmono hlt
    have hden : 0 < 1 - 2 * cdf μ b := by linarith
    have hq : 1 < μ.quantile (1 / 2) / b := (one_lt_div hb0).mpr hlt
    have hnum : 0 < (μ.quantile (1 / 2) / b) ^ 2 - 1 := by nlinarith
    exact div_pos hnum hden
  · have hcdf : 1 / 2 < cdf μ b := half_lt_cdf_of_quantile_lt hcont hcdfL hcdfU hmono hgt
    have hden : 1 - 2 * cdf μ b < 0 := by linarith
    have hq0 : 0 < μ.quantile (1 / 2) / b := div_pos hbStar0 hb0
    have hq1 : μ.quantile (1 / 2) / b < 1 := (div_lt_one hb0).mpr hgt
    have hnum : (μ.quantile (1 / 2) / b) ^ 2 - 1 < 0 := by nlinarith
    exact div_pos_of_neg_of_neg hnum hden

/-- Lower boundedness of the set defining `thresholdStepSize μ`. -/
theorem thresholdStepSize_bddBelow_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U : ℝ} (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) :
    BddBelow {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ μ.quantile (1 / 2) ∧
      r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)} := by
  refine ⟨0, fun r hr ↦ ?_⟩
  rcases hr with ⟨b, hb0, hbne, rfl⟩
  exact (thresholdStepSize_set_pos hcont hL0 hcdfL hcdfU hmono hb0 hbne).le

/-- Nonnegativity of `thresholdStepSize μ` when `0 ≤ L < U`. -/
theorem thresholdStepSize_nonneg_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U : ℝ} (hL0 : 0 ≤ L) (hLU : L < U) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) :
    0 ≤ thresholdStepSize μ := by
  rw [thresholdStepSize_def]
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hb0 : 0 < U + 1 := by linarith
  have hbne : U + 1 ≠ μ.quantile (1 / 2) := by linarith [hmem.2]
  refine le_csInf ⟨_, ⟨U + 1, hb0, hbne, rfl⟩⟩ fun r hr ↦ ?_
  rcases hr with ⟨b, hb0', hbne', rfl⟩
  exact (thresholdStepSize_set_pos hcont hL0 hcdfL hcdfU hmono hb0' hbne').le

/-- Strict upper bound `thresholdStepSize μ < 1` (hence `≤ 1`) when `0 ≤ L < U`. -/
theorem thresholdStepSize_lt_one_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U : ℝ} (hL0 : 0 ≤ L) (hLU : L < U) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) :
    thresholdStepSize μ < 1 := by
  rw [thresholdStepSize_def]
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < μ.quantile (1 / 2) := hL0.trans_lt hmem.1
  have hU1 : 0 < U + 1 := by linarith
  have hne : U + 1 ≠ μ.quantile (1 / 2) := by linarith [hmem.2]
  have hcdf1 : cdf μ (U + 1) = 1 :=
    le_antisymm (cdf_le_one μ (U + 1)) (hcdfU.symm.trans_le (monotone_cdf μ (by linarith)))
  have hle : sInf {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ μ.quantile (1 / 2) ∧
      r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)} ≤
      ((μ.quantile (1 / 2) / (U + 1)) ^ 2 - 1) / (1 - 2 * cdf μ (U + 1)) :=
    csInf_le (thresholdStepSize_bddBelow_of_nonneg hcont hL0 hcdfL hcdfU hmono)
      ⟨U + 1, hU1, hne, rfl⟩
  have hcalc : ((μ.quantile (1 / 2) / (U + 1)) ^ 2 - 1) / (1 - 2 * cdf μ (U + 1)) =
      1 - (μ.quantile (1 / 2) / (U + 1)) ^ 2 := by
    rw [hcdf1]
    ring
  have hsq : 0 < (μ.quantile (1 / 2) / (U + 1)) ^ 2 := sq_pos_of_pos (div_pos hbStar0 hU1)
  linarith

/-- Non-strict upper bound `thresholdStepSize μ ≤ 1` when `0 ≤ L < U`. -/
theorem thresholdStepSize_le_one {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U : ℝ} (hL0 : 0 ≤ L) (hLU : L < U) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) :
    thresholdStepSize μ ≤ 1 :=
  (thresholdStepSize_lt_one_of_nonneg hcont hL0 hLU hcdfL hcdfU hmono).le

/-- For `0 < d < thresholdStepSize μ`, the non-atomic update `nonAtomicMap μ d 1 0` maps `(0, ∞)`
into `(0, ∞)` (`theoretical_analysis.tex`, Theorem 3.6). -/
theorem nonAtomicMap_pos_of_lt_threshold {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U d b : ℝ} (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hd0 : 0 < d) (hd : d < thresholdStepSize μ)
    (hb : 0 < b) : 0 < nonAtomicMap μ d 1 0 b := by
  rw [nonAtomicMap_one_zero]
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < μ.quantile (1 / 2) := hL0.trans_lt hmem.1
  rcases le_or_gt b (μ.quantile (1 / 2)) with hle | hgt
  · have hcdf : cdf μ b ≤ 1 / 2 := by
      have hhalf : cdf μ (μ.quantile (1 / 2)) = 1 / 2 :=
        Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)
      exact (monotone_cdf μ hle).trans_eq hhalf
    have hfac : 1 ≤ 1 + d - 2 * d * cdf μ b := by nlinarith
    exact mul_pos hb (by linarith)
  · have hcdf : 1 / 2 < cdf μ b := half_lt_cdf_of_quantile_lt hcont hcdfL hcdfU hmono hgt
    have hle_ratio : thresholdStepSize μ ≤
        ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) := by
      rw [thresholdStepSize_def]
      exact csInf_le (thresholdStepSize_bddBelow_of_nonneg hcont hL0 hcdfL hcdfU hmono)
        ⟨b, hb, hgt.ne', rfl⟩
    have hlt_ratio : d < (1 - (μ.quantile (1 / 2) / b) ^ 2) / (2 * cdf μ b - 1) := by
      have heq : ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) =
          (1 - (μ.quantile (1 / 2) / b) ^ 2) / (2 * cdf μ b - 1) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      linarith
    have hden : 0 < 2 * cdf μ b - 1 := by linarith
    have hmul : d * (2 * cdf μ b - 1) < 1 - (μ.quantile (1 / 2) / b) ^ 2 :=
      (lt_div_iff₀ hden).mp hlt_ratio
    have hsq : 0 < (μ.quantile (1 / 2) / b) ^ 2 := sq_pos_of_pos (div_pos hbStar0 hb)
    have hfac : 0 < 1 + d - 2 * d * cdf μ b := by linarith
    exact mul_pos hb hfac

/-- Strict Lyapunov decrease of `logPotential (μ.quantile (1 / 2))` on `Ioi 0` for `0 ≤ L < U`
and `0 < d < thresholdStepSize μ`. -/
theorem isStrictLyapunovFn_logPotential_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U d : ℝ} (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hd0 : 0 < d) (hd : d < thresholdStepSize μ) :
    IsStrictLyapunovFn (nonAtomicMap μ d 1 0) (Ioi 0)
      (logPotential (μ.quantile (1 / 2))) := by
  rw [isStrictLyapunovFn_iff]
  intro b hb hne
  have hb0 : 0 < b := hb
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < μ.quantile (1 / 2) := hL0.trans_lt hmem.1
  have hgb0 : 0 < nonAtomicMap μ d 1 0 b :=
    nonAtomicMap_pos_of_lt_threshold hcont hL0 hcdfL hcdfU hmono hd0 hd hb0
  have hbne : b ≠ μ.quantile (1 / 2) := by
    intro hEq
    apply hne
    rw [hEq, nonAtomicMap_one_zero, Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)]
    ring
  have hle_ratio : thresholdStepSize μ ≤
      ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) := by
    rw [thresholdStepSize_def]
    exact csInf_le (thresholdStepSize_bddBelow_of_nonneg hcont hL0 hcdfL hcdfU hmono)
      ⟨b, hb0, hbne, rfl⟩
  have hlt_ratio : d < ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) :=
    hd.trans_le hle_ratio
  have hdiff : logPotential (μ.quantile (1 / 2)) (nonAtomicMap μ d 1 0 b) -
      logPotential (μ.quantile (1 / 2)) b =
      Real.log (nonAtomicMap μ d 1 0 b / b) *
        Real.log (b * nonAtomicMap μ d 1 0 b / (μ.quantile (1 / 2)) ^ 2) :=
    logPotential_sub_logPotential hbStar0 hb0 hgb0
  have hgb_div : nonAtomicMap μ d 1 0 b / b = 1 + d - 2 * d * cdf μ b := by
    rw [nonAtomicMap_one_zero]
    field_simp [hb0.ne']
  have hprod_div : b * nonAtomicMap μ d 1 0 b / (μ.quantile (1 / 2)) ^ 2 =
      (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b) := by
    rw [nonAtomicMap_one_zero]
    field_simp [hbStar0.ne']
  have hdiff_neg : logPotential (μ.quantile (1 / 2)) (nonAtomicMap μ d 1 0 b) -
      logPotential (μ.quantile (1 / 2)) b < 0 := by
    rw [hdiff, hgb_div, hprod_div]
    rcases lt_or_gt_of_ne hbne with hlt | hgt
    · have hcdf : cdf μ b < 1 / 2 := cdf_lt_half_of_lt_quantile hcont hcdfL hcdfU hmono hlt
      have hden : 0 < 1 - 2 * cdf μ b := by linarith
      have hmul : d * (1 - 2 * cdf μ b) < (μ.quantile (1 / 2) / b) ^ 2 - 1 :=
        (lt_div_iff₀ hden).mp hlt_ratio
      have h1 : 1 < 1 + d - 2 * d * cdf μ b := by nlinarith
      have hlog1 : 0 < Real.log (1 + d - 2 * d * cdf μ b) := Real.log_pos h1
      have hfac : 1 + d - 2 * d * cdf μ b < (μ.quantile (1 / 2) / b) ^ 2 := by linarith
      have hsq_pos : 0 < (b / μ.quantile (1 / 2)) ^ 2 :=
        sq_pos_of_pos (div_pos hb0 hbStar0)
      have h2_pos : 0 < (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b) :=
        mul_pos hsq_pos (by linarith)
      have h2_lt : (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b) < 1 := by
        calc
          (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b)
            < (b / μ.quantile (1 / 2)) ^ 2 * (μ.quantile (1 / 2) / b) ^ 2 :=
              mul_lt_mul_of_pos_left hfac hsq_pos
          _ = 1 := by field_simp [hb0.ne', hbStar0.ne']
      have hlog2 : Real.log ((b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b)) < 0 :=
        Real.log_neg h2_pos h2_lt
      exact mul_neg_of_pos_of_neg hlog1 hlog2
    · have hcdf : 1 / 2 < cdf μ b := half_lt_cdf_of_quantile_lt hcont hcdfL hcdfU hmono hgt
      have hratio_eq : ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b) =
          (1 - (μ.quantile (1 / 2) / b) ^ 2) / (2 * cdf μ b - 1) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have hden : 0 < 2 * cdf μ b - 1 := by linarith
      have hmul : d * (2 * cdf μ b - 1) < 1 - (μ.quantile (1 / 2) / b) ^ 2 :=
        (lt_div_iff₀ hden).mp (hratio_eq ▸ hlt_ratio)
      have h1_pos : 0 < 1 + d - 2 * d * cdf μ b := by
        have hq : 0 < (μ.quantile (1 / 2) / b) ^ 2 := sq_pos_of_pos (div_pos hbStar0 hb0)
        linarith
      have h1_lt : 1 + d - 2 * d * cdf μ b < 1 := by nlinarith
      have hlog1 : Real.log (1 + d - 2 * d * cdf μ b) < 0 := Real.log_neg h1_pos h1_lt
      have hfac : (μ.quantile (1 / 2) / b) ^ 2 < 1 + d - 2 * d * cdf μ b := by linarith
      have hsq_pos : 0 < (b / μ.quantile (1 / 2)) ^ 2 :=
        sq_pos_of_pos (div_pos hb0 hbStar0)
      have h2_gt : 1 < (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b) := by
        calc
          (1 : ℝ) = (b / μ.quantile (1 / 2)) ^ 2 * (μ.quantile (1 / 2) / b) ^ 2 := by
            field_simp [hb0.ne', hbStar0.ne']
          _ < (b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b) :=
            mul_lt_mul_of_pos_left hfac hsq_pos
      have hlog2 : 0 < Real.log ((b / μ.quantile (1 / 2)) ^ 2 * (1 + d - 2 * d * cdf μ b)) :=
        Real.log_pos h2_gt
      exact mul_neg_of_neg_of_pos hlog1 hlog2
  linarith

/-- Strict Lyapunov decrease of `logPotential (μ.quantile (1 / 2))` on `Ioi 0` for `0 < L < U`
and `0 < d < thresholdStepSize μ` (`theoretical_analysis.tex`, Theorem 3.6). -/
theorem isStrictLyapunovFn_logPotential {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U d : ℝ} (hL0 : 0 < L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hd0 : 0 < d) (hd : d < thresholdStepSize μ) :
    IsStrictLyapunovFn (nonAtomicMap μ d 1 0) (Ioi 0)
      (logPotential (μ.quantile (1 / 2))) :=
  isStrictLyapunovFn_logPotential_of_nonneg hcont hL0.le hcdfL hcdfU hmono hd0 hd

/-- Directional stability of `μ.quantile (1 / 2)` for `nonAtomicMap μ d 1 0` from any initial
`b₀ > 0` when `0 < d < thresholdStepSize μ`. -/
theorem isDirectionallyStable_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U b₀ d : ℝ} (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hb₀ : 0 < b₀) (hd0 : 0 < d)
    (hd : d < thresholdStepSize μ) :
    IsDirectionallyStable (nonAtomicMap μ d 1 0) b₀ (μ.quantile (1 / 2)) := by
  rw [isDirectionallyStable_iff]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change nonAtomicMap μ d 1 0 (μ.quantile (1 / 2)) = μ.quantile (1 / 2)
    rw [nonAtomicMap_one_zero, Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)]
    ring
  · have hpos : ∀ n : ℕ, 0 < (nonAtomicMap μ d 1 0)^[n] b₀ := by
      intro n
      induction n with
      | zero => exact hb₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact nonAtomicMap_pos_of_lt_threshold hcont hL0 hcdfL hcdfU hmono hd0 hd ih
    have hbt0 : 0 < (nonAtomicMap μ d 1 0)^[t] b₀ := hpos t
    rw [nonAtomicMap_one_zero]
    have hsub : (nonAtomicMap μ d 1 0)^[t] b₀ *
        (1 + d - 2 * d * cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀)) -
        (nonAtomicMap μ d 1 0)^[t] b₀ =
        (nonAtomicMap μ d 1 0)^[t] b₀ * d * (1 - 2 * cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀)) := by
      ring
    rw [hsub]
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hcdf : cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀) < 1 / 2 :=
        cdf_lt_half_of_lt_quantile hcont hcdfL hcdfU hmono hlt
      have hnum : 0 < (nonAtomicMap μ d 1 0)^[t] b₀ * d *
          (1 - 2 * cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀)) :=
        mul_pos (mul_pos hbt0 hd0) (by linarith)
      exact div_neg_of_pos_of_neg hnum (sub_neg.mpr hlt)
    · have hcdf : 1 / 2 < cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀) :=
        half_lt_cdf_of_quantile_lt hcont hcdfL hcdfU hmono hgt
      have hnum : (nonAtomicMap μ d 1 0)^[t] b₀ * d *
          (1 - 2 * cdf μ ((nonAtomicMap μ d 1 0)^[t] b₀)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hbt0 hd0) (by linarith)
      exact div_neg_of_neg_of_pos hnum (sub_pos.mpr hgt)

/-- Global convergence of the non-atomic base fee dynamics `nonAtomicMap μ d 1 0` to
`μ.quantile (1 / 2)` for `0 ≤ L < U`, `0 < b₀`, and `0 < d < thresholdStepSize μ`. -/
theorem threshold_convergence_of_nonneg {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U b₀ d : ℝ} (hL0 : 0 ≤ L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hb₀ : 0 < b₀) (hd0 : 0 < d)
    (hd : d < thresholdStepSize μ) :
    Tendsto (fun t ↦ (nonAtomicMap μ d 1 0)^[t] b₀) atTop (𝓝 (μ.quantile (1 / 2))) := by
  let g := nonAtomicMap μ d 1 0
  let bStar := μ.quantile (1 / 2)
  let Phi := logPotential bStar
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < bStar := hL0.trans_lt hmem.1
  have hLyap : IsStrictLyapunovFn g (Ioi 0) Phi :=
    isStrictLyapunovFn_logPotential_of_nonneg hcont hL0 hcdfL hcdfU hmono hd0 hd
  rw [isStrictLyapunovFn_iff] at hLyap
  have hpos : ∀ t : ℕ, 0 < g^[t] b₀ := by
    intro t
    induction t with
    | zero => exact hb₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nonAtomicMap_pos_of_lt_threshold hcont hL0 hcdfL hcdfU hmono hd0 hd ih
  have hAnti : Antitone (fun t : ℕ ↦ Phi (g^[t] b₀)) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    rw [Function.iterate_succ_apply']
    by_cases hfix : g (g^[t] b₀) = g^[t] b₀
    · rw [hfix]
    · exact (hLyap (g^[t] b₀) (hpos t) hfix).le
  have hBdd : BddBelow (range (fun t : ℕ ↦ Phi (g^[t] b₀))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact logPotential_nonneg bStar (g^[t] b₀)⟩
  let LPhi := ⨅ t : ℕ, Phi (g^[t] b₀)
  have hTendPhi : Tendsto (fun t : ℕ ↦ Phi (g^[t] b₀)) atTop (𝓝 LPhi) :=
    tendsto_atTop_ciInf hAnti hBdd
  let R := |Real.log b₀ - Real.log bStar|
  let K := Icc (bStar * Real.exp (-R)) (bStar * Real.exp R)
  have hK_mem : ∀ t : ℕ, g^[t] b₀ ∈ K := by
    intro t
    have hPhi_le : Phi (g^[t] b₀) ≤ Phi b₀ := hAnti (Nat.zero_le t)
    have hsq : (Real.log (g^[t] b₀) - Real.log bStar) ^ 2 ≤ R ^ 2 := by
      have hR : R ^ 2 = Phi b₀ := by
        dsimp [R, Phi]
        rw [logPotential_apply]
        exact sq_abs _
      rw [hR]
      exact hPhi_le
    have habs : |Real.log (g^[t] b₀) - Real.log bStar| ≤ R := by
      have hle := abs_le_of_sq_le_sq' hsq (abs_nonneg _)
      exact abs_le.mpr hle
    have hbd := abs_le.mp habs
    have hlog_lo : Real.log bStar + (-R) ≤ Real.log (g^[t] b₀) := by linarith
    have hlog_hi : Real.log (g^[t] b₀) ≤ Real.log bStar + R := by linarith
    refine ⟨?_, ?_⟩
    · calc
        bStar * Real.exp (-R) = Real.exp (Real.log bStar + (-R)) := by
          rw [Real.exp_add, Real.exp_log hbStar0]
        _ ≤ Real.exp (Real.log (g^[t] b₀)) := Real.exp_le_exp.mpr hlog_lo
        _ = g^[t] b₀ := Real.exp_log (hpos t)
    · calc
        g^[t] b₀ = Real.exp (Real.log (g^[t] b₀)) := (Real.exp_log (hpos t)).symm
        _ ≤ Real.exp (Real.log bStar + R) := Real.exp_le_exp.mpr hlog_hi
        _ = bStar * Real.exp R := by rw [Real.exp_add, Real.exp_log hbStar0]
  have hK_compact : IsCompact K := ConditionallyCompleteLinearOrder.isCompact_Icc _ _
  obtain ⟨bLim, hbLim_mem, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hK_mem
  have hbLim0 : 0 < bLim :=
    (mul_pos hbStar0 (Real.exp_pos (-R))).trans_le hbLim_mem.1
  have hgbLim0 : 0 < g bLim :=
    nonAtomicMap_pos_of_lt_threshold hcont hL0 hcdfL hcdfU hmono hd0 hd hbLim0
  have hPhi_sub1 : Tendsto (fun k ↦ Phi (g^[φ k] b₀)) atTop (𝓝 (Phi bLim)) :=
    (continuousAt_logPotential hbLim0.ne').tendsto.comp hφ_tend
  have hPhi_sub2 : Tendsto (fun k ↦ Phi (g^[φ k] b₀)) atTop (𝓝 LPhi) :=
    hTendPhi.comp hφ_mono.tendsto_atTop
  have hLPhi_eq1 : Phi bLim = LPhi := tendsto_nhds_unique hPhi_sub1 hPhi_sub2
  have hg_cont : Continuous g := continuous_nonAtomicMap hcont d 1 0
  have hgb_tend : Tendsto (fun k ↦ g (g^[φ k] b₀)) atTop (𝓝 (g bLim)) :=
    (hg_cont.tendsto bLim).comp hφ_tend
  have hPhi_next1 : Tendsto (fun k ↦ Phi (g (g^[φ k] b₀))) atTop (𝓝 (Phi (g bLim))) :=
    (continuousAt_logPotential hgbLim0.ne').tendsto.comp hgb_tend
  have hPhi_next2 : Tendsto (fun k ↦ Phi (g (g^[φ k] b₀))) atTop (𝓝 LPhi) := by
    have hsucc : (fun k ↦ Phi (g (g^[φ k] b₀))) = fun k ↦ Phi (g^[φ k + 1] b₀) := by
      ext k
      rw [Function.iterate_succ_apply']
    rw [hsucc]
    have hφ1 : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) 1) hφ_mono.tendsto_atTop
    exact hTendPhi.comp hφ1
  have hLPhi_eq2 : Phi (g bLim) = LPhi := tendsto_nhds_unique hPhi_next1 hPhi_next2
  have hfix : g bLim = bLim := by
    by_contra hne
    have hlt := hLyap bLim hbLim0 hne
    linarith
  have hcdf_lim : cdf μ bLim = 1 / 2 := by
    have hmul : bLim * (1 + d - 2 * d * cdf μ bLim) = bLim := by
      rw [← nonAtomicMap_one_zero]
      exact hfix
    have hfac : 1 + d - 2 * d * cdf μ bLim = 1 :=
      mul_left_cancel₀ hbLim0.ne' (by linarith)
    linarith [mul_left_cancel₀ hd0.ne' (by linarith : d * (1 - 2 * cdf μ bLim) = d * 0)]
  have hbLim_eq : bLim = bStar :=
    (cdf_eq_half_iff hcont hcdfL hcdfU hmono).mp hcdf_lim
  have hLPhi_zero : LPhi = 0 := by
    rw [← hLPhi_eq1, hbLim_eq]
    dsimp [Phi]
    exact logPotential_self bStar
  have hTendZero : Tendsto (fun t : ℕ ↦ (Real.log (g^[t] b₀) - Real.log bStar) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Phi, logPotential_apply, hLPhi_zero] using hTendPhi
  have hLogDiff : Tendsto (fun t : ℕ ↦ Real.log (g^[t] b₀) - Real.log bStar) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hδ : 0 < (-a) ^ 2 := sq_pos_of_pos (neg_pos.mpr ha)
      filter_upwards [hTendZero.eventually (eventually_lt_nhds hδ)] with t ht
      by_contra hle
      have hle' : -a ≤ -(Real.log (g^[t] b₀) - Real.log bStar) := by linarith [not_lt.mp hle]
      have hsq : (-a) ^ 2 ≤ (Real.log (g^[t] b₀) - Real.log bStar) ^ 2 := by nlinarith
      linarith
    · have hδ : 0 < b ^ 2 := sq_pos_of_pos hb
      filter_upwards [hTendZero.eventually (eventually_lt_nhds hδ)] with t ht
      by_contra hle
      have hle' : b ≤ Real.log (g^[t] b₀) - Real.log bStar := not_lt.mp hle
      have hsq : b ^ 2 ≤ (Real.log (g^[t] b₀) - Real.log bStar) ^ 2 := by nlinarith
      linarith
  have hLogTend : Tendsto (fun t : ℕ ↦ Real.log (g^[t] b₀)) atTop (𝓝 (Real.log bStar)) := by
    have hadd := hLogDiff.add_const (Real.log bStar)
    simpa only [sub_add_cancel, zero_add] using hadd
  have hExpTend : Tendsto (fun t : ℕ ↦ Real.exp (Real.log (g^[t] b₀))) atTop
      (𝓝 (Real.exp (Real.log bStar))) :=
    (Real.continuous_exp.tendsto (Real.log bStar)).comp hLogTend
  rw [Real.exp_log hbStar0] at hExpTend
  refine hExpTend.congr fun t ↦ Real.exp_log (hpos t)

/-- **Step-Size Convergence Threshold (`theoretical_analysis.tex`, Theorem 3.6)**:
For $\lambda = 1$, $\varepsilon = 0$, any continuous CDF strictly increasing on $[L, U]$ with
$L > 0$, $F(L) = 0$, and $F(U) = 1$, any $b_0 > 0$, and any step size
$0 < d < d_F = \text{thresholdStepSize}\,\mu$, the trajectory $g^t(b_0)$ converges to
$b^* = F^{-1}(1/2)$. -/
theorem threshold_convergence {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {L U b₀ d : ℝ} (hL0 : 0 < L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1)
    (hmono : StrictMonoOn (cdf μ) (Icc L U)) (hb₀ : 0 < b₀) (hd0 : 0 < d)
    (hd : d < thresholdStepSize μ) :
    Tendsto (fun t ↦ (nonAtomicMap μ d 1 0)^[t] b₀) atTop (𝓝 (μ.quantile (1 / 2))) :=
  threshold_convergence_of_nonneg hcont hL0.le hcdfL hcdfU hmono hb₀ hd0 hd

end PotentialAndThreshold

section UniformExamples

private theorem uniformMeasure_singleton_eq_zero {a b x : ℝ} : uniformMeasure a b {x} = 0 := by
  rw [uniformMeasure_apply]
  have hvol : volume ({x} ∩ Set.Ioc a b) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [hvol, mul_zero]

private theorem continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (uniformMeasure a b)) := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  exact continuous_iff_continuousAt.mpr fun x ↦
    (Measure.continuousAt_cdf_iff (uniformMeasure a b) x).mpr uniformMeasure_singleton_eq_zero

private theorem cdf_uniformMeasure_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    cdf (uniformMeasure a b) x = 0 := by
  rw [cdf_uniformMeasure hab]
  split_ifs
  linarith

private theorem cdf_uniformMeasure_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    cdf (uniformMeasure a b) x = 1 := by
  rw [cdf_uniformMeasure hab]
  split_ifs <;> linarith

private theorem cdf_uniformMeasure_of_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    cdf (uniformMeasure a b) x = (x - a) / (b - a) := by
  rw [cdf_uniformMeasure hab]
  rcases hx with ⟨hax, hxb⟩
  split_ifs with h1 h2
  · have hxa : x = a := le_antisymm h1 hax
    rw [hxa, sub_self, zero_div]
  · have hxb' : x = b := le_antisymm hxb h2
    rw [hxb', div_self (sub_pos.mpr hab).ne']
  · rfl

private theorem strictMonoOn_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    StrictMonoOn (cdf (uniformMeasure a b)) (Icc a b) := by
  intro x hx y hy hxy
  rw [cdf_uniformMeasure_of_mem_Icc hab hx, cdf_uniformMeasure_of_mem_Icc hab hy]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hab)

private theorem quantile_uniformMeasure_half {a b : ℝ} (hab : a < b) :
    (uniformMeasure a b).quantile (1 / 2) = (a + b) / 2 := by
  have hL : cdf (uniformMeasure a b) a = 0 := cdf_uniformMeasure_of_le hab le_rfl
  have hU : cdf (uniformMeasure a b) b = 1 := cdf_uniformMeasure_of_ge hab le_rfl
  have hmono := strictMonoOn_cdf_preimage_Ioo hL hU (strictMonoOn_cdf_uniformMeasure hab)
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hcdf_mid : cdf (uniformMeasure a b) ((a + b) / 2) = 1 / 2 := by
    rw [cdf_uniformMeasure_of_mem_Icc hab hmid]
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    ring
  exact Measure.quantile_eq_of_cdf_eq (uniformMeasure a b) hmono hcdf_mid (by norm_num)

private theorem equilibriumBaseFee_uniformMeasure {a b : ℝ} (hab : a < b) :
    equilibriumBaseFee (uniformMeasure a b) 1 0 = (a + b) / 2 := by
  rw [equilibriumBaseFee_one_zero, quantile_uniformMeasure_half hab]

/-- For $\mathrm{Uniform}[0, 1]$, `equilibriumBaseFee (uniformMeasure 0 1) 1 0 = 1 / 2`. -/
theorem equilibriumBaseFee_uniform_zero_one :
    equilibriumBaseFee (uniformMeasure 0 1) 1 0 = 1 / 2 := by
  rw [equilibriumBaseFee_uniformMeasure zero_lt_one]
  norm_num

/-- For $\mathrm{Uniform}[0, 1]$, the convergence threshold is $d_F = 3 / 4$
(`theoretical_analysis.tex`, §3.2). -/
theorem thresholdStepSize_uniform_zero_one :
    thresholdStepSize (uniformMeasure 0 1) = 3 / 4 := by
  rw [thresholdStepSize_def]
  have hq : (uniformMeasure 0 1).quantile (1 / 2) = 1 / 2 := by
    rw [quantile_uniformMeasure_half zero_lt_one]
    norm_num
  rw [hq]
  let S : Set ℝ := {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ 1 / 2 ∧
    r = ((1 / 2 / b) ^ 2 - 1) / (1 - 2 * cdf (uniformMeasure 0 1) b)}
  have hmem1 : (3 / 4 : ℝ) ∈ S := by
    refine ⟨1, zero_lt_one, by norm_num, ?_⟩
    rw [cdf_uniformMeasure_of_ge zero_lt_one le_rfl]
    norm_num
  have hlb : ∀ r ∈ S, 3 / 4 ≤ r := by
    rintro r ⟨b, hb0, hbne, rfl⟩
    rw [cdf_uniformMeasure zero_lt_one b]
    split_ifs with h0 h1
    · linarith
    · have hsq : 1 ≤ b ^ 2 := by nlinarith
      have heq : ((1 / 2 / b) ^ 2 - 1) / (1 - 2 * 1) = 1 - 1 / (4 * b ^ 2) := by
        field_simp [hb0.ne']
        ring
      rw [heq]
      have hdiv : 1 / (4 * b ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · have hb1 : b < 1 := lt_of_not_ge h1
      have hsim : 1 - 2 * ((b - 0) / (1 - 0)) = 1 - 2 * b := by ring
      have hden : 1 - 2 * b ≠ 0 := by
        intro h
        exact hbne (by linarith)
      have heq : ((1 / 2 / b) ^ 2 - 1) / (1 - 2 * ((b - 0) / (1 - 0))) =
          (1 + 2 * b) / (4 * b ^ 2) := by
        rw [hsim]
        field_simp [hb0.ne', hden]
        ring
      rw [heq, le_div_iff₀ (by positivity)]
      have hpoly : 0 ≤ (1 - b) * (1 + 3 * b) := by nlinarith
      linarith
  exact le_antisymm (csInf_le ⟨3 / 4, hlb⟩ hmem1) (le_csInf ⟨3 / 4, hmem1⟩ hlb)

/-- Global convergence for $\mathrm{Uniform}[0, 1]$ whenever $b_0 > 0$ and $0 < d < 3 / 4$,
extending `t:threshold_convergence` to $L = 0$ (`theoretical_analysis.tex`, §3.2). -/
theorem uniform_zero_one_convergence {b₀ d : ℝ} (hb₀ : 0 < b₀) (hd0 : 0 < d) (hd : d < 3 / 4) :
    Tendsto (fun t ↦ (nonAtomicMap (uniformMeasure 0 1) d 1 0)^[t] b₀) atTop (𝓝 (1 / 2)) := by
  have hL : cdf (uniformMeasure 0 1) 0 = 0 := cdf_uniformMeasure_of_le zero_lt_one le_rfl
  have hU : cdf (uniformMeasure 0 1) 1 = 1 := cdf_uniformMeasure_of_ge zero_lt_one le_rfl
  have hq : (uniformMeasure 0 1).quantile (1 / 2) = 1 / 2 := by
    rw [quantile_uniformMeasure_half zero_lt_one]
    norm_num
  rw [← hq]
  exact threshold_convergence_of_nonneg (continuous_cdf_uniformMeasure zero_lt_one) le_rfl
    hL hU (strictMonoOn_cdf_uniformMeasure zero_lt_one) hb₀ hd0
    (hd.trans_eq thresholdStepSize_uniform_zero_one.symm)

/-- For $\mathrm{Uniform}[1 - w/2, 1 + w/2]$ with $w > 0$, the equilibrium base fee is $1$. -/
theorem equilibriumBaseFee_uniform_symm {w : ℝ} (hw0 : 0 < w) :
    equilibriumBaseFee (uniformMeasure (1 - w / 2) (1 + w / 2)) 1 0 = 1 := by
  rw [equilibriumBaseFee_uniformMeasure (by linarith)]
  ring

/-- For $\mathrm{Uniform}[1 - w/2, 1 + w/2]$ with $0 < w < 2$, the exact convergence threshold is
$d_F = \frac{w(4 + w)}{(2 + w)^2}$ (`theoretical_analysis.tex`, Example 3.7). -/
theorem thresholdStepSize_uniform_symm {w : ℝ} (hw0 : 0 < w) (hw2 : w < 2) :
    thresholdStepSize (uniformMeasure (1 - w / 2) (1 + w / 2)) =
      w * (4 + w) / (2 + w) ^ 2 := by
  rw [thresholdStepSize_def]
  have hLU : 1 - w / 2 < 1 + w / 2 := by linarith
  have hL0 : 0 < 1 - w / 2 := by linarith
  have hU0 : 0 < 1 + w / 2 := by linarith
  have hq : (uniformMeasure (1 - w / 2) (1 + w / 2)).quantile (1 / 2) = 1 := by
    rw [quantile_uniformMeasure_half hLU]
    ring
  rw [hq]
  let L := 1 - w / 2
  let U := 1 + w / 2
  let T := w * (4 + w) / (2 + w) ^ 2
  let S : Set ℝ := {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ 1 ∧
    r = ((1 / b) ^ 2 - 1) / (1 - 2 * cdf (uniformMeasure L U) b)}
  have hmemU : T ∈ S := by
    refine ⟨U, hU0, by dsimp [U]; linarith, ?_⟩
    rw [cdf_uniformMeasure_of_ge hLU le_rfl]
    dsimp [U, T]
    field_simp [show 2 + w ≠ 0 by linarith]
    ring
  have hlb : ∀ r ∈ S, T ≤ r := by
    rintro r ⟨b, hb0, hbne, rfl⟩
    rw [cdf_uniformMeasure hLU b]
    split_ifs with h1 h2
    · have hL_le : b ≤ L := h1
      have hb_sq : b ^ 2 ≤ L ^ 2 := by nlinarith
      have hinv : 1 / L ^ 2 - 1 ≤ ((1 / b) ^ 2 - 1) / (1 - 2 * 0) := by
        have hstep : 1 / L ^ 2 ≤ 1 / b ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hb0) hb_sq
        have hrew : ((1 / b) ^ 2 - 1) / (1 - 2 * 0) = 1 / b ^ 2 - 1 := by ring
        linarith
      have hdiff : 0 < 1 / L ^ 2 - 1 - T := by
        have heq : 1 / L ^ 2 - 1 - T =
            2 * w ^ 2 * (12 - w ^ 2) / ((2 - w) ^ 2 * (2 + w) ^ 2) := by
          dsimp [L, T]
          field_simp [show 2 - w ≠ 0 by linarith, show 2 + w ≠ 0 by linarith]
          ring
        rw [heq]
        have hw12 : 0 < 12 - w ^ 2 := by nlinarith
        exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hw0)) hw12)
          (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))
      linarith
    · have hU_le : U ≤ b := h2
      have hU_lt : U ^ 2 ≤ b ^ 2 := sq_le_sq' (by dsimp [U]; linarith) hU_le
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * 1) = 1 - 1 / b ^ 2 := by ring
      have hT_eq : T = 1 - 1 / U ^ 2 := by
        dsimp [U, T]
        field_simp [show 2 + w ≠ 0 by linarith]
        ring
      rw [heq, hT_eq]
      have hinv : 1 / b ^ 2 ≤ 1 / U ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hU0) hU_lt
      linarith
    · have hLb : L < b := lt_of_not_ge h1
      have hbU : b < U := lt_of_not_ge h2
      have h1b : 1 - b ≠ 0 := by
        intro h
        exact hbne (by linarith)
      have hUL : U - L = w := by dsimp [L, U]; ring
      have hsim : 1 - 2 * ((b - L) / (U - L)) = 2 * (1 - b) / w := by
        rw [hUL]
        dsimp [L]
        field_simp [hw0.ne']
        ring
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * ((b - L) / (U - L))) =
          (1 + b) * w / (2 * b ^ 2) := by
        rw [hsim]
        field_simp [hb0.ne', hw0.ne', h1b]
        ring
      have hT_eq : T = (1 + U) * w / (2 * U ^ 2) := by
        dsimp [U, T]
        field_simp [show 2 + w ≠ 0 by linarith]
        ring
      rw [heq, hT_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hfact : ((1 + b) * w) * (2 * U ^ 2) - ((1 + U) * w) * (2 * b ^ 2) =
          2 * w * (U - b) * (U + b + U * b) := by
        ring
      have hpos_prod : 0 ≤ 2 * w * (U - b) * (U + b + U * b) := by
        have hUb : 0 ≤ U - b := by linarith
        have hsum : 0 < U + b + U * b := by nlinarith
        positivity
      linarith
  exact le_antisymm (csInf_le ⟨T, hlb⟩ hmemU) (le_csInf ⟨T, hmemU⟩ hlb)

/-- Global convergence for $\mathrm{Uniform}[1 - w/2, 1 + w/2]$ when $0 < w < 2$, $b_0 > 0$,
and $0 < d < w(4 + w)/(2 + w)^2$. -/
theorem uniform_symm_convergence {w b₀ d : ℝ} (hw0 : 0 < w) (hw2 : w < 2) (hb₀ : 0 < b₀)
    (hd0 : 0 < d) (hd : d < w * (4 + w) / (2 + w) ^ 2) :
    Tendsto (fun t ↦ (nonAtomicMap (uniformMeasure (1 - w / 2) (1 + w / 2)) d 1 0)^[t] b₀)
      atTop (𝓝 1) := by
  have hLU : 1 - w / 2 < 1 + w / 2 := by linarith
  have hL0 : 0 < 1 - w / 2 := by linarith
  have : IsProbabilityMeasure (uniformMeasure (1 - w / 2) (1 + w / 2)) :=
    isProbabilityMeasure_uniformMeasure hLU
  have hL : cdf (uniformMeasure (1 - w / 2) (1 + w / 2)) (1 - w / 2) = 0 :=
    cdf_uniformMeasure_of_le hLU le_rfl
  have hU : cdf (uniformMeasure (1 - w / 2) (1 + w / 2)) (1 + w / 2) = 1 :=
    cdf_uniformMeasure_of_ge hLU le_rfl
  have hq : (uniformMeasure (1 - w / 2) (1 + w / 2)).quantile (1 / 2) = 1 := by
    rw [quantile_uniformMeasure_half hLU]
    ring
  have hconv := threshold_convergence (continuous_cdf_uniformMeasure hLU) hL0 hL hU
    (strictMonoOn_cdf_uniformMeasure hLU) hb₀ hd0
    (hd.trans_eq (thresholdStepSize_uniform_symm hw0 hw2).symm)
  rwa [hq] at hconv

end UniformExamples

section ErrataCounterexamples

/-- Four-piece uniform mixture on $[5/6, 7/5]$ witnessing failure of convergence at the closed
endpoint $d = d_F = 11 / 25$ of Theorem 3.6. -/
noncomputable def closedEndpointCounterexampleMeasure : Measure ℝ :=
  ENNReal.ofReal (11 / 24) • uniformMeasure (5 / 6) (11 / 12) +
    ENNReal.ofReal (1 / 24) • uniformMeasure (11 / 12) 1 +
    ENNReal.ofReal (25 / 72) • uniformMeasure 1 (6 / 5) +
    ENNReal.ofReal (11 / 72) • uniformMeasure (6 / 5) (7 / 5)

/-- Definitional unfolding of `closedEndpointCounterexampleMeasure`. -/
theorem closedEndpointCounterexampleMeasure_def :
    closedEndpointCounterexampleMeasure =
      ENNReal.ofReal (11 / 24) • uniformMeasure (5 / 6) (11 / 12) +
        ENNReal.ofReal (1 / 24) • uniformMeasure (11 / 12) 1 +
        ENNReal.ofReal (25 / 72) • uniformMeasure 1 (6 / 5) +
        ENNReal.ofReal (11 / 72) • uniformMeasure (6 / 5) (7 / 5) := by
  rfl

/-- `closedEndpointCounterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_closedEndpointCounterexampleMeasure :
    IsProbabilityMeasure closedEndpointCounterexampleMeasure := by
  refine ⟨?_⟩
  have h1 : IsProbabilityMeasure (uniformMeasure (5 / 6) (11 / 12)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h2 : IsProbabilityMeasure (uniformMeasure (11 / 12) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h3 : IsProbabilityMeasure (uniformMeasure 1 (6 / 5)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h4 : IsProbabilityMeasure (uniformMeasure (6 / 5) (7 / 5)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [closedEndpointCounterexampleMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Every singleton has measure zero under `closedEndpointCounterexampleMeasure`. -/
theorem closedEndpointCounterexampleMeasure_singleton_eq_zero (x : ℝ) :
    closedEndpointCounterexampleMeasure {x} = 0 := by
  rw [closedEndpointCounterexampleMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    uniformMeasure_singleton_eq_zero, mul_zero, add_zero]

/-- Continuity of the CDF of `closedEndpointCounterexampleMeasure`. -/
theorem continuous_cdf_closedEndpointCounterexampleMeasure :
    Continuous (cdf closedEndpointCounterexampleMeasure) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (Measure.continuousAt_cdf_iff closedEndpointCounterexampleMeasure x).mpr
      (closedEndpointCounterexampleMeasure_singleton_eq_zero x)

/-- Weighted CDF decomposition of `closedEndpointCounterexampleMeasure`. -/
theorem cdf_closedEndpointCounterexampleMeasure_eq_sum (x : ℝ) :
    cdf closedEndpointCounterexampleMeasure x =
      (11 / 24 : ℝ) * cdf (uniformMeasure (5 / 6) (11 / 12)) x +
        (1 / 24 : ℝ) * cdf (uniformMeasure (11 / 12) 1) x +
        (25 / 72 : ℝ) * cdf (uniformMeasure 1 (6 / 5)) x +
        (11 / 72 : ℝ) * cdf (uniformMeasure (6 / 5) (7 / 5)) x := by
  have h1 : IsProbabilityMeasure (uniformMeasure (5 / 6) (11 / 12)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h2 : IsProbabilityMeasure (uniformMeasure (11 / 12) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h3 : IsProbabilityMeasure (uniformMeasure 1 (6 / 5)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have h4 : IsProbabilityMeasure (uniformMeasure (6 / 5) (7 / 5)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hsum : closedEndpointCounterexampleMeasure (Iic x) =
      ENNReal.ofReal (11 / 24) * uniformMeasure (5 / 6) (11 / 12) (Iic x) +
        ENNReal.ofReal (1 / 24) * uniformMeasure (11 / 12) 1 (Iic x) +
        ENNReal.ofReal (25 / 72) * uniformMeasure 1 (6 / 5) (Iic x) +
        ENNReal.ofReal (11 / 72) * uniformMeasure (6 / 5) (7 / 5) (Iic x) := by
    rw [closedEndpointCounterexampleMeasure_def]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hof : ENNReal.ofReal (cdf closedEndpointCounterexampleMeasure x) =
      ENNReal.ofReal
        ((11 / 24 : ℝ) * cdf (uniformMeasure (5 / 6) (11 / 12)) x +
          (1 / 24 : ℝ) * cdf (uniformMeasure (11 / 12) 1) x +
          (25 / 72 : ℝ) * cdf (uniformMeasure 1 (6 / 5)) x +
          (11 / 72 : ℝ) * cdf (uniformMeasure (6 / 5) (7 / 5)) x) := by
    rw [ofReal_cdf, hsum, ← ofReal_cdf (uniformMeasure (5 / 6) (11 / 12)) x,
      ← ofReal_cdf (uniformMeasure (11 / 12) 1) x,
      ← ofReal_cdf (uniformMeasure 1 (6 / 5)) x,
      ← ofReal_cdf (uniformMeasure (6 / 5) (7 / 5)) x]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have hc1 : 0 ≤ (11 / 24 : ℝ) * cdf (uniformMeasure (5 / 6) (11 / 12)) x :=
      mul_nonneg (by norm_num) (cdf_nonneg _ _)
    have hc2 : 0 ≤ (1 / 24 : ℝ) * cdf (uniformMeasure (11 / 12) 1) x :=
      mul_nonneg (by norm_num) (cdf_nonneg _ _)
    have hc3 : 0 ≤ (25 / 72 : ℝ) * cdf (uniformMeasure 1 (6 / 5)) x :=
      mul_nonneg (by norm_num) (cdf_nonneg _ _)
    have hc4 : 0 ≤ (11 / 72 : ℝ) * cdf (uniformMeasure (6 / 5) (7 / 5)) x :=
      mul_nonneg (by norm_num) (cdf_nonneg _ _)
    rw [← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hc1 hc2) hc3) hc4]
  have hnn : 0 ≤ (11 / 24 : ℝ) * cdf (uniformMeasure (5 / 6) (11 / 12)) x +
      (1 / 24 : ℝ) * cdf (uniformMeasure (11 / 12) 1) x +
      (25 / 72 : ℝ) * cdf (uniformMeasure 1 (6 / 5)) x +
      (11 / 72 : ℝ) * cdf (uniformMeasure (6 / 5) (7 / 5)) x := by
    have := cdf_nonneg (uniformMeasure (5 / 6) (11 / 12)) x
    have := cdf_nonneg (uniformMeasure (11 / 12) 1) x
    have := cdf_nonneg (uniformMeasure 1 (6 / 5)) x
    have := cdf_nonneg (uniformMeasure (6 / 5) (7 / 5)) x
    linarith
  have hto := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (cdf_nonneg _ _), ENNReal.toReal_ofReal hnn] at hto

/-- Explicit piecewise formula for `cdf closedEndpointCounterexampleMeasure`. -/
theorem cdf_closedEndpointCounterexampleMeasure_piecewise (x : ℝ) :
    cdf closedEndpointCounterexampleMeasure x =
      if x ≤ 5 / 6 then 0
      else if x ≤ 11 / 12 then (11 / 2 : ℝ) * (x - 5 / 6)
      else if x ≤ 1 then x / 2
      else if x ≤ 6 / 5 then 1 / 2 + (125 / 72 : ℝ) * (x - 1)
      else if x ≤ 7 / 5 then 61 / 72 + (55 / 72 : ℝ) * (x - 6 / 5)
      else 1 := by
  rw [cdf_closedEndpointCounterexampleMeasure_eq_sum]
  rcases le_or_gt x (5 / 6) with h1 | h1
  · rw [cdf_uniformMeasure_of_le (by norm_num) h1,
      cdf_uniformMeasure_of_le (by norm_num) (by linarith),
      cdf_uniformMeasure_of_le (by norm_num) (by linarith),
      cdf_uniformMeasure_of_le (by norm_num) (by linarith)]
    split_ifs <;> linarith
  · rcases le_or_gt x (11 / 12) with h2 | h2
    · rw [cdf_uniformMeasure_of_mem_Icc (by norm_num) ⟨h1.le, h2⟩,
        cdf_uniformMeasure_of_le (by norm_num) h2,
        cdf_uniformMeasure_of_le (by norm_num) (by linarith),
        cdf_uniformMeasure_of_le (by norm_num) (by linarith)]
      split_ifs <;> first | linarith | (norm_num; ring)
    · rcases le_or_gt x 1 with h3 | h3
      · rw [cdf_uniformMeasure_of_ge (by norm_num) h2.le,
          cdf_uniformMeasure_of_mem_Icc (by norm_num) ⟨h2.le, h3⟩,
          cdf_uniformMeasure_of_le (by norm_num) h3,
          cdf_uniformMeasure_of_le (by norm_num) (by linarith)]
        split_ifs <;> first | linarith | (norm_num; ring)
      · rcases le_or_gt x (6 / 5) with h4 | h4
        · rw [cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
            cdf_uniformMeasure_of_ge (by norm_num) h3.le,
            cdf_uniformMeasure_of_mem_Icc (by norm_num) ⟨h3.le, h4⟩,
            cdf_uniformMeasure_of_le (by norm_num) h4]
          split_ifs <;> first | linarith | (norm_num; ring)
        · rcases le_or_gt x (7 / 5) with h5 | h5
          · rw [cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
              cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
              cdf_uniformMeasure_of_ge (by norm_num) h4.le,
              cdf_uniformMeasure_of_mem_Icc (by norm_num) ⟨h4.le, h5⟩]
            split_ifs <;> first | linarith | (norm_num; ring)
          · rw [cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
              cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
              cdf_uniformMeasure_of_ge (by norm_num) (by linarith),
              cdf_uniformMeasure_of_ge (by norm_num) h5.le]
            split_ifs <;> linarith

private theorem strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictMonoOn f (Icc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · by_cases hbx : b ≤ x
    · exact h2 ⟨hbx, hxy.le.trans hy.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · have hxb : x < b := lt_of_not_ge hbx
      have hby : b < y := lt_of_not_ge hyb
      exact (h1 ⟨hx.1, hxb.le⟩ ⟨hx.1.trans hxb.le, le_rfl⟩ hxb).trans
        (h2 ⟨le_rfl, hby.le.trans hy.2⟩ ⟨hby.le, hy.2⟩ hby)

/-- Strict monotonicity of `cdf closedEndpointCounterexampleMeasure` on `[5 / 6, 7 / 5]`. -/
theorem strictMonoOn_cdf_closedEndpointCounterexampleMeasure :
    StrictMonoOn (cdf closedEndpointCounterexampleMeasure) (Icc (5 / 6) (7 / 5)) := by
  have hm1 : StrictMonoOn (cdf closedEndpointCounterexampleMeasure) (Icc (5 / 6) (11 / 12)) := by
    intro x hx y hy hxy
    rw [cdf_closedEndpointCounterexampleMeasure_eq_sum,
      cdf_closedEndpointCounterexampleMeasure_eq_sum]
    have hs := strictMonoOn_cdf_uniformMeasure (by norm_num : (5 / 6 : ℝ) < 11 / 12) hx hy hxy
    have h2 := monotone_cdf (uniformMeasure (11 / 12) 1) hxy.le
    have h3 := monotone_cdf (uniformMeasure 1 (6 / 5)) hxy.le
    have h4 := monotone_cdf (uniformMeasure (6 / 5) (7 / 5)) hxy.le
    linarith
  have hm2 : StrictMonoOn (cdf closedEndpointCounterexampleMeasure) (Icc (11 / 12) 1) := by
    intro x hx y hy hxy
    rw [cdf_closedEndpointCounterexampleMeasure_eq_sum,
      cdf_closedEndpointCounterexampleMeasure_eq_sum]
    have h1 := monotone_cdf (uniformMeasure (5 / 6) (11 / 12)) hxy.le
    have hs := strictMonoOn_cdf_uniformMeasure (by norm_num : (11 / 12 : ℝ) < 1) hx hy hxy
    have h3 := monotone_cdf (uniformMeasure 1 (6 / 5)) hxy.le
    have h4 := monotone_cdf (uniformMeasure (6 / 5) (7 / 5)) hxy.le
    linarith
  have hm3 : StrictMonoOn (cdf closedEndpointCounterexampleMeasure) (Icc 1 (6 / 5)) := by
    intro x hx y hy hxy
    rw [cdf_closedEndpointCounterexampleMeasure_eq_sum,
      cdf_closedEndpointCounterexampleMeasure_eq_sum]
    have h1 := monotone_cdf (uniformMeasure (5 / 6) (11 / 12)) hxy.le
    have h2 := monotone_cdf (uniformMeasure (11 / 12) 1) hxy.le
    have hs := strictMonoOn_cdf_uniformMeasure (by norm_num : (1 : ℝ) < 6 / 5) hx hy hxy
    have h4 := monotone_cdf (uniformMeasure (6 / 5) (7 / 5)) hxy.le
    linarith
  have hm4 : StrictMonoOn (cdf closedEndpointCounterexampleMeasure) (Icc (6 / 5) (7 / 5)) := by
    intro x hx y hy hxy
    rw [cdf_closedEndpointCounterexampleMeasure_eq_sum,
      cdf_closedEndpointCounterexampleMeasure_eq_sum]
    have h1 := monotone_cdf (uniformMeasure (5 / 6) (11 / 12)) hxy.le
    have h2 := monotone_cdf (uniformMeasure (11 / 12) 1) hxy.le
    have h3 := monotone_cdf (uniformMeasure 1 (6 / 5)) hxy.le
    have hs := strictMonoOn_cdf_uniformMeasure (by norm_num : (6 / 5 : ℝ) < 7 / 5) hx hy hxy
    linarith
  exact strictMonoOn_Icc_union (strictMonoOn_Icc_union hm1 hm2) (strictMonoOn_Icc_union hm3 hm4)

/-- Boundary CDF value `cdf closedEndpointCounterexampleMeasure (5 / 6) = 0`. -/
theorem cdf_closedEndpointCounterexampleMeasure_lower :
    cdf closedEndpointCounterexampleMeasure (5 / 6) = 0 := by
  rw [cdf_closedEndpointCounterexampleMeasure_piecewise]
  norm_num

/-- Boundary CDF value `cdf closedEndpointCounterexampleMeasure (7 / 5) = 1`. -/
theorem cdf_closedEndpointCounterexampleMeasure_upper :
    cdf closedEndpointCounterexampleMeasure (7 / 5) = 1 := by
  rw [cdf_closedEndpointCounterexampleMeasure_piecewise]
  norm_num

/-- The median of `closedEndpointCounterexampleMeasure` is `1`. -/
theorem quantile_closedEndpointCounterexampleMeasure_half :
    closedEndpointCounterexampleMeasure.quantile (1 / 2) = 1 := by
  have hmono := strictMonoOn_cdf_preimage_Ioo
    cdf_closedEndpointCounterexampleMeasure_lower
    cdf_closedEndpointCounterexampleMeasure_upper
    strictMonoOn_cdf_closedEndpointCounterexampleMeasure
  have h1 : cdf closedEndpointCounterexampleMeasure 1 = 1 / 2 := by
    rw [cdf_closedEndpointCounterexampleMeasure_piecewise]
    norm_num
  exact Measure.quantile_eq_of_cdf_eq closedEndpointCounterexampleMeasure hmono h1 (by norm_num)

/-- Exact threshold step size `thresholdStepSize closedEndpointCounterexampleMeasure = 11 / 25`. -/
theorem thresholdStepSize_closedEndpointCounterexampleMeasure :
    thresholdStepSize closedEndpointCounterexampleMeasure = 11 / 25 := by
  rw [thresholdStepSize_def, quantile_closedEndpointCounterexampleMeasure_half]
  let S : Set ℝ := {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ 1 ∧
    r = ((1 / b) ^ 2 - 1) / (1 - 2 * cdf closedEndpointCounterexampleMeasure b)}
  have hmem : (11 / 25 : ℝ) ∈ S := by
    refine ⟨5 / 6, by norm_num, by norm_num, ?_⟩
    rw [cdf_closedEndpointCounterexampleMeasure_lower]
    norm_num
  have hlb : ∀ r ∈ S, 11 / 25 ≤ r := by
    rintro r ⟨b, hb0, hbne, rfl⟩
    rw [cdf_closedEndpointCounterexampleMeasure_piecewise b]
    split_ifs with h1 h2 h3 h4 h5
    · have hsq : b ^ 2 ≤ (5 / 6 : ℝ) ^ 2 := by nlinarith
      have hdiv : (36 / 25 : ℝ) ≤ 1 / b ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hb0)]
        nlinarith
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * 0) = 1 / b ^ 2 - 1 := by ring
      linarith
    · have h56 : 5 / 6 < b := lt_of_not_ge h1
      have hden : 0 < 61 - 66 * b := by linarith
      have hden1 : 1 - 2 * ((11 / 2 : ℝ) * (b - 5 / 6)) ≠ 0 := by linarith
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * ((11 / 2 : ℝ) * (b - 5 / 6))) =
          6 * (1 - b ^ 2) / (b ^ 2 * (61 - 66 * b)) := by
        field_simp [hb0.ne', hden.ne', hden1]
        ring
      rw [heq, le_div_iff₀ (mul_pos (sq_pos_of_pos hb0) hden)]
      have hpoly : 25 * (6 * (1 - b ^ 2)) - 11 * (b ^ 2 * (61 - 66 * b)) =
          (6 * b - 5) * (121 * b ^ 2 - 36 * b - 30) := by ring
      have hfac1 : 0 < 6 * b - 5 := by linarith
      have hfac2 : 0 < 121 * b ^ 2 - 36 * b - 30 := by nlinarith
      nlinarith
    · have h1112 : 11 / 12 < b := lt_of_not_ge h2
      have h1b : 1 - b ≠ 0 := by
        intro h
        exact hbne (by linarith)
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * (b / 2)) = (1 + b) / b ^ 2 := by
        field_simp [hb0.ne', h1b]
        ring
      rw [heq, le_div_iff₀ (sq_pos_of_pos hb0)]
      nlinarith
    · have h1b : 1 < b := lt_of_not_ge h3
      have hden1 : 1 - 2 * (1 / 2 + (125 / 72 : ℝ) * (b - 1)) ≠ 0 := by linarith
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * (1 / 2 + (125 / 72 : ℝ) * (b - 1))) =
          36 * (b + 1) / (125 * b ^ 2) := by
        field_simp [hb0.ne', (sub_pos.mpr h1b).ne', hden1]
        ring
      rw [heq, le_div_iff₀ (by positivity)]
      have hpoly : 25 * (36 * (b + 1)) - 11 * (125 * b ^ 2) =
          25 * ((6 - 5 * b) * (11 * b + 6)) := by ring
      have hfac1 : 0 ≤ 6 - 5 * b := by linarith
      have hfac2 : 0 < 11 * b + 6 := by linarith
      nlinarith
    · have h65 : 6 / 5 < b := lt_of_not_ge h4
      have hden : 0 < 55 * b - 41 := by linarith
      have hsim : 1 - 2 * (61 / 72 + (55 / 72 : ℝ) * (b - 6 / 5)) = -(55 * b - 41) / 36 := by
        ring
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * (61 / 72 + (55 / 72 : ℝ) * (b - 6 / 5))) =
          36 * (b ^ 2 - 1) / (b ^ 2 * (55 * b - 41)) := by
        rw [hsim]
        field_simp [hb0.ne', hden.ne']
        ring
      rw [heq, le_div_iff₀ (mul_pos (sq_pos_of_pos hb0) hden)]
      have hpoly : 25 * (36 * (b ^ 2 - 1)) - 11 * (b ^ 2 * (55 * b - 41)) =
          (5 * b - 6) * (150 - 121 * b * (b - 1) + 4 * b) := by ring
      have hfac1 : 0 < 5 * b - 6 := by linarith
      have hfac2 : 0 < 150 - 121 * b * (b - 1) + 4 * b := by nlinarith
      nlinarith
    · have h75 : 7 / 5 < b := lt_of_not_ge h5
      have heq : ((1 / b) ^ 2 - 1) / (1 - 2 * 1) = 1 - 1 / b ^ 2 := by ring
      rw [heq]
      have hinv : 1 / b ^ 2 ≤ 25 / 49 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hb0) (by norm_num)]
        nlinarith
      linarith
  exact le_antisymm (csInf_le ⟨11 / 25, hlb⟩ hmem) (le_csInf ⟨11 / 25, hmem⟩ hlb)

/-- Single step from `5 / 6` at `d = 11 / 25` reaches `6 / 5`. -/
theorem closedEndpointCounterexample_step_five_sixths :
    nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0 (5 / 6) = 6 / 5 := by
  rw [nonAtomicMap_one_zero, cdf_closedEndpointCounterexampleMeasure_lower]
  norm_num

/-- Single step from `6 / 5` at `d = 11 / 25` returns to `5 / 6`. -/
theorem closedEndpointCounterexample_step_six_fifths :
    nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0 (6 / 5) = 5 / 6 := by
  rw [nonAtomicMap_one_zero, cdf_closedEndpointCounterexampleMeasure_piecewise]
  norm_num

/-- Even iterates of the closed-endpoint orbit starting at `5 / 6` stay at `5 / 6`. -/
theorem closedEndpointCounterexample_orbit_even (k : ℕ) :
    (nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0)^[2 * k] (5 / 6) =
      5 / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_one, closedEndpointCounterexample_step_five_sixths,
      closedEndpointCounterexample_step_six_fifths, ih]

/-- Odd iterates of the closed-endpoint orbit starting at `5 / 6` stay at `6 / 5`. -/
theorem closedEndpointCounterexample_orbit_odd (k : ℕ) :
    (nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0)^[2 * k + 1] (5 / 6) =
      6 / 5 := by
  rw [Function.iterate_succ_apply', closedEndpointCounterexample_orbit_even,
    closedEndpointCounterexample_step_five_sixths]

/-- At the closed endpoint `d = thresholdStepSize closedEndpointCounterexampleMeasure = 11 / 25`,
the orbit starting at `5 / 6` does not converge to `1` (`README.md#formalization-notes`
counterexample to Theorem 3.6). -/
theorem closedEndpointCounterexample_not_tendsto :
    ¬ Tendsto
      (fun t ↦ (nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0)^[t] (5 / 6))
      atTop (𝓝 1) := by
  intro htend
  have hsub : Tendsto
      (fun k : ℕ ↦
        (nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0)^[2 * k] (5 / 6))
      atTop (𝓝 1) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hconst :
      (fun k : ℕ ↦
        (nonAtomicMap closedEndpointCounterexampleMeasure (11 / 25) 1 0)^[2 * k] (5 / 6)) =
        fun _ ↦ (5 / 6 : ℝ) :=
    funext closedEndpointCounterexample_orbit_even
  rw [hconst, tendsto_const_nhds_iff] at hsub
  norm_num at hsub

/-- Threshold value at `w = 1` for $\mathrm{Uniform}[1/2, 3/2]$. -/
theorem thresholdStepSize_uniform_half_three_halves :
    thresholdStepSize (uniformMeasure (1 / 2) (3 / 2)) = 5 / 9 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [← h1, ← h2, thresholdStepSize_uniform_symm zero_lt_one (by norm_num)]
  norm_num

/-- Sanity check for Example 3.7 at $w = 1$: the threshold is $5/9$ (not $5/3$). -/
private lemma uniform_symm_exponent_erratum :
    thresholdStepSize (uniformMeasure (1 - 1 / 2) (1 + 1 / 2)) = 5 / 9 ∧
      thresholdStepSize (uniformMeasure (1 - 1 / 2) (1 + 1 / 2)) ≠ (1 * (4 + 1)) / (2 + 1) := by
  have hval : thresholdStepSize (uniformMeasure (1 - 1 / 2) (1 + 1 / 2)) = 5 / 9 := by
    rw [thresholdStepSize_uniform_symm zero_lt_one (by norm_num)]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- Allowing negative $b$ in the infimum defining $d_F$ admits $b = -2 b^*$ whenever $F(0) = 0$
and $b^* > 0$, producing a negative ratio $-3 / 4$ (domain note on Theorem 3.6). -/
theorem unrestricted_ratio_at_neg_two_quantile {μ : Measure ℝ} {L U : ℝ}
    (hcont : Continuous (cdf μ)) (hL0 : 0 < L) (hcdfL : cdf μ L = 0) (hcdfU : cdf μ U = 1) :
    let bStar := μ.quantile (1 / 2);
    -2 * bStar < 0 ∧ -2 * bStar ≠ bStar ∧
      ((bStar / (-2 * bStar)) ^ 2 - 1) / (1 - 2 * cdf μ (-2 * bStar)) = -3 / 4 := by
  have hmem := quantile_half_mem_Ioo hcont hcdfL hcdfU
  have hbStar0 : 0 < μ.quantile (1 / 2) := hL0.trans hmem.1
  have hneg : -2 * μ.quantile (1 / 2) < 0 := by linarith
  have hcdf0 : cdf μ (-2 * μ.quantile (1 / 2)) = 0 :=
    le_antisymm ((monotone_cdf μ (hneg.le.trans hL0.le)).trans_eq hcdfL) (cdf_nonneg _ _)
  refine ⟨hneg, by linarith, ?_⟩
  rw [hcdf0]
  field_simp [hbStar0.ne']
  ring

/-- Concrete witness on $\mathrm{Uniform}[1, 3]$ showing that without the $b > 0$ domain
restriction, $b = -4$ belongs to the unrestricted set with ratio $-3 / 4 < 0$ and drags its
infimum below $-3 / 4$. -/
theorem unrestricted_thresholdStepSize_neg_witness :
    let μ := uniformMeasure 1 3;
    let S_unrestricted := {r : ℝ | ∃ b : ℝ, b ≠ μ.quantile (1 / 2) ∧
      r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)};
    (-3 / 4 : ℝ) ∈ S_unrestricted ∧ BddBelow S_unrestricted ∧ sInf S_unrestricted ≤ -3 / 4 := by
  let μ := uniformMeasure 1 3
  let S_unrestricted := {r : ℝ | ∃ b : ℝ, b ≠ μ.quantile (1 / 2) ∧
    r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)}
  have hq : μ.quantile (1 / 2) = 2 := by
    rw [quantile_uniformMeasure_half (by norm_num : (1 : ℝ) < 3)]
    norm_num
  have hmem : (-3 / 4 : ℝ) ∈ S_unrestricted := by
    refine ⟨-4, by rw [hq]; norm_num, ?_⟩
    rw [hq, cdf_uniformMeasure_of_le (by norm_num : (1 : ℝ) < 3) (by norm_num)]
    norm_num
  have hbdd : BddBelow S_unrestricted := by
    refine ⟨-1, ?_⟩
    rintro r ⟨b, hbne, rfl⟩
    rw [hq]
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · rw [cdf_uniformMeasure_of_le (by norm_num : (1 : ℝ) < 3) (by linarith)]
      have hsq : 0 ≤ (2 / b) ^ 2 := sq_nonneg _
      linarith
    · rw [cdf_uniformMeasure_of_le (by norm_num : (1 : ℝ) < 3) (by norm_num)]
      norm_num
    · have hL : cdf μ 1 = 0 := cdf_uniformMeasure_of_le (by norm_num) le_rfl
      have hU : cdf μ 3 = 1 := cdf_uniformMeasure_of_ge (by norm_num) le_rfl
      have hpos := thresholdStepSize_set_pos (continuous_cdf_uniformMeasure (by norm_num))
        (by norm_num : (0 : ℝ) ≤ 1) hL hU (strictMonoOn_cdf_uniformMeasure (by norm_num))
        hb_pos hbne
      rw [hq] at hpos
      linarith
  exact ⟨hmem, hbdd, csInf_le hbdd hmem⟩

end ErrataCounterexamples

end Papers.arxiv_2102_10567
