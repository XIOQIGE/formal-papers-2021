module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.Basic

/-!
# Stirling Numbers, Factorial Cumulants, Dispersion Index, and Pseudo Compound Poisson Laws

This module develops the combinatorial, analytic, and moment-cumulant foundations for
`ℕ`-valued probability distributions used in `arXiv:2103.10471v1` (Aly and Bouzar, 2021), under
standard Lean axioms. Factorial cumulants (`factorialCumulant`) and count cumulants
(`countCumulant`) are defined via one-sided iterated derivatives on `Set.Iic 0` at `0`, so all
Stirling conversions, Smith's recursions, convolution additivity, and affine argument scaling hold
assuming only finite polynomial moments; under a two-sided exponential moment around `0`,
`countCumulant` coincides with `ProbabilityTheory.cumulant` and `t ↦ Real.log (pgf id μ (1 + t))`
is analytic at `0`.

## Main declarations

- Stirling numbers: `Papers.arxiv_2103_10471.stirlingSecond_zero_zero`,
  `Papers.arxiv_2103_10471.stirlingSecond_zero_of_one_le`,
  `Papers.arxiv_2103_10471.stirlingSecond_of_one_le_zero`,
  `Papers.arxiv_2103_10471.stirlingSecond_eq_sum`,
  `Papers.arxiv_2103_10471.signedStirlingFirst_succ_succ_errata_witness`.
- Cumulants and regularity: `Papers.arxiv_2103_10471.integrable_pow_natCast_of_le`,
  `Papers.arxiv_2103_10471.integrable_pow_natCast_iff_forall_descFactorial`,
  `Papers.arxiv_2103_10471.factorialCumulant`, `Papers.arxiv_2103_10471.countCumulant`,
  `Papers.arxiv_2103_10471.countCumulant_eq_cumulant`,
  `Papers.arxiv_2103_10471.factorialCumulant_eq_iteratedDeriv`,
  `Papers.arxiv_2103_10471.analyticAt_log_pgf_one_add`,
  `Papers.arxiv_2103_10471.hasFPowerSeriesAt_log_pgf_one_add`,
  `Papers.arxiv_2103_10471.contDiffWithinAt_pgf_one_add`,
  `Papers.arxiv_2103_10471.iteratedDerivWithin_pgf_one_add`,
  `Papers.arxiv_2103_10471.contDiffWithinAt_log_pgf_one_add`,
  `Papers.arxiv_2103_10471.contDiffWithinAt_log_pgf_exp`,
  `Papers.arxiv_2103_10471.contDiffWithinAt_pgf_exp`,
  `Papers.arxiv_2103_10471.iteratedDerivWithin_pgf_exp_eq_moment`.
- Convolution, scaling, and conversions: `Papers.arxiv_2103_10471.integrable_pow_natCast_conv`,
  `Papers.arxiv_2103_10471.integrable_pow_natCast_convolutionPower`,
  `Papers.arxiv_2103_10471.factorialCumulant_conv`,
  `Papers.arxiv_2103_10471.countCumulant_conv`,
  `Papers.arxiv_2103_10471.factorialCumulant_convolutionPower`,
  `Papers.arxiv_2103_10471.countCumulant_convolutionPower`,
  `Papers.arxiv_2103_10471.factorialCumulant_of_pgf_comp_affine`,
  `Papers.arxiv_2103_10471.countCumulant_eq_sum_stirlingSecond_factorialCumulant`,
  `Papers.arxiv_2103_10471.cumulant_eq_sum_stirlingSecond_factorialCumulant`,
  `Papers.arxiv_2103_10471.factorialCumulant_eq_sum_signedStirlingFirst_countCumulant`,
  `Papers.arxiv_2103_10471.factorialCumulant_eq_sum_signedStirlingFirst_cumulant`,
  `Papers.arxiv_2103_10471.moment_natCast_eq_sum_stirlingSecond_factorialMoment`,
  `Papers.arxiv_2103_10471.factorialMoment_natCast_eq_sum_signedStirlingFirst_moment`,
  `Papers.arxiv_2103_10471.moment_natCast_eq_sum_choose_countCumulant`,
  `Papers.arxiv_2103_10471.moment_natCast_eq_sum_choose_cumulant`,
  `Papers.arxiv_2103_10471.countCumulant_eq_moment_sub_sum`,
  `Papers.arxiv_2103_10471.cumulant_natCast_eq_moment_sub_sum`,
  `Papers.arxiv_2103_10471.countCumulant_one`, `Papers.arxiv_2103_10471.countCumulant_two`,
  `Papers.arxiv_2103_10471.factorialCumulant_one`,
  `Papers.arxiv_2103_10471.factorialCumulant_two`.
- Dispersion and pseudo compound Poisson laws: `Papers.arxiv_2103_10471.countMean`,
  `Papers.arxiv_2103_10471.countVariance`, `Papers.arxiv_2103_10471.dispersionIndex`,
  `Papers.arxiv_2103_10471.IsUnderdispersed`, `Papers.arxiv_2103_10471.IsEquidispersed`,
  `Papers.arxiv_2103_10471.IsOverdispersed`,
  `Papers.arxiv_2103_10471.dispersionIndex_lt_one_iff`,
  `Papers.arxiv_2103_10471.isEquidispersed_poissonMeasure`, `Papers.arxiv_2103_10471.IsPCPD`,
  `Papers.arxiv_2103_10471.isPCPD_poissonMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`):
  - `\label{Stirling_2}` (lines 300–306): `stirlingSecond_zero_zero`,
    `stirlingSecond_zero_of_one_le`, `stirlingSecond_of_one_le_zero`, `stirlingSecond_eq_sum`.
  - `\label{cumfaccum_1}` (lines 359–370):
    `countCumulant_eq_sum_stirlingSecond_factorialCumulant`,
    `cumulant_eq_sum_stirlingSecond_factorialCumulant`.
  - Section 2, Remark 3 (lines 416–427): `countCumulant_zero`, `factorialCumulant_zero`,
    `countCumulant_one`, `countCumulant_two`, `factorialCumulant_one`, `factorialCumulant_two`,
    `IsUnderdispersed`, `IsEquidispersed`, `IsOverdispersed`.
  - `\label{momfacmom}` (lines 485–490): `moment_natCast_eq_sum_stirlingSecond_factorialMoment`.
  - `\label{cum_from_mom}` (lines 630–635): `countCumulant_eq_moment_sub_sum`,
    `cumulant_natCast_eq_moment_sub_sum`.
  - `\label{factcum_cum}` (lines 639–645):
    `factorialCumulant_eq_sum_signedStirlingFirst_countCumulant`,
    `factorialCumulant_eq_sum_signedStirlingFirst_cumulant`.
  - `\label{Stirling_1}` (lines 646–651): `Nat.signedStirlingFirst` (from `PaperLib`),
    `Nat.signedStirlingFirst_succ_succ`, `Nat.signedStirlingFirst_succ_zero`,
    `Nat.signedStirlingFirst_zero_zero`, `signedStirlingFirst_succ_succ_errata_witness`.
  - `\label{pcpd_pgf}` (lines 676–684): `IsPCPD`, `isPCPD_def`, `isPCPD_iff`,
    `isPCPD_poissonMeasure`.
  - `\label{mom_cum}` (lines 1451–1456): `moment_natCast_eq_sum_choose_countCumulant`,
    `moment_natCast_eq_sum_choose_cumulant`.
  - `\label{facmom_mom}` (lines 1457–1463):
    `factorialMoment_natCast_eq_sum_signedStirlingFirst_moment`.

## Formalization notes

- `arXiv:2103.10471v1`, `main.tex` line 649 (`\label{Stirling_1}`): the recurrence is printed as
  $s(r+1, j) = s(r, j-1) - n s(r, j)$ with $n$ in place of $r$ (and line 651 writes
  $s(n, 0) = 0$, which requires $n \ge 1$ since $s(0, 0) = 1$). The witness
  `Papers.arxiv_2103_10471.signedStirlingFirst_succ_succ_errata_witness` shows the discrepancy for
  $n = 0$ at $(r, j) = (2, 2)$, and `Nat.signedStirlingFirst_succ_succ` gives the corrected
  identity with coefficient $r$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ContDiff ENNReal NNReal ProbabilityTheory Topology fwdDiff

namespace Papers.arxiv_2103_10471

/-! ### Stirling numbers of the first and second kind -/

section Stirling

/-- Boundary value $S(0, 0) = 1$ for Stirling numbers of the second kind. -/
theorem stirlingSecond_zero_zero : Nat.stirlingSecond 0 0 = 1 := rfl

/-- Boundary value $S(0, k) = 0$ for $1 \le k$. -/
theorem stirlingSecond_zero_of_one_le {k : ℕ} (hk : 1 ≤ k) : Nat.stirlingSecond 0 k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Boundary value $S(r, 0) = 0$ for $1 \le r$. -/
theorem stirlingSecond_of_one_le_zero {r : ℕ} (hr : 1 ≤ r) : Nat.stirlingSecond r 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- Explicit alternating binomial sum formula for Stirling numbers of the second kind:
$S(r, j) = \frac{1}{j!} \sum_{k=0}^j (-1)^{j-k} \binom{j}{k} k^r$. -/
theorem stirlingSecond_eq_sum (r j : ℕ) :
    (Nat.stirlingSecond r j : ℝ) = (1 / (j.factorial : ℝ)) *
      ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ r := by
  have hdiff := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum j (fun t : ℝ ↦ t ^ r) 1 0
  rw [TauCeti.fwdDiff_iter_pow_apply_zero] at hdiff
  have hmul := congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ j * x) hdiff
  have hsignL : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j.factorial : ℝ) * (r.stirlingSecond j : ℝ))) =
      (j.factorial : ℝ) * (r.stirlingSecond j : ℝ) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [hsignL, mul_sum] at hmul
  have hrhs : ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * ((-1 : ℝ) ^ k * (j.choose k : ℝ) * (0 + k • (1 : ℝ)) ^ r) =
      ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ r := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (j - k) := by
      have hexp : j + k = 2 * k + (j - k) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]; simp
    simp only [nsmul_eq_mul, mul_one, zero_add]
    rw [← mul_assoc, ← mul_assoc, hsign]
  rw [hrhs] at hmul
  rw [← hmul, one_div, inv_mul_cancel_left₀ (by positivity)]

/-- Witness showing that replacing `r` by `n = 0` in `\label{Stirling_1}` (`main.tex` line 649)
fails at `(r, j) = (2, 2)`, where `s(3, 2) = -3 ≠ -1 = s(2, 1) - 0 * s(2, 2)`. -/
theorem signedStirlingFirst_succ_succ_errata_witness :
    Nat.signedStirlingFirst (2 + 1) 2 ≠
      Nat.signedStirlingFirst 2 1 - (0 : ℤ) * Nat.signedStirlingFirst 2 2 := by
  rw [Nat.signedStirlingFirst_succ_succ 2 1, Nat.signedStirlingFirst_succ_succ 1 0]
  simp

end Stirling

/-! ### Moment integrability, cumulants, and left-sided regularity -/

section CumulantDefs

/-- If the $r$-th polynomial moment of a finite measure on `ℕ` is finite, then every lower-order
moment $j \le r$ is also finite. -/
theorem integrable_pow_natCast_of_le {μ : Measure ℕ} [IsFiniteMeasure μ] {r j : ℕ} (hj : j ≤ r)
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ j) μ := by
  refine ((integrable_const (1 : ℝ)).add hr).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne k 0 with rfl | hk0
  · rcases j with _ | j
    · simp
    · simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow]
      simpa only [Pi.add_apply] using
        add_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg (α := ℝ) 0) r)
  · exact (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0) hj).trans
      (le_add_of_nonneg_left zero_le_one)

/-- For a finite measure on `ℕ`, finiteness of the $r$-th raw moment is equivalent to finiteness
of all falling-factorial moments of order $j \le r$. -/
theorem integrable_pow_natCast_iff_forall_descFactorial {μ : Measure ℕ} [IsFiniteMeasure μ]
    (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ ↔
      ∀ j ≤ r, Integrable (fun k : ℕ ↦ (k.descFactorial j : ℝ)) μ := by
  refine ⟨fun hr j hj ↦ integrable_descFactorial_of_integrable_pow_natCast
    (integrable_pow_natCast_of_le hj hr), fun hdesc ↦ ?_⟩
  have hpow : (fun k : ℕ ↦ (k : ℝ) ^ r) = fun k : ℕ ↦
      ∑ j ∈ Finset.range (r + 1), (Nat.stirlingSecond r j : ℝ) * (k.descFactorial j : ℝ) := by
    ext k; exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k r
  rw [hpow]
  exact integrable_finsetSum (Finset.range (r + 1)) fun j hj ↦
    (hdesc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _

/-- The $r$-th factorial cumulant of `μ : Measure ℕ`, defined as the $r$-th left-sided derivative
within `Set.Iic 0` at `0` of `t ↦ Real.log (pgf id μ (1 + t))`. -/
noncomputable def factorialCumulant (μ : Measure ℕ) (r : ℕ) : ℝ :=
  iteratedDerivWithin r (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) (Set.Iic 0) 0

theorem factorialCumulant_def (μ : Measure ℕ) (r : ℕ) :
    factorialCumulant μ r =
      iteratedDerivWithin r (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) (Set.Iic 0) 0 := rfl

/-- The $r$-th count cumulant of `μ : Measure ℕ`, defined as the $r$-th left-sided derivative
within `Set.Iic 0` at `0` of `t ↦ Real.log (pgf id μ (Real.exp t))`. -/
noncomputable def countCumulant (μ : Measure ℕ) (r : ℕ) : ℝ :=
  iteratedDerivWithin r (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) (Set.Iic 0) 0

theorem countCumulant_def (μ : Measure ℕ) (r : ℕ) :
    countCumulant μ r =
      iteratedDerivWithin r (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) (Set.Iic 0) 0 := rfl

@[simp, grind =] theorem factorialCumulant_zero_measure (r : ℕ) :
    factorialCumulant (0 : Measure ℕ) r = 0 := by
  simp [factorialCumulant_def, iteratedDerivWithin_fun_const_zero]

@[simp, grind =] theorem countCumulant_zero_measure (r : ℕ) :
    countCumulant (0 : Measure ℕ) r = 0 := by
  simp [countCumulant_def, iteratedDerivWithin_fun_const_zero]

/-- For a zero or probability measure on `ℕ`, the zeroth factorial cumulant vanishes. -/
@[simp, grind =] theorem factorialCumulant_zero (μ : Measure ℕ) [IsZeroOrProbabilityMeasure μ] :
    factorialCumulant μ 0 = 0 := by
  rw [factorialCumulant_def, iteratedDerivWithin_zero]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;> simp

/-- For a zero or probability measure on `ℕ`, the zeroth count cumulant vanishes. -/
@[simp, grind =] theorem countCumulant_zero (μ : Measure ℕ) [IsZeroOrProbabilityMeasure μ] :
    countCumulant μ 0 = 0 := by
  rw [countCumulant_def, iteratedDerivWithin_zero]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;> simp

@[simp, grind =] theorem factorialCumulant_dirac_zero (r : ℕ) :
    factorialCumulant (Measure.dirac 0) r = 0 := by
  have hfun : (fun t : ℝ ↦ Real.log (pgf id (Measure.dirac 0) (1 + t))) = fun _ ↦ (0 : ℝ) := by
    ext t; simp [pgf_def]
  rw [factorialCumulant_def, hfun, iteratedDerivWithin_fun_const_zero]

@[simp, grind =] theorem countCumulant_dirac_zero (r : ℕ) :
    countCumulant (Measure.dirac 0) r = 0 := by
  have hfun : (fun t : ℝ ↦ Real.log (pgf id (Measure.dirac 0) (Real.exp t))) =
      fun _ ↦ (0 : ℝ) := by
    ext t; simp [pgf_def]
  rw [countCumulant_def, hfun, iteratedDerivWithin_fun_const_zero]

end CumulantDefs

section AnalyticExpCase

private lemma integrable_pow_natCast_of_mem_interior {μ : Measure ℕ}
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ := by
  simpa [Function.comp_def] using (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
    (by fun_prop) (by fun_prop)).1 (integrable_pow_of_zero_mem_interior_integrableExpSet hExp r)

/-- When `0 ∈ interior (integrableExpSet id (μ.map Nat.cast))`, `countCumulant` agrees with
`ProbabilityTheory.cumulant`. -/
theorem countCumulant_eq_cumulant {μ : Measure ℕ}
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) (r : ℕ) :
    countCumulant μ r = cumulant id r (μ.map (Nat.cast : ℕ → ℝ)) := by
  have hcgf : (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) =
      cgf id (μ.map (Nat.cast : ℕ → ℝ)) := by
    ext t; rw [cgf, mgf_id_map_natCast]
  rw [countCumulant_def, cumulant_def, hcgf]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    (contDiffAt_cgf_of_mem_interior hExp) Set.self_mem_Iic

/-- When `0 ∈ interior (integrableExpSet id (μ.map Nat.cast))`, `t ↦ Real.log (pgf id μ (1 + t))`
is analytic at `0`. -/
theorem analyticAt_log_pgf_one_add {μ : Measure ℕ}
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) 0 := by
  have hfin : IsFiniteMeasure (μ.map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.isFiniteMeasure_of_zero_mem_integrableExpSet (interior_subset hExp)
  have hfinμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← Set.preimage_univ (f := (Nat.cast : ℕ → ℝ)),
      ← Measure.map_apply (by fun_prop) MeasurableSet.univ]
    exact hfin.measure_univ_lt_top
  by_cases hμ : μ = 0
  · subst hμ; simp only [pgf_zero_measure, Pi.zero_apply, Real.log_zero]; exact analyticAt_const
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hExp)
    have hmem : δ / 2 ∈ integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)) :=
      hsub (by simpa [abs_of_pos hδ] using half_lt_self hδ)
    have ht_int : Integrable (fun k : ℕ ↦ Real.exp (δ / 2 * (k : ℝ))) μ := by
      simpa [integrableExpSet, Function.comp_def] using
        (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).1 hmem
    have h1_mem : (1 : ℝ) ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal (Real.exp (δ / 2))) := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_one,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      exact Real.one_lt_exp_iff.mpr (half_pos hδ)
    have hpgf1 : AnalyticAt ℝ (pgf id μ) 1 :=
      (hasFPowerSeriesOnBall_pgf_of_integrable_exp_mul_natCast ht_int).analyticAt_of_mem h1_mem
    have hlin : AnalyticAt ℝ (fun x : ℝ ↦ (1 : ℝ) + x) 0 := analyticAt_const.add analyticAt_id
    have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ pgf id μ (1 + x)) 0 := by
      simpa only [Function.comp_def] using hpgf1.comp_of_eq hlin (by simp)
    have hpos : 0 < pgf id μ (1 + 0) := by
      rw [add_zero, pgf_one, measureReal_def]
      exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hμ) (measure_ne_top μ _)
    exact hcomp.log hpos

/-- Under a two-sided exponential moment around `0`, `factorialCumulant` agrees with
`iteratedDeriv` at `0`. -/
theorem factorialCumulant_eq_iteratedDeriv {μ : Measure ℕ}
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) (r : ℕ) :
    factorialCumulant μ r =
      iteratedDeriv r (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) 0 := by
  rw [factorialCumulant_def]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    (analyticAt_log_pgf_one_add hExp).contDiffAt Set.self_mem_Iic

/-- Under a two-sided exponential moment around `0`, `t ↦ Real.log (pgf id μ (1 + t))` has
formal power series at `0` with coefficients `factorialCumulant μ r / r!`. -/
theorem hasFPowerSeriesAt_log_pgf_one_add {μ : Measure ℕ}
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) :
    HasFPowerSeriesAt (fun t : ℝ ↦ Real.log (pgf id μ (1 + t)))
      (FormalMultilinearSeries.ofScalars ℝ fun r ↦ factorialCumulant μ r / r.factorial) 0 := by
  convert (analyticAt_log_pgf_one_add hExp).hasFPowerSeriesAt using 2
  ext r; rw [factorialCumulant_eq_iteratedDeriv hExp r]

end AnalyticExpCase

section LeftSidedRegularity

private lemma set_Icc_eventuallyEq_Iic {a : ℝ} (ha : a < 0) :
    Set.Icc a 0 =ᶠ[𝓝 (0 : ℝ)] Set.Iic 0 := by
  filter_upwards [Ici_mem_nhds ha] with t ht
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩

private lemma iteratedDerivWithin_Iic_eq_Icc (f : ℝ → ℝ) (j : ℕ) {a : ℝ} (ha : a < 0) :
    iteratedDerivWithin j f (Set.Iic 0) 0 = iteratedDerivWithin j f (Set.Icc a 0) 0 := by
  simp only [iteratedDerivWithin]
  rw [iteratedFDerivWithin_congr_set (set_Icc_eventuallyEq_Iic ha).symm]

private lemma pgf_pos_of_pos_le_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : 0 < pgf id μ z := by
  rw [← Real.exp_log hz0, pgf_exp]
  have hint : Integrable (fun k : ℕ ↦ Real.exp (Real.log z * (k : ℝ))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz0.le hz1) (Nat.cast_nonneg k))
  exact mgf_pos hint

private lemma contDiffOn_pgf_one_add_Icc {μ : Measure ℕ} [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffOn ℝ r (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Icc (-1 / 2 : ℝ) 0) ∧
      ∀ j ≤ r, Set.EqOn
        (iteratedDerivWithin j (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Icc (-1 / 2 : ℝ) 0))
        (fun t ↦ if t = 0 then factorialMoment (fun k : ℕ ↦ (k : ℝ)) j μ
          else iteratedDeriv j (pgf id μ) (1 + t))
        (Set.Icc (-1 / 2 : ℝ) 0) := by
  have hab : (-1 / 2 : ℝ) < 0 := by norm_num
  let J : ℕ → ℝ → ℝ := fun j t ↦
    if t = 0 then factorialMoment (fun k : ℕ ↦ (k : ℝ)) j μ
    else iteratedDeriv j (pgf id μ) (1 + t)
  have hzero : Set.EqOn (J 0) (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Icc (-1 / 2 : ℝ) 0) := by
    intro t _; by_cases ht : t = 0 <;> simp [J, ht, factorialMoment_zero_right, pgf_one]
  have hdesc := (integrable_pow_natCast_iff_forall_descFactorial r).1 hr
  have hc : ∀ j ≤ r, ContinuousOn (J j) (Set.Icc (-1 / 2 : ℝ) 0) := by
    intro j hj t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht0
    · have htend := tendsto_iteratedDeriv_pgf_nhdsLT_one (hdesc j hj)
      rw [← factorialMoment_natCast] at htend
      have hshift : Tendsto (fun s : ℝ ↦ 1 + s) (𝓝[<] 0) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ 1 + s) ?_
          (eventually_mem_nhdsWithin.mono fun s hs ↦
            Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp hs]))
        simpa using ((continuous_const_add (1 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hcongr : J j =ᶠ[𝓝[Set.Ico (-1 / 2 : ℝ) 0] 0]
          fun s : ℝ ↦ iteratedDeriv j (pgf id μ) (1 + s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs; simp [J, hs.2.ne]
      have htend_ico : Tendsto (J j) (𝓝[Set.Ico (-1 / 2 : ℝ) 0] 0) (𝓝 (J j 0)) := by
        simpa [J] using ((htend.comp hshift).mono_left
          (nhdsWithin_mono _ Set.Ico_subset_Iio_self)).congr' hcongr.symm
      rw [ContinuousWithinAt, ← Set.insert_right_Ico hab.le, nhdsWithin_insert, tendsto_sup]
      exact ⟨tendsto_pure_nhds _ _, htend_ico⟩
    · have h1t : 1 + t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have han : AnalyticAt ℝ (iteratedDeriv j (pgf id μ)) (1 + t) := by
        rw [iteratedDeriv_eq_iterate]; exact (analyticOnNhd_pgf μ).iterated_deriv j (1 + t) h1t
      have hev : J j =ᶠ[𝓝 t] fun s : ℝ ↦ iteratedDeriv j (pgf id μ) (1 + s) := by
        filter_upwards [Iio_mem_nhds ht0] with s hs; simp [J, hs.ne]
      exact ((han.continuousAt.comp (f := fun s : ℝ ↦ 1 + s)
        (by fun_prop)).congr hev.symm).continuousWithinAt
  have hd : ∀ j < r, ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) 0, HasDerivAt (J j) (J (j + 1) t) t := by
    intro j _ t ht
    have h1t : 1 + t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have han : AnalyticAt ℝ (iteratedDeriv j (pgf id μ)) (1 + t) := by
      rw [iteratedDeriv_eq_iterate]; exact (analyticOnNhd_pgf μ).iterated_deriv j (1 + t) h1t
    have hderiv_pgf : HasDerivAt (iteratedDeriv j (pgf id μ))
        (iteratedDeriv (j + 1) (pgf id μ) (1 + t)) (1 + t) := by
      rw [iteratedDeriv_succ]; exact han.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv j (pgf id μ) (1 + s))
        (iteratedDeriv (j + 1) (pgf id μ) (1 + t)) t := by
      simpa only [Function.comp_def, mul_one] using
        hderiv_pgf.comp t ((hasDerivAt_id t).const_add 1)
    have hev : J j =ᶠ[𝓝 t] fun s : ℝ ↦ iteratedDeriv j (pgf id μ) (1 + s) := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs; simp [J, hs.ne]
    simpa [J, ht.2.ne] using hcomp.congr_of_eventuallyEq hev
  exact ⟨TauCeti.contDiffOn_Icc_of_continuous_jet hzero hc hd,
    fun j hj ↦ TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab hzero hc hd hj⟩

/-- Under `[IsFiniteMeasure μ]` and a finite $r$-th moment, `t ↦ pgf id μ (1 + t)` is $C^r$
within `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_pgf_one_add {μ : Measure ℕ} [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffWithinAt ℝ r (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Iic 0) 0 :=
  ((contDiffOn_pgf_one_add_Icc hr).1 (0 : ℝ) ⟨by norm_num, le_rfl⟩).congr_set
    (set_Icc_eventuallyEq_Iic (by norm_num))

/-- Under `[IsFiniteMeasure μ]` and a finite $r$-th moment, the $j$-th left-sided derivative of
`t ↦ pgf id μ (1 + t)` at `0` (`j ≤ r`) equals `factorialMoment (fun k : ℕ ↦ (k : ℝ)) j μ`. -/
theorem iteratedDerivWithin_pgf_one_add {μ : Measure ℕ} [IsFiniteMeasure μ] {r j : ℕ}
    (hj : j ≤ r) (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    iteratedDerivWithin j (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Iic 0) 0 =
      factorialMoment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  rw [iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0),
    (contDiffOn_pgf_one_add_Icc hr).2 j hj ⟨by norm_num, le_rfl⟩]
  simp

private lemma contDiffOn_log_pgf_one_add_Icc {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffOn ℝ r (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) (Set.Icc (-1 / 2 : ℝ) 0) :=
  (contDiffOn_pgf_one_add_Icc hr).1.log fun t ht ↦
    (pgf_pos_of_pos_le_one (by linarith [ht.1]) (by linarith [ht.2])).ne'

private lemma mapsTo_exp_sub_one_Icc :
    Set.MapsTo (fun t : ℝ ↦ Real.exp t - 1) (Set.Icc (-1 / 2 : ℝ) 0) (Set.Icc (-1 / 2 : ℝ) 0) :=
  fun _ ht ↦ ⟨(by linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)] :
    (-1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) - 1).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr ht.1) 1), sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht.2)⟩

/-- Under `[IsProbabilityMeasure μ]` and a finite $r$-th moment,
`t ↦ Real.log (pgf id μ (1 + t))` is $C^r$ within `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_log_pgf_one_add {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffWithinAt ℝ r (fun t : ℝ ↦ Real.log (pgf id μ (1 + t))) (Set.Iic 0) 0 :=
  ((contDiffOn_log_pgf_one_add_Icc hr) (0 : ℝ) ⟨by norm_num, le_rfl⟩).congr_set
    (set_Icc_eventuallyEq_Iic (by norm_num))

private lemma contDiffOn_pgf_exp_Icc {μ : Measure ℕ} [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffOn ℝ r (fun t : ℝ ↦ pgf id μ (Real.exp t)) (Set.Icc (-1 / 2 : ℝ) 0) := by
  have hcomp : (fun t : ℝ ↦ pgf id μ (Real.exp t)) =
      (fun u : ℝ ↦ pgf id μ (1 + u)) ∘ fun t : ℝ ↦ Real.exp t - 1 := by ext t; simp
  rw [hcomp]
  exact (contDiffOn_pgf_one_add_Icc hr).1.comp (by fun_prop) mapsTo_exp_sub_one_Icc

/-- Under `[IsFiniteMeasure μ]` and a finite $r$-th moment, `t ↦ pgf id μ (Real.exp t)` is
$C^r$ within `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_pgf_exp {μ : Measure ℕ} [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffWithinAt ℝ r (fun t : ℝ ↦ pgf id μ (Real.exp t)) (Set.Iic 0) 0 :=
  ((contDiffOn_pgf_exp_Icc hr) (0 : ℝ) ⟨by norm_num, le_rfl⟩).congr_set
    (set_Icc_eventuallyEq_Iic (by norm_num))

private lemma contDiffOn_log_pgf_exp_Icc {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffOn ℝ r (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) (Set.Icc (-1 / 2 : ℝ) 0) :=
  (contDiffOn_pgf_exp_Icc hr).log fun t ht ↦
    (pgf_pos_of_pos_le_one (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht.2)).ne'

/-- Under `[IsProbabilityMeasure μ]` and a finite $r$-th moment,
`t ↦ Real.log (pgf id μ (Real.exp t))` is $C^r$ within `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_log_pgf_exp {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    ContDiffWithinAt ℝ r (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) (Set.Iic 0) 0 :=
  ((contDiffOn_log_pgf_exp_Icc hr) (0 : ℝ) ⟨by norm_num, le_rfl⟩).congr_set
    (set_Icc_eventuallyEq_Iic (by norm_num))

private lemma iteratedDerivWithin_comp_exp_sub_one {F : ℝ → ℝ} {r : ℕ}
    (hF : ContDiffOn ℝ r F (Set.Icc (-1 / 2 : ℝ) 0)) :
    ∀ n ≤ r, ∀ t ∈ Set.Icc (-1 / 2 : ℝ) 0,
      iteratedDerivWithin n (fun s : ℝ ↦ F (Real.exp s - 1)) (Set.Icc (-1 / 2 : ℝ) 0) t =
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * (Real.exp t) ^ j *
          iteratedDerivWithin j F (Set.Icc (-1 / 2 : ℝ) 0) (Real.exp t - 1) := by
  let S : Set ℝ := Set.Icc (-1 / 2 : ℝ) 0
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
  intro n
  induction n with
  | zero => intro _ t _; simp
  | succ n ih =>
    intro hnr t ht
    have heq : Set.EqOn (iteratedDerivWithin n (fun s : ℝ ↦ F (Real.exp s - 1)) S)
        (fun s : ℝ ↦ ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
          (Real.exp s) ^ j * iteratedDerivWithin j F S (Real.exp s - 1)) S :=
      fun s hs ↦ ih (by omega) s hs
    have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        HasDerivWithinAt (fun s : ℝ ↦ (Nat.stirlingSecond n j : ℝ) * (Real.exp s) ^ j *
            iteratedDerivWithin j F S (Real.exp s - 1))
          ((Nat.stirlingSecond n j : ℝ) * ((j : ℝ) * (Real.exp t) ^ j *
            iteratedDerivWithin j F S (Real.exp t - 1) +
            (Real.exp t) ^ (j + 1) * iteratedDerivWithin (j + 1) F S (Real.exp t - 1))) S t := by
      have hjr : (j : ℕ∞ω) < r := by
        exact_mod_cast Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hnr
      have hFj : HasDerivWithinAt (iteratedDerivWithin j F S)
          (iteratedDerivWithin (j + 1) F S (Real.exp t - 1)) S (Real.exp t - 1) := by
        rw [iteratedDerivWithin_succ]
        exact (hF.differentiableOn_iteratedDerivWithin hjr hS _
          (mapsTo_exp_sub_one_Icc ht)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ iteratedDerivWithin j F S (Real.exp s - 1))
          (Real.exp t * iteratedDerivWithin (j + 1) F S (Real.exp t - 1)) S t := by
        simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
          hFj.scomp t ((Real.hasDerivAt_exp t).sub_const 1).hasDerivWithinAt mapsTo_exp_sub_one_Icc
      have hpow : HasDerivWithinAt (fun s : ℝ ↦ (Real.exp s) ^ j)
          ((j : ℝ) * (Real.exp t) ^ j) S t := by
        have hp := ((Real.hasDerivAt_exp t).pow j).hasDerivWithinAt (s := S)
        rcases j with _ | j
        · simpa using hasDerivWithinAt_const t S (1 : ℝ)
        · convert hp using 1; push_cast; rw [pow_succ]; ring
      convert (hpow.const_mul (Nat.stirlingSecond n j : ℝ)).mul hcomp using 1
      rw [pow_succ]; ring
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht),
      (HasDerivWithinAt.fun_sum hterm).derivWithin (hS t ht)]
    have hsplit : ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
          ((j : ℝ) * (Real.exp t) ^ j * iteratedDerivWithin j F S (Real.exp t - 1) +
           (Real.exp t) ^ (j + 1) * iteratedDerivWithin (j + 1) F S (Real.exp t - 1)) =
        (∑ j ∈ Finset.range (n + 1), (j : ℝ) * (Nat.stirlingSecond n j : ℝ) *
          (Real.exp t) ^ j * iteratedDerivWithin j F S (Real.exp t - 1)) +
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
          (Real.exp t) ^ (j + 1) * iteratedDerivWithin (j + 1) F S (Real.exp t - 1) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
    have hs1 : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (Nat.stirlingSecond n j : ℝ) *
          (Real.exp t) ^ j * iteratedDerivWithin j F S (Real.exp t - 1) =
        ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * (Nat.stirlingSecond n (j + 1) : ℝ) *
          (Real.exp t) ^ (j + 1) * iteratedDerivWithin (j + 1) F S (Real.exp t - 1) := by
      rw [sum_range_succ']; simp
    have hs2 : ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
          (Real.exp t) ^ (j + 1) * iteratedDerivWithin (j + 1) F S (Real.exp t - 1) =
        (∑ j ∈ Finset.range n, (Nat.stirlingSecond n j : ℝ) * (Real.exp t) ^ (j + 1) *
          iteratedDerivWithin (j + 1) F S (Real.exp t - 1)) +
        (Real.exp t) ^ (n + 1) * iteratedDerivWithin (n + 1) F S (Real.exp t - 1) := by
      rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    rw [hsplit, hs1, hs2, ← add_assoc, ← sum_add_distrib, sum_range_succ' _ (n + 1),
      Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.stirlingSecond_succ_succ]; push_cast; ring
    · rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]

/-- Under `[IsFiniteMeasure μ]` and a finite $r$-th moment, the $j$-th left-sided derivative of
`t ↦ pgf id μ (Real.exp t)` at `0` (`j ≤ r`) equals `moment (fun k : ℕ ↦ (k : ℝ)) j μ`. -/
theorem iteratedDerivWithin_pgf_exp_eq_moment {μ : Measure ℕ} [IsFiniteMeasure μ] {r j : ℕ}
    (hj : j ≤ r) (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    iteratedDerivWithin j (fun t : ℝ ↦ pgf id μ (Real.exp t)) (Set.Iic 0) 0 =
      moment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  have hfun : (fun s : ℝ ↦ pgf id μ (Real.exp s)) =
      fun s : ℝ ↦ pgf id μ (1 + (Real.exp s - 1)) := by ext s; ring_nf
  rw [iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0), hfun,
    iteratedDerivWithin_comp_exp_sub_one (contDiffOn_pgf_one_add_Icc hr).1 j hj 0
      ⟨by norm_num, le_rfl⟩]
  simp only [Real.exp_zero, one_pow, mul_one, sub_self]
  have hR (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      iteratedDerivWithin k (fun t : ℝ ↦ pgf id μ (1 + t)) (Set.Icc (-1 / 2 : ℝ) 0) 0 =
        factorialMoment (fun m : ℕ ↦ (m : ℝ)) k μ := by
    rw [← iteratedDerivWithin_Iic_eq_Icc _ k (by norm_num : (-1 / 2 : ℝ) < 0)]
    exact iteratedDerivWithin_pgf_one_add ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hj) hr
  rw [sum_congr rfl fun k hk ↦ by rw [hR k hk]]
  exact (moment_eq_sum_stirlingSecond_factorialMoment fun k hk ↦
    integrable_pow_natCast_of_le (hk.trans hj) hr).symm

end LeftSidedRegularity

/-! ### Convolution, convolution powers, and affine argument scaling -/

section ConvolutionAndScaling

/-- Convolution preserves finite $r$-th polynomial moments on `ℕ`. -/
theorem integrable_pow_natCast_conv {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℕ} (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ)
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure .of_discrete .of_discrete]
  change Integrable (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r) (μ.prod ν)
  have hsum : (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r) = fun p : ℕ × ℕ ↦
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (p.1 : ℝ) ^ j * (p.2 : ℝ) ^ (r - j) := by
    ext ⟨a, b⟩; push_cast; rw [add_pow]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum (Finset.range (r + 1)) fun j hj ↦ by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simpa only [mul_assoc] using ((integrable_pow_natCast_of_le hjr hμ).mul_prod
      (integrable_pow_natCast_of_le (Nat.sub_le r j) hν)).const_mul (r.choose j : ℝ)

/-- Finite convolution powers preserve finite $r$-th polynomial moments on `ℕ`. -/
theorem integrable_pow_natCast_convolutionPower {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (μ.convolutionPower n) := by
  induction n with
  | zero => rw [Measure.convolutionPower_zero]; exact integrable_dirac (by simp)
  | succ n ih => rw [Measure.convolutionPower_succ]; exact integrable_pow_natCast_conv ih hμ

/-- Additivity of factorial cumulants under binary convolution on `ℕ`. -/
theorem factorialCumulant_conv {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℕ} (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ)
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν) :
    factorialCumulant (μ ∗ ν) r = factorialCumulant μ r + factorialCumulant ν r := by
  have heq : Set.EqOn (fun t : ℝ ↦ Real.log (pgf id (μ ∗ ν) (1 + t)))
      (fun t : ℝ ↦ Real.log (pgf id μ (1 + t)) + Real.log (pgf id ν (1 + t)))
      (Set.Icc (-1 / 2 : ℝ) 0) := by
    intro t ht
    have h1t : |1 + t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpμ : 0 < pgf id μ (1 + t) :=
      pgf_pos_of_pos_le_one (by linarith [ht.1]) (by linarith [ht.2])
    have hpν : 0 < pgf id ν (1 + t) :=
      pgf_pos_of_pos_le_one (by linarith [ht.1]) (by linarith [ht.2])
    dsimp only; rw [Measure.pgf_conv_of_abs_le_one μ ν h1t, Real.log_mul hpμ.ne' hpν.ne']
  rw [factorialCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ r (by norm_num : (-1 / 2 : ℝ) < 0),
    iteratedDerivWithin_congr heq ⟨by norm_num, le_rfl⟩,
    ← iteratedDerivWithin_Iic_eq_Icc _ r (by norm_num : (-1 / 2 : ℝ) < 0),
    iteratedDerivWithin_fun_add Set.self_mem_Iic (uniqueDiffOn_Iic 0)
      (contDiffWithinAt_log_pgf_one_add hμ) (contDiffWithinAt_log_pgf_one_add hν),
    factorialCumulant_def, factorialCumulant_def]

/-- Additivity of count cumulants under binary convolution on `ℕ`. -/
theorem countCumulant_conv {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℕ} (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ)
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν) :
    countCumulant (μ ∗ ν) r = countCumulant μ r + countCumulant ν r := by
  have heq : Set.EqOn (fun t : ℝ ↦ Real.log (pgf id (μ ∗ ν) (Real.exp t)))
      (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t)) + Real.log (pgf id ν (Real.exp t)))
      (Set.Iic 0) := by
    intro t ht
    have hexp1 : |Real.exp t| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos t)]; exact Real.exp_le_one_iff.mpr ht
    have hpμ : 0 < pgf id μ (Real.exp t) :=
      pgf_pos_of_pos_le_one (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht)
    have hpν : 0 < pgf id ν (Real.exp t) :=
      pgf_pos_of_pos_le_one (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht)
    dsimp only; rw [Measure.pgf_conv_of_abs_le_one μ ν hexp1, Real.log_mul hpμ.ne' hpν.ne']
  rw [countCumulant_def, iteratedDerivWithin_congr heq Set.self_mem_Iic,
    iteratedDerivWithin_fun_add Set.self_mem_Iic (uniqueDiffOn_Iic 0)
      (contDiffWithinAt_log_pgf_exp hμ) (contDiffWithinAt_log_pgf_exp hν),
    countCumulant_def, countCumulant_def]

/-- Scaling of factorial cumulants under convolution powers on `ℕ`. -/
theorem factorialCumulant_convolutionPower {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) (n : ℕ) :
    factorialCumulant (μ.convolutionPower n) r = (n : ℝ) * factorialCumulant μ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      factorialCumulant_conv (integrable_pow_natCast_convolutionPower hμ n) hμ, ih]
    push_cast; ring

/-- Scaling of count cumulants under convolution powers on `ℕ`. -/
theorem countCumulant_convolutionPower {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) (n : ℕ) :
    countCumulant (μ.convolutionPower n) r = (n : ℝ) * countCumulant μ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      countCumulant_conv (integrable_pow_natCast_convolutionPower hμ n) hμ, ih]
    push_cast; ring

private lemma iteratedDeriv_comp_affine_of_analyticOnNhd {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (c α : ℝ) (j : ℕ) {z : ℝ} (hz : c + α * z ∈ U) :
    iteratedDeriv j (fun w ↦ f (c + α * w)) z = α ^ j * iteratedDeriv j f (c + α * z) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (fun w ↦ f (c + α * w)) =ᶠ[𝓝 z]
        fun w ↦ α ^ j * iteratedDeriv j f (c + α * w) := by
      filter_upwards [(continuous_const.add (continuous_const_mul α)).continuousAt.eventually
        (hU.mem_nhds hz)] with w hw using ih hw
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j f) (c + α * z) := by
      rw [iteratedDeriv_eq_iterate]; exact (hf.iterated_deriv j (c + α * z) hz).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field]
    have hcomp := (hdiff.hasDerivAt.comp z
      (((hasDerivAt_id z).const_mul α).const_add c)).deriv
    simp only [mul_one] at hcomp
    rw [show deriv (fun w ↦ iteratedDeriv j f (c + α * w)) z =
        iteratedDeriv (j + 1) f (c + α * z) * α by
      simpa only [Function.comp_def, id_eq, iteratedDeriv_succ] using hcomp]
    ring

private lemma integrable_descFactorial_of_summable_mul_measureReal {ν : Measure ℕ}
    [IsFiniteMeasure ν] (j : ℕ)
    (hs : Summable (fun k : ℕ ↦ (k.descFactorial j : ℝ) * ν.real {k})) :
    Integrable (fun k : ℕ ↦ (k.descFactorial j : ℝ)) ν := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  have hterm (k : ℕ) : ‖(k.descFactorial j : ℝ)‖ₑ * ν {k} =
      ENNReal.ofReal ((k.descFactorial j : ℝ) * ν.real {k}) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hs]
  exact ENNReal.ofReal_lt_top

private lemma integrable_descFactorial_of_pgf_comp_affine {μ ν : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {r : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≤ 1)
    (hpgf : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = pgf id μ (1 - α + α * z))
    {j : ℕ} (hj : j ≤ r) :
    Integrable (fun k : ℕ ↦ (k.descFactorial j : ℝ)) ν := by
  have hμj := (integrable_pow_natCast_iff_forall_descFactorial r).1 hμ j hj
  have haff : Tendsto (fun z : ℝ ↦ 1 - α + α * z) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun z : ℝ ↦ 1 - α + α * z) ?_
      (eventually_mem_nhdsWithin.mono fun z hz ↦
        Set.mem_Iio.mpr (by nlinarith [Set.mem_Iio.mp hz, hα_pos]))
    have hcont : Continuous (fun z : ℝ ↦ 1 - α + α * z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ν : Tendsto (fun z : ℝ ↦ iteratedDeriv j (pgf id ν) z) (𝓝[<] 1)
      (𝓝 (α ^ j * ∫ k : ℕ, (k.descFactorial j : ℝ) ∂μ)) := by
    refine (((tendsto_iteratedDeriv_pgf_nhdsLT_one hμj).comp haff).const_mul (α ^ j)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    have hev : pgf id ν =ᶠ[𝓝 z] fun w ↦ pgf id μ (1 - α + α * w) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw; exact hpgf w ⟨hw.1.le, hw.2.le⟩
    have hzμ : 1 - α + α * z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith [hz.1, hα1], by nlinarith [hz.2]⟩
    rw [hev.iteratedDeriv_eq j]
    exact (iteratedDeriv_comp_affine_of_analyticOnNhd isOpen_Ioo (analyticOnNhd_pgf μ)
      (1 - α) α j hzμ).symm
  set L : ℝ := α ^ j * ∫ k : ℕ, (k.descFactorial j : ℝ) ∂μ
  refine integrable_descFactorial_of_summable_mul_measureReal j
    (summable_of_sum_range_le (c := L + 1)
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) fun N ↦ ?_)
  have hsum_nhds : ∀ᶠ z in 𝓝[<] 1,
      ∑ k ∈ Finset.range N, (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j) ≤ L + 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlim_ν.eventually (Iic_mem_nhds (lt_add_one L))]
      with z hz hbd
    have hz_ball : ‖z‖ₑ < (1 : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hz.1, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact hz.2
    have hpow : iteratedDeriv j (pgf id ν) z =
        ∑' k : ℕ, (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j) :=
      (hasFPowerSeriesOnBall_pgf ν).iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_ball j
    have hnorm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hz.1] using hz.2
    have hsum_dom : Summable fun k : ℕ ↦ (z ^ j)⁻¹ * ((k : ℝ) ^ j * z ^ k) :=
      (summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_left (z ^ j)⁻¹
    have hsum_all : Summable fun k : ℕ ↦
        (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hz.1.le _))
        (fun k ↦ ?_) hsum_dom
      by_cases hkj : j ≤ k
      · have hdesc_le : (k.descFactorial j : ℝ) ≤ (k : ℝ) ^ j := by
          exact_mod_cast k.descFactorial_le_pow j
        have hν_le : ν.real {k} ≤ 1 := measureReal_le_one
        have hpow_eq : z ^ (k - j) = (z ^ j)⁻¹ * z ^ k := by
          have hk_eq : k = j + (k - j) := (Nat.add_sub_of_le hkj).symm
          calc z ^ (k - j) = (z ^ j)⁻¹ * (z ^ j * z ^ (k - j)) := by
                rw [inv_mul_cancel_left₀ (pow_ne_zero j hz.1.ne')]
            _ = (z ^ j)⁻¹ * z ^ (j + (k - j)) := by rw [pow_add]
            _ = (z ^ j)⁻¹ * z ^ k := by rw [← hk_eq]
        calc (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j)
            ≤ (k : ℝ) ^ j * 1 * z ^ (k - j) := by gcongr; exact pow_nonneg hz.1.le _
          _ = (z ^ j)⁻¹ * ((k : ℝ) ^ j * z ^ k) := by rw [mul_one, hpow_eq]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hkj), Nat.cast_zero, zero_mul,
          zero_mul]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hz.1.le j))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) j) (pow_nonneg hz.1.le k))
    calc ∑ k ∈ Finset.range N, (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j)
        ≤ ∑' k : ℕ, (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j) :=
          hsum_all.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hz.1.le _)
      _ = iteratedDeriv j (pgf id ν) z := hpow.symm
      _ ≤ L + 1 := hbd
  have hsum_tendsto : Tendsto
      (fun z : ℝ ↦ ∑ k ∈ Finset.range N, (k.descFactorial j : ℝ) * ν.real {k} * z ^ (k - j))
      (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, (k.descFactorial j : ℝ) * ν.real {k})) := by
    have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) := tendsto_id'.2 nhdsWithin_le_nhds
    simpa only [one_pow, mul_one] using tendsto_finsetSum (Finset.range N) fun k _ ↦
      tendsto_const_nhds.mul (hid.pow (k - j))
  exact le_of_tendsto hsum_tendsto hsum_nhds

/-- Affine argument scaling of factorial cumulants and moment inheritance: if `ν` and `μ` are
probability measures on `ℕ` with `pgf id ν z = pgf id μ (1 - α + α * z)` on `[0, 1]` for
`α ∈ [0, 1]`, and `μ` has a finite $r$-th moment ($1 \le r$), then `ν` also has a finite $r$-th
moment and `factorialCumulant ν r = α ^ r * factorialCumulant μ r`. -/
theorem factorialCumulant_of_pgf_comp_affine {μ ν : Measure ℕ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {r : ℕ} (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hpgf : ∀ z ∈ Set.Icc (0 : ℝ) 1, pgf id ν z = pgf id μ (1 - α + α * z)) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν ∧
      factorialCumulant ν r = α ^ r * factorialCumulant μ r := by
  have hν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) ν := by
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · have h0 : ν.real {0} = 1 := by
        simpa [pgf_zero, pgf_one] using hpgf 0 ⟨le_rfl, zero_le_one⟩
      have hcomp : ν ({0}ᶜ : Set ℕ) = 0 := by
        rw [measure_compl (measurableSet_singleton (0 : ℕ)) (measure_ne_top ν _), measure_univ,
          (ENNReal.toReal_eq_one_iff _).mp h0, tsub_self]
      exact (integrable_zero ℕ ℝ ν).congr (by
        filter_upwards [compl_mem_ae_iff.mpr hcomp] with k hk
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hk; subst hk
        simp [zero_pow (Nat.pos_iff_ne_zero.mp hr)])
    · exact (integrable_pow_natCast_iff_forall_descFactorial r).2 fun j hj ↦
        integrable_descFactorial_of_pgf_comp_affine hμ hα_pos hα.2 hpgf hj
  refine ⟨hν, ?_⟩
  let S : Set ℝ := Set.Icc (-1 / 2 : ℝ) 0
  have hmaps : Set.MapsTo (α * ·) S S := fun t ht ↦
    ⟨by nlinarith [ht.1, ht.2, hα.2], mul_nonpos_of_nonneg_of_nonpos hα.1 ht.2⟩
  have hcongr_nu : Set.EqOn (fun t : ℝ ↦ Real.log (pgf id ν (1 + t)))
      (fun t : ℝ ↦ Real.log (pgf id μ (1 + α * t))) S := fun t ht ↦ by
    dsimp only
    rw [hpgf (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show 1 - α + α * (1 + t) = 1 + α * t by ring]
  rw [factorialCumulant_def, factorialCumulant_def,
    iteratedDerivWithin_Iic_eq_Icc _ r (by norm_num : (-1 / 2 : ℝ) < 0),
    iteratedDerivWithin_congr hcongr_nu ⟨by norm_num, le_rfl⟩,
    iteratedDerivWithin_Iic_eq_Icc _ r (by norm_num : (-1 / 2 : ℝ) < 0)]
  simpa only [smul_eq_mul, mul_zero] using iteratedDerivWithin_comp_const_smul
    (f := fun t : ℝ ↦ Real.log (pgf id μ (1 + t)))
    (Set.right_mem_Icc.mpr (by norm_num : (-1 / 2 : ℝ) ≤ 0))
    (uniqueDiffOn_Icc (by norm_num : (-1 / 2 : ℝ) < 0))
    (contDiffOn_log_pgf_one_add_Icc hμ) α hmaps

end ConvolutionAndScaling

/-! ### Stirling conversions and Smith's moment–cumulant recursions -/

section ConversionsAndRecursions

/-- Stirling conversion from factorial cumulants to count cumulants (`\label{cumfaccum_1}`):
$\kappa_r = \sum_{j=1}^r S(r, j) \kappa_{[j]}$ under `[IsProbabilityMeasure μ]` and finite $r$-th
moment. -/
theorem countCumulant_eq_sum_stirlingSecond_factorialCumulant {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {r : ℕ} (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    countCumulant μ r =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * factorialCumulant μ j := by
  have hfun : (fun t : ℝ ↦ Real.log (pgf id μ (Real.exp t))) =
      fun t : ℝ ↦ Real.log (pgf id μ (1 + (Real.exp t - 1))) := by ext t; ring_nf
  rw [countCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ r (by norm_num : (-1 / 2 : ℝ) < 0),
    hfun, iteratedDerivWithin_comp_exp_sub_one (contDiffOn_log_pgf_one_add_Icc hr) r le_rfl 0
      ⟨by norm_num, le_rfl⟩]
  simp only [Real.exp_zero, one_pow, mul_one, sub_self]
  have hR (j : ℕ) : iteratedDerivWithin j (fun t : ℝ ↦ Real.log (pgf id μ (1 + t)))
      (Set.Icc (-1 / 2 : ℝ) 0) 0 = factorialCumulant μ j := by
    rw [factorialCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0)]
  rw [sum_congr rfl fun j _ ↦ by rw [hR j]]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r),
      stirlingSecond_of_one_le_zero (Nat.one_le_iff_ne_zero.mpr hr0), Nat.cast_zero, zero_mul,
      zero_add]
    rfl

/-- Stirling conversion from factorial cumulants to `ProbabilityTheory.cumulant` under a two-sided
exponential moment around `0`. -/
theorem cumulant_eq_sum_stirlingSecond_factorialCumulant {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) (r : ℕ) :
    cumulant id r (μ.map (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * factorialCumulant μ j := by
  rw [← countCumulant_eq_cumulant hExp r]
  exact countCumulant_eq_sum_stirlingSecond_factorialCumulant
    (integrable_pow_natCast_of_mem_interior hExp r)

private lemma iteratedDerivWithin_comp_log_one_add {G : ℝ → ℝ} {r : ℕ}
    (hG : ContDiffOn ℝ r G (Set.Icc (-1 / 2 : ℝ) 0)) :
    ∀ n ≤ r, ∀ u ∈ Set.Icc (Real.exp (-1 / 2 : ℝ) - 1) 0,
      iteratedDerivWithin n (fun v : ℝ ↦ G (Real.log (1 + v)))
          (Set.Icc (Real.exp (-1 / 2 : ℝ) - 1) 0) u =
        ((1 + u)⁻¹) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
          iteratedDerivWithin j G (Set.Icc (-1 / 2 : ℝ) 0) (Real.log (1 + u)) := by
  let S : Set ℝ := Set.Icc (-1 / 2 : ℝ) 0
  let T : Set ℝ := Set.Icc (Real.exp (-1 / 2 : ℝ) - 1) 0
  have ha : Real.exp (-1 / 2 : ℝ) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc ha
  have hmaps : Set.MapsTo (fun v : ℝ ↦ Real.log (1 + v)) T S := fun v hv ↦ by
    have hv1 : Real.exp (-1 / 2 : ℝ) ≤ 1 + v := by linarith [hv.1]
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) hv1,
      Real.log_nonpos (lt_of_lt_of_le (Real.exp_pos _) hv1).le (by linarith [hv.2])⟩
  intro n
  induction n with
  | zero => intro _ u _; simp
  | succ n ih =>
    intro hnr u hu
    have hu_pos : 0 < 1 + u := lt_of_lt_of_le (Real.exp_pos _) (by linarith [hu.1])
    have heq : Set.EqOn (iteratedDerivWithin n (fun v : ℝ ↦ G (Real.log (1 + v))) T)
        (fun v : ℝ ↦ ((1 + v)⁻¹) ^ n * ∑ j ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin j G S (Real.log (1 + v))) T :=
      fun v hv ↦ ih (by omega) v hv
    have hlog_deriv : HasDerivWithinAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ T u := by
      simpa using (((hasDerivAt_id u).const_add 1).log hu_pos.ne').hasDerivWithinAt
    have hinv_pow : HasDerivWithinAt (fun v : ℝ ↦ ((1 + v)⁻¹) ^ n)
        (-(n : ℝ) * ((1 + u)⁻¹) ^ (n + 1)) T u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ (1 + v)⁻¹) (-(1 + u)⁻¹ ^ 2) u := by
        simpa only [Pi.inv_def, id_eq, inv_pow] using
          (((hasDerivAt_id u).const_add 1).inv hu_pos.ne').congr_deriv
            (by simp only [id_eq]; ring)
      have hp := (h1.pow n).hasDerivWithinAt (s := T)
      rcases n with _ | n
      · simpa using hasDerivWithinAt_const u T (1 : ℝ)
      · convert hp using 1; push_cast; rw [pow_succ _ (n + 1)]; ring
    have hsum_deriv : HasDerivWithinAt
        (fun v : ℝ ↦ ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
          iteratedDerivWithin j G S (Real.log (1 + v)))
        (∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
          ((1 + u)⁻¹ * iteratedDerivWithin (j + 1) G S (Real.log (1 + u)))) T u := by
      refine HasDerivWithinAt.fun_sum fun j hj ↦ ?_
      have hjr : (j : ℕ∞ω) < r := by
        exact_mod_cast Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hnr
      have hGj : HasDerivWithinAt (iteratedDerivWithin j G S)
          (iteratedDerivWithin (j + 1) G S (Real.log (1 + u))) S (Real.log (1 + u)) := by
        rw [iteratedDerivWithin_succ]
        exact (hG.differentiableOn_iteratedDerivWithin hjr hS _ (hmaps hu)).hasDerivWithinAt
      have hc := hGj.scomp u hlog_deriv hmaps
      rw [smul_eq_mul] at hc
      exact hc.const_mul (Nat.signedStirlingFirst n j : ℝ)
    have hprod_d := (hinv_pow.mul hsum_deriv).derivWithin (hT u hu)
    simp only [Pi.mul_def] at hprod_d
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hu), hprod_d]
    have hcomb : (-(n : ℝ) * ((1 + u)⁻¹) ^ (n + 1)) * ∑ j ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n j : ℝ) *
              iteratedDerivWithin j G S (Real.log (1 + u)) +
          ((1 + u)⁻¹) ^ n * (∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
            ((1 + u)⁻¹ * iteratedDerivWithin (j + 1) G S (Real.log (1 + u)))) =
        ((1 + u)⁻¹) ^ (n + 1) * ((∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin (j + 1) G S (Real.log (1 + u))) -
          ∑ j ∈ Finset.range (n + 1), (n : ℝ) * (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin j G S (Real.log (1 + u))) := by
      have hA : ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
            ((1 + u)⁻¹ * iteratedDerivWithin (j + 1) G S (Real.log (1 + u))) =
          (1 + u)⁻¹ * ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin (j + 1) G S (Real.log (1 + u)) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      have hN : ∑ j ∈ Finset.range (n + 1), (n : ℝ) * (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin j G S (Real.log (1 + u)) =
          (n : ℝ) * ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℝ) *
            iteratedDerivWithin j G S (Real.log (1 + u)) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hA, hN, pow_succ _ n]; ring
    rw [hcomb]; congr 1
    have hsh : ∑ j ∈ Finset.range (n + 1), (n : ℝ) * (Nat.signedStirlingFirst n j : ℝ) *
          iteratedDerivWithin j G S (Real.log (1 + u)) =
        ∑ j ∈ Finset.range n, (n : ℝ) * (Nat.signedStirlingFirst n (j + 1) : ℝ) *
          iteratedDerivWithin (j + 1) G S (Real.log (1 + u)) := by
      rw [sum_range_succ']
      rcases n with _ | n <;> simp [Nat.signedStirlingFirst_succ_zero]
    rw [hsh, sum_range_succ _ n, Nat.signedStirlingFirst_self, Int.cast_one, one_mul,
      add_sub_right_comm, ← sum_sub_distrib, sum_range_succ' _ (n + 1),
      Nat.signedStirlingFirst_succ_zero, Int.cast_zero, zero_mul, add_zero, sum_range_succ,
      Nat.signedStirlingFirst_self, Int.cast_one, one_mul]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.signedStirlingFirst_succ_succ]; push_cast; ring

/-- Inverse Stirling conversion from count cumulants to factorial cumulants (`\label{factcum_cum}`):
$\kappa_{[r]} = \sum_{j=0}^r s(r, j) \kappa_j$ under `[IsProbabilityMeasure μ]` and finite $r$-th
moment. -/
theorem factorialCumulant_eq_sum_signedStirlingFirst_countCumulant {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {r : ℕ} (hr : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    factorialCumulant μ r =
      ∑ j ∈ Finset.range (r + 1), (Nat.signedStirlingFirst r j : ℝ) * countCumulant μ j := by
  have ha : Real.exp (-1 / 2 : ℝ) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hcongr : Set.EqOn (fun v : ℝ ↦ Real.log (pgf id μ (1 + v)))
      (fun v : ℝ ↦ Real.log (pgf id μ (Real.exp (Real.log (1 + v)))))
      (Set.Icc (Real.exp (-1 / 2 : ℝ) - 1) 0) := fun v hv ↦ by
    dsimp only; rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (by linarith [hv.1]))]
  rw [factorialCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ r ha,
    iteratedDerivWithin_congr hcongr ⟨ha.le, le_rfl⟩,
    iteratedDerivWithin_comp_log_one_add (contDiffOn_log_pgf_exp_Icc hr) r le_rfl 0 ⟨ha.le, le_rfl⟩]
  simp only [add_zero, inv_one, one_pow, Real.log_one, one_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [countCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0)]

/-- Inverse Stirling conversion from `ProbabilityTheory.cumulant` to factorial cumulants under a
two-sided exponential moment around `0`. -/
theorem factorialCumulant_eq_sum_signedStirlingFirst_cumulant {μ : Measure ℕ}
    [IsProbabilityMeasure μ]
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) (r : ℕ) :
    factorialCumulant μ r =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.signedStirlingFirst r j : ℝ) * cumulant id j (μ.map (Nat.cast : ℕ → ℝ)) := by
  rw [factorialCumulant_eq_sum_signedStirlingFirst_countCumulant
    (integrable_pow_natCast_of_mem_interior hExp r)]
  exact sum_congr rfl fun j _ ↦ by rw [countCumulant_eq_cumulant hExp j]

/-- Stirling conversion from factorial moments to raw moments (`\label{momfacmom}`): for $r \ge 1$,
$\mu_r = \sum_{j=1}^r S(r, j) \mu_{[j]}$. -/
theorem moment_natCast_eq_sum_stirlingSecond_factorialMoment {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    moment (fun k : ℕ ↦ (k : ℝ)) r μ =
      ∑ j ∈ Finset.Icc 1 r,
        (Nat.stirlingSecond r j : ℝ) * factorialMoment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  rw [moment_eq_sum_stirlingSecond_factorialMoment
    (fun k hk ↦ integrable_pow_natCast_of_le hk hμ),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r),
    stirlingSecond_of_one_le_zero hr, Nat.cast_zero, zero_mul, zero_add]
  rfl

/-- Inverse Stirling conversion from raw moments to factorial moments (`\label{facmom_mom}`):
$\mu_{[r]} = \sum_{j=0}^r s(r, j) \mu_j$. -/
theorem factorialMoment_natCast_eq_sum_signedStirlingFirst_moment {μ : Measure ℕ}
    [IsFiniteMeasure μ] {r : ℕ} (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r μ =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.signedStirlingFirst r j : ℝ) * moment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  rw [factorialMoment_eq_sum_stirlingFirst_moment
    (fun k hk ↦ integrable_pow_natCast_of_le hk hμ)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [Nat.signedStirlingFirst_def]

/-- Smith's (1995) moment-from-cumulant recursion (`\label{mom_cum}`): for $r \ge 1$ under
`[IsProbabilityMeasure μ]` and finite $r$-th moment,
$\mu_r = \sum_{j=0}^{r-1} \binom{r-1}{j} \kappa_{r-j} \mu_j$. -/
theorem moment_natCast_eq_sum_choose_countCumulant {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    moment (fun k : ℕ ↦ (k : ℝ)) r μ =
      ∑ j ∈ Finset.range r,
        ((r - 1).choose j : ℝ) * countCumulant μ (r - j) * moment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let S : Set ℝ := Set.Icc (-1 / 2 : ℝ) 0
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
  let M : ℝ → ℝ := fun t ↦ pgf id μ (Real.exp t)
  let K : ℝ → ℝ := fun t ↦ Real.log (pgf id μ (Real.exp t))
  have hM : ContDiffOn ℝ (n + 1) M S := contDiffOn_pgf_exp_Icc hμ
  have hK' : ContDiffWithinAt ℝ n (derivWithin K S) S 0 :=
    ((contDiffOn_log_pgf_exp_Icc hμ) 0 ⟨by norm_num, le_rfl⟩).derivWithin
      hS (by norm_cast) ⟨by norm_num, le_rfl⟩
  have heq_deriv : Set.EqOn (derivWithin M S) (M * derivWithin K S) S := fun t ht ↦ by
    have hMpos : M t ≠ 0 :=
      (pgf_pos_of_pos_le_one (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht.2)).ne'
    have hMd : DifferentiableWithinAt ℝ M S t :=
      (hM t ht).differentiableWithinAt (by simp)
    dsimp only [K, Pi.mul_apply]
    rw [derivWithin.log hMd hMpos (hS t ht), mul_div_cancel₀ _ hMpos]
  have hM_deriv (j : ℕ) (hj : j ≤ n + 1) :
      iteratedDerivWithin j M S 0 = moment (fun k : ℕ ↦ (k : ℝ)) j μ := by
    rw [← iteratedDerivWithin_pgf_exp_eq_moment hj hμ,
      iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hK_deriv (j : ℕ) : iteratedDerivWithin j K S 0 = countCumulant μ j := by
    rw [countCumulant_def, iteratedDerivWithin_Iic_eq_Icc _ j (by norm_num : (-1 / 2 : ℝ) < 0)]
  have h0S : (0 : ℝ) ∈ S := ⟨by norm_num, le_rfl⟩
  rw [← hM_deriv (n + 1) le_rfl, iteratedDerivWithin_succ',
    iteratedDerivWithin_congr heq_deriv h0S,
    iteratedDerivWithin_mul (s := S) (x := 0) h0S hS
      ((hM 0 h0S).of_le (by exact_mod_cast Nat.le_succ n)) hK']
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : n + 1 - j = (n - j) + 1 := by omega
  rw [Nat.add_sub_cancel, hsub, ← iteratedDerivWithin_succ', hM_deriv j (by omega), hK_deriv]
  ring

/-- Smith's (1995) moment-from-cumulant recursion for `ProbabilityTheory.cumulant` under a
two-sided exponential moment around `0`. -/
theorem moment_natCast_eq_sum_choose_cumulant {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r)
    (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) :
    moment (fun k : ℕ ↦ (k : ℝ)) r μ =
      ∑ j ∈ Finset.range r,
        ((r - 1).choose j : ℝ) * cumulant id (r - j) (μ.map (Nat.cast : ℕ → ℝ)) *
          moment (fun k : ℕ ↦ (k : ℝ)) j μ := by
  rw [moment_natCast_eq_sum_choose_countCumulant hr
    (integrable_pow_natCast_of_mem_interior hExp r)]
  exact sum_congr rfl fun j _ ↦ by rw [countCumulant_eq_cumulant hExp (r - j)]

/-- Smith's (1995) cumulant-from-moment recursion (`\label{cum_from_mom}`): for $r \ge 1$ under
`[IsProbabilityMeasure μ]` and finite $r$-th moment,
$\kappa_r = \mu_r - \sum_{i=1}^{r-1} \binom{r-1}{i} \kappa_{r-i} \mu_i$. -/
theorem countCumulant_eq_moment_sub_sum {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 1 ≤ r) (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    countCumulant μ r =
      moment (fun k : ℕ ↦ (k : ℝ)) r μ -
        ∑ i ∈ Finset.Icc 1 (r - 1),
          ((r - 1).choose i : ℝ) * countCumulant μ (r - i) *
            moment (fun k : ℕ ↦ (k : ℝ)) i μ := by
  have hrec := moment_natCast_eq_sum_choose_countCumulant hr hμ
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr] at hrec
  have hm0 : moment (fun k : ℕ ↦ (k : ℝ)) 0 μ = 1 := by simp [moment_def]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hm0, mul_one] at hrec
  have hIco : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco] at hrec; linarith

/-- Smith's (1995) cumulant-from-moment recursion for `ProbabilityTheory.cumulant` under a
two-sided exponential moment around `0`. -/
theorem cumulant_natCast_eq_moment_sub_sum {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 1 ≤ r) (hExp : 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))) :
    cumulant id r (μ.map (Nat.cast : ℕ → ℝ)) =
      moment (fun k : ℕ ↦ (k : ℝ)) r μ -
        ∑ i ∈ Finset.Icc 1 (r - 1),
          ((r - 1).choose i : ℝ) * cumulant id (r - i) (μ.map (Nat.cast : ℕ → ℝ)) *
            moment (fun k : ℕ ↦ (k : ℝ)) i μ := by
  rw [← countCumulant_eq_cumulant hExp r,
    countCumulant_eq_moment_sub_sum hr (integrable_pow_natCast_of_mem_interior hExp r)]
  congr 1; exact sum_congr rfl fun i _ ↦ by rw [countCumulant_eq_cumulant hExp (r - i)]

/-- The first count cumulant equals $\int_{\mathbb{N}} k \, d\mu$ under finite first moment. -/
theorem countCumulant_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) : countCumulant μ 1 = ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [countCumulant_eq_moment_sub_sum le_rfl (by simpa only [pow_one] using h1)]
  simp [moment_def]

/-- The second count cumulant equals the variance under finite second moment. -/
theorem countCumulant_two {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    countCumulant μ 2 = variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) (by decide) h2
  have hLp : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).mpr h2
  rw [countCumulant_eq_moment_sub_sum (by decide) h2, variance_eq_sub hLp]
  simp [countCumulant_one h1, moment_def]; ring

/-- The first factorial cumulant equals $\int_{\mathbb{N}} k \, d\mu$ under finite first moment. -/
theorem factorialCumulant_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    factorialCumulant μ 1 = ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [factorialCumulant_eq_sum_signedStirlingFirst_countCumulant (by simpa only [pow_one] using h1)]
  simp [Finset.sum_range_succ, countCumulant_one h1]

/-- The second factorial cumulant equals $\mathrm{Var}_\mu - \mathbb{E}_\mu$ under finite second
moment. -/
theorem factorialCumulant_two {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    factorialCumulant μ 2 = variance (fun k : ℕ ↦ (k : ℝ)) μ - ∫ k : ℕ, (k : ℝ) ∂μ := by
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) (by decide) h2
  rw [factorialCumulant_eq_sum_signedStirlingFirst_countCumulant h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.signedStirlingFirst_def]
  norm_num [Nat.stirlingFirst, countCumulant_zero, countCumulant_one h1, countCumulant_two h2]
  ring

end ConversionsAndRecursions

/-! ### Dispersion index, underdispersion, and discrete pseudo compound Poisson laws -/

section DispersionAndPCPD

/-- Mean of a count measure `μ` on `ℕ`: $\int_{\mathbb{N}} k \, d\mu$. -/
noncomputable def countMean (μ : Measure ℕ) : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ

theorem countMean_def (μ : Measure ℕ) : countMean μ = ∫ k : ℕ, (k : ℝ) ∂μ := rfl

@[simp, grind =] theorem countMean_zero_measure : countMean (0 : Measure ℕ) = 0 := by
  simp [countMean_def]

theorem countMean_nonneg (μ : Measure ℕ) : 0 ≤ countMean μ :=
  integral_nonneg fun k ↦ Nat.cast_nonneg k

/-- Variance of a count measure `μ` on `ℕ`: `variance (fun k : ℕ ↦ (k : ℝ)) μ`. -/
noncomputable def countVariance (μ : Measure ℕ) : ℝ := variance (fun k : ℕ ↦ (k : ℝ)) μ

theorem countVariance_def (μ : Measure ℕ) :
    countVariance μ = variance (fun k : ℕ ↦ (k : ℝ)) μ := rfl

@[simp, grind =] theorem countVariance_zero_measure : countVariance (0 : Measure ℕ) = 0 := by
  simp [countVariance_def]

theorem countVariance_nonneg (μ : Measure ℕ) : 0 ≤ countVariance μ := variance_nonneg _ _

/-- Fisher index of dispersion $I = \sigma^2 / \mu$ of a count measure on `ℕ`. -/
noncomputable def dispersionIndex (μ : Measure ℕ) : ℝ := countVariance μ / countMean μ

theorem dispersionIndex_def (μ : Measure ℕ) :
    dispersionIndex μ = countVariance μ / countMean μ := rfl

@[simp, grind =] theorem dispersionIndex_zero_measure : dispersionIndex (0 : Measure ℕ) = 0 := by
  simp [dispersionIndex_def]

theorem dispersionIndex_nonneg (μ : Measure ℕ) : 0 ≤ dispersionIndex μ :=
  div_nonneg (countVariance_nonneg μ) (countMean_nonneg μ)

/-- Underdispersion of a count distribution on `ℕ`: `countVariance μ < countMean μ`. -/
def IsUnderdispersed (μ : Measure ℕ) : Prop := countVariance μ < countMean μ

theorem isUnderdispersed_def (μ : Measure ℕ) :
    IsUnderdispersed μ ↔ countVariance μ < countMean μ := Iff.rfl

@[simp, grind =] theorem isUnderdispersed_iff (μ : Measure ℕ) :
    IsUnderdispersed μ ↔ countVariance μ < countMean μ := Iff.rfl

/-- Equidispersion of a count distribution on `ℕ`: `countVariance μ = countMean μ`. -/
def IsEquidispersed (μ : Measure ℕ) : Prop := countVariance μ = countMean μ

theorem isEquidispersed_def (μ : Measure ℕ) :
    IsEquidispersed μ ↔ countVariance μ = countMean μ := Iff.rfl

@[simp, grind =] theorem isEquidispersed_iff (μ : Measure ℕ) :
    IsEquidispersed μ ↔ countVariance μ = countMean μ := Iff.rfl

/-- Overdispersion of a count distribution on `ℕ`: `countMean μ < countVariance μ`. -/
def IsOverdispersed (μ : Measure ℕ) : Prop := countMean μ < countVariance μ

theorem isOverdispersed_def (μ : Measure ℕ) :
    IsOverdispersed μ ↔ countMean μ < countVariance μ := Iff.rfl

@[simp, grind =] theorem isOverdispersed_iff (μ : Measure ℕ) :
    IsOverdispersed μ ↔ countMean μ < countVariance μ := Iff.rfl

/-- When `0 < countMean μ`, `dispersionIndex μ < 1` is equivalent to underdispersion. -/
theorem dispersionIndex_lt_one_iff {μ : Measure ℕ} (hμ : 0 < countMean μ) :
    dispersionIndex μ < 1 ↔ IsUnderdispersed μ := by
  rw [dispersionIndex_def, isUnderdispersed_def, div_lt_one hμ]

/-- When `0 < countMean μ`, `dispersionIndex μ = 1` is equivalent to equidispersion. -/
theorem dispersionIndex_eq_one_iff {μ : Measure ℕ} (hμ : 0 < countMean μ) :
    dispersionIndex μ = 1 ↔ IsEquidispersed μ := by
  rw [dispersionIndex_def, isEquidispersed_def, div_eq_one_iff_eq hμ.ne']

/-- When `0 < countMean μ`, `1 < dispersionIndex μ` is equivalent to overdispersion. -/
theorem one_lt_dispersionIndex_iff {μ : Measure ℕ} (hμ : 0 < countMean μ) :
    1 < dispersionIndex μ ↔ IsOverdispersed μ := by
  rw [dispersionIndex_def, isOverdispersed_def, one_lt_div hμ]

/-- Under finite first moment, `countMean μ = countCumulant μ 1`. -/
theorem countMean_eq_countCumulant_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) : countMean μ = countCumulant μ 1 :=
  (countCumulant_one h1).symm

/-- Under finite second moment, `countVariance μ = countCumulant μ 2`. -/
theorem countVariance_eq_countCumulant_two {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : countVariance μ = countCumulant μ 2 :=
  (countCumulant_two h2).symm

/-- Under finite second moment, underdispersion is equivalent to `factorialCumulant μ 2 < 0`. -/
theorem isUnderdispersed_iff_factorialCumulant_two_neg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    IsUnderdispersed μ ↔ factorialCumulant μ 2 < 0 := by
  rw [isUnderdispersed_def, countVariance_def, countMean_def, factorialCumulant_two h2, sub_lt_zero]

/-- Every Poisson distribution on `ℕ` is equidispersed. -/
theorem isEquidispersed_poissonMeasure (r : ℝ≥0) : IsEquidispersed (poissonMeasure r) := by
  rw [isEquidispersed_def, countVariance_def, countMean_def,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-- A measure `μ` on `ℕ` has a discrete pseudo compound Poisson distribution `PCPD(lam, a)` if
`0 < lam`, `a (· + 1)` is absolutely summable with sum `1`, and on `[0, 1]` its PGF equals
`Real.exp (lam * ∑' k, a (k + 1) * (z ^ (k + 1) - 1))` (`\label{pcpd_pgf}`). -/
def IsPCPD (μ : Measure ℕ) (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  0 < lam ∧ Summable (fun k : ℕ ↦ |a (k + 1)|) ∧ HasSum (fun k : ℕ ↦ a (k + 1)) 1 ∧
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf id μ z = Real.exp (lam * ∑' k : ℕ, a (k + 1) * (z ^ (k + 1) - 1))

theorem isPCPD_def (μ : Measure ℕ) (lam : ℝ) (a : ℕ → ℝ) :
    IsPCPD μ lam a ↔
      0 < lam ∧ Summable (fun k : ℕ ↦ |a (k + 1)|) ∧ HasSum (fun k : ℕ ↦ a (k + 1)) 1 ∧
        ∀ z ∈ Set.Icc (0 : ℝ) 1,
          pgf id μ z = Real.exp (lam * ∑' k : ℕ, a (k + 1) * (z ^ (k + 1) - 1)) := Iff.rfl

@[simp, grind =] theorem isPCPD_iff (μ : Measure ℕ) (lam : ℝ) (a : ℕ → ℝ) :
    IsPCPD μ lam a ↔
      0 < lam ∧ Summable (fun k : ℕ ↦ |a (k + 1)|) ∧ HasSum (fun k : ℕ ↦ a (k + 1)) 1 ∧
        ∀ z ∈ Set.Icc (0 : ℝ) 1,
          pgf id μ z = Real.exp (lam * ∑' k : ℕ, a (k + 1) * (z ^ (k + 1) - 1)) := Iff.rfl

/-- Any measure satisfying `IsPCPD μ lam a` is a probability measure. -/
theorem IsPCPD.isProbabilityMeasure {μ : Measure ℕ} {lam : ℝ} {a : ℕ → ℝ}
    (h : IsPCPD μ lam a) : IsProbabilityMeasure μ := by
  have h1 : pgf id μ 1 = 1 := by
    simpa using ((isPCPD_def μ lam a).mp h).2.2.2 1 ⟨zero_le_one, le_rfl⟩
  rw [pgf_one] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

/-- Non-vacuity witness for `IsPCPD`: every Poisson distribution of strictly positive rate `r`
satisfies `IsPCPD (poissonMeasure r) r (fun k ↦ if k = 1 then 1 else 0)`. -/
theorem isPCPD_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    IsPCPD (poissonMeasure r) (r : ℝ) (fun k : ℕ ↦ if k = 1 then 1 else 0) := by
  refine ⟨hr, ?_, ?_, fun z _ ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [show k ≠ 0 by simpa using hk]
  · rw [show (fun k : ℕ ↦ if k + 1 = 1 then (1 : ℝ) else 0) =
      fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 from funext fun k ↦ by simp]
    exact hasSum_ite_eq 0 1
  · rw [TauCeti.Probability.pgf_poissonMeasure]
    have htsum : (∑' k : ℕ, (if k + 1 = 1 then (1 : ℝ) else 0) * (z ^ (k + 1) - 1)) = z - 1 := by
      rw [tsum_eq_single 0] <;> simp +contextual
    rw [htsum]

end DispersionAndPCPD

end Papers.arxiv_2103_10471
