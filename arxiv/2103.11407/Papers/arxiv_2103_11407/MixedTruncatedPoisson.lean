module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.LevyDensities
public import TauCeti.Probability.Distributions.LogarithmicSeries.Basic
public import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Zero-Truncated Poisson and Mixed Zero-Truncated Poisson (`MtP`) Distributions

This module formalizes the finite-dimensional count-allocation, zero-truncated Poisson, and
mixed zero-truncated Poisson (`MtP`) distributions from James, Lee, and Pandey
(`arXiv:2103.11407v1`), including the Fisher–Soper factorization, multivariate `MtP` laws,
and the three-regime generalized Gamma `MtP` closed form.

## Main declarations

* Zero-truncated Poisson and Fisher–Soper factorization:
  `zeroTruncPoissonPMF`, `zeroTruncPoissonMeasure`,
  `isProbabilityMeasure_zeroTruncPoissonMeasure`, `zeroTruncPoissonMeasure_singleton`,
  `zeroTruncPoissonMeasure_eq_cond_poissonMeasure`, `measurable_zeroTruncPoissonMeasure`,
  `multivariateZeroTruncPoissonMeasure`,
  `isProbabilityMeasure_multivariateZeroTruncPoissonMeasure`,
  `multivariateZeroTruncPoissonMeasure_eq_bind`, `multivariateZeroTruncPoissonMeasure_singleton`.
* Mixed zero-truncated Poisson (`MtP`) distributions:
  `mtpMixingDensity`, `mtpMixingMeasure`, `isProbabilityMeasure_mtpMixingMeasure`,
  `isProbabilityMeasure_mtpMixingMeasure_gg`, `mtpUnivariatePMF`, `mtpUnivariateMeasure`,
  `isProbabilityMeasure_mtpUnivariateMeasure`, `mtpUnivariateMeasure_singleton`,
  `mtpMultivariateMeasure`, `isProbabilityMeasure_mtpMultivariateMeasure`,
  `mtpMultivariateMeasure_singleton`, `mtpMultivariateMeasure_singleton_of_pos`,
  `mtpMultivariateMeasure_eq_bind_mixing`, `cond_mtpMultivariateMeasure_eq_multinomialMeasure`.
* Generalized Gamma closed-form `MtP` probability mass function:
  `ggMtpPMF`, `ggMtpPMF_zero_eq_logarithmicSeries`, `ggMtpPMF_sibuya`,
  `mtpUnivariatePMF_gg_eq_ggMtpPMF`, `mtpUnivariatePMF_ggLevyDensity_eq_ggMtpPMF`,
  `mtpUnivariateMeasure_gg_singleton`.

## Source correspondence

* Proposition `PropBernoulliPoissonsharing` (ii)–(iii), equations `BerPoisson1pmf` and
  `BerPoisson2pmf` (`arXiv:2103.11407v1`, Section 2.4).
* Proposition `multisample` (i)–(v), equations `truncatedMPoisson` and `mixedtruncatedPoissonpmf`
  (`arXiv:2103.11407v1`, Section 3).
* Generalized Gamma `MtP` formula, equation `Xfunction` (`arXiv:2103.11407v1`, Section 3.0.1).

## Formalization notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2103_11407

/-! ## Section 1: Zero-Truncated Poisson and Fisher–Soper Factorization -/

/-- The zero-truncated Poisson probability mass function with rate `lam`. -/
def zeroTruncPoissonPMF (lam : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-lam) * lam ^ n / (n.factorial * (1 - Real.exp (-lam)))

/-- Unfolding lemma for `zeroTruncPoissonPMF`. -/
theorem zeroTruncPoissonPMF_def (lam : ℝ) (n : ℕ) :
    zeroTruncPoissonPMF lam n =
      if n = 0 then 0 else Real.exp (-lam) * lam ^ n / (n.factorial * (1 - Real.exp (-lam))) :=
  (rfl)

/-- The zero-truncated Poisson probability mass vanishes at `0`. -/
@[simp, grind =]
theorem zeroTruncPoissonPMF_zero (lam : ℝ) : zeroTruncPoissonPMF lam 0 = 0 := by
  simp [zeroTruncPoissonPMF]

/-- At a positive integer `n`, the zero-truncated Poisson probability mass is
`exp (-lam) * lam ^ n / (n! * (1 - exp (-lam)))`. -/
theorem zeroTruncPoissonPMF_of_ne_zero (lam : ℝ) {n : ℕ} (hn : n ≠ 0) :
    zeroTruncPoissonPMF lam n =
      Real.exp (-lam) * lam ^ n / (n.factorial * (1 - Real.exp (-lam))) := by
  simp [zeroTruncPoissonPMF, hn]

/-- For a positive rate `lam`, every zero-truncated Poisson mass is nonnegative. -/
theorem zeroTruncPoissonPMF_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ zeroTruncPoissonPMF lam n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [zeroTruncPoissonPMF_of_ne_zero lam hn]
    have h1 : 0 < 1 - Real.exp (-lam) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
    positivity

/-- The zero-truncated Poisson measure on `ℕ` with rate `lam`. -/
def zeroTruncPoissonMeasure (lam : ℝ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (zeroTruncPoissonPMF lam n) • Measure.dirac n

/-- Unfolding lemma for `zeroTruncPoissonMeasure`. -/
theorem zeroTruncPoissonMeasure_def (lam : ℝ) :
    zeroTruncPoissonMeasure lam =
      Measure.sum fun n ↦ ENNReal.ofReal (zeroTruncPoissonPMF lam n) • Measure.dirac n :=
  (rfl)

/-- The singleton mass of `zeroTruncPoissonMeasure lam` at `n` is
`ENNReal.ofReal (zeroTruncPoissonPMF lam n)`. -/
@[simp, grind =]
theorem zeroTruncPoissonMeasure_singleton (lam : ℝ) (n : ℕ) :
    zeroTruncPoissonMeasure lam {n} = ENNReal.ofReal (zeroTruncPoissonPMF lam n) := by
  rw [zeroTruncPoissonMeasure, Measure.sum_apply _ (measurableSet_singleton n)]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- The zero-truncated Poisson measure assigns zero mass to `{0}`. -/
theorem zeroTruncPoissonMeasure_singleton_zero (lam : ℝ) :
    zeroTruncPoissonMeasure lam {0} = 0 := by
  simp

/-- The zero-truncated Poisson measure is measurable as a function of the rate `lam : ℝ`. -/
@[fun_prop]
theorem measurable_zeroTruncPoissonMeasure : Measurable zeroTruncPoissonMeasure := by
  unfold zeroTruncPoissonMeasure
  refine TauCeti.MeasureTheory.measurable_sum_smul_dirac fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, zeroTruncPoissonPMF]
  · simp_rw [zeroTruncPoissonPMF_of_ne_zero _ hn]
    fun_prop

/-- For `0 < lam`, the zero-truncated Poisson measure equals `poissonMeasure lam.toNNReal`
conditioned on `{n | 0 < n}`. -/
theorem zeroTruncPoissonMeasure_eq_cond_poissonMeasure {lam : ℝ} (hlam : 0 < lam) :
    zeroTruncPoissonMeasure lam = cond (poissonMeasure lam.toNNReal) {n | 0 < n} := by
  have h1 : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  have hcompl : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hmass :
      poissonMeasure lam.toNNReal {n | 0 < n} = ENNReal.ofReal (1 - Real.exp (-lam)) := by
    rw [hcompl, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
      poissonMeasure_singleton, Real.coe_toNNReal lam hlam.le]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  apply Measure.ext_of_singleton
  intro n
  rw [zeroTruncPoissonMeasure_singleton,
    cond_apply (MeasurableSet.of_discrete (s := {m : ℕ | 0 < m})), hmass]
  by_cases hn : n = 0
  · subst hn
    have hdisj : ({m : ℕ | 0 < m} ∩ ({0} : Set ℕ)) = ∅ := by
      ext m
      simp
    simp [hdisj]
  · have hmem : ({m : ℕ | 0 < m} ∩ ({n} : Set ℕ)) = {n} := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.pos_of_ne_zero hn, h⟩⟩
    rw [hmem, poissonMeasure_singleton, Real.coe_toNNReal lam hlam.le,
      zeroTruncPoissonPMF_of_ne_zero lam hn, ← ENNReal.ofReal_inv_of_pos h1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1.le)]
    congr 1
    field_simp [h1.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- For `0 < lam`, `zeroTruncPoissonMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_zeroTruncPoissonMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (zeroTruncPoissonMeasure lam) := by
  rw [zeroTruncPoissonMeasure_eq_cond_poissonMeasure hlam]
  have h1 : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  have hcompl : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hpos : poissonMeasure lam.toNNReal {n | 0 < n} ≠ 0 := by
    rw [hcompl, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
      poissonMeasure_singleton, Real.coe_toNNReal lam hlam.le]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ne_eq,
      ENNReal.ofReal_eq_zero]
    exact not_le.mpr h1
  exact cond_isProbabilityMeasure hpos

/-- The zero-truncated multivariate Poisson measure obtained by conditioning independent Poisson
counts with rates `rates : ι → ℝ≥0` on having positive total sum. -/
def multivariateZeroTruncPoissonMeasure {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) :
    Measure (ι → ℕ) :=
  cond (Measure.pi fun i ↦ poissonMeasure (rates i)) {k | 0 < ∑ i, k i}

/-- Unfolding lemma for `multivariateZeroTruncPoissonMeasure`. -/
theorem multivariateZeroTruncPoissonMeasure_def {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) :
    multivariateZeroTruncPoissonMeasure rates =
      cond (Measure.pi fun i ↦ poissonMeasure (rates i)) {k | 0 < ∑ i, k i} :=
  (rfl)

private lemma pi_poissonMeasure_pos_sum {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) :
    (Measure.pi fun i ↦ poissonMeasure (rates i)) {k | 0 < ∑ i, k i} =
      ENNReal.ofReal (1 - Real.exp (-(∑ i, (rates i : ℝ)))) := by
  have hmap := congrArg (fun μ : Measure ℕ ↦ μ {n | 0 < n}) (map_sum_pi_poissonMeasure rates)
  rw [Measure.map_apply (.of_discrete) (.of_discrete)] at hmap
  have hpre : (fun k : ι → ℕ ↦ ∑ i, k i) ⁻¹' {n | 0 < n} = {k : ι → ℕ | 0 < ∑ i, k i} := rfl
  rw [hpre] at hmap
  rw [hmap]
  have hcompl : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
    poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_sum]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- For positive total rate `0 < ∑ i, rates i`, `multivariateZeroTruncPoissonMeasure rates` is a
probability measure. -/
theorem isProbabilityMeasure_multivariateZeroTruncPoissonMeasure {ι : Type*} [Fintype ι]
    {rates : ι → ℝ≥0} (hr : 0 < ∑ i, rates i) :
    IsProbabilityMeasure (multivariateZeroTruncPoissonMeasure rates) := by
  rw [multivariateZeroTruncPoissonMeasure]
  refine cond_isProbabilityMeasure ?_
  rw [pi_poissonMeasure_pos_sum, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have hrR : (0 : ℝ) < ∑ i, (rates i : ℝ) := by exact_mod_cast hr
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrR))

/-- **Fisher–Soper factorization for zero-truncated multivariate Poisson counts**:
conditioning independent Poisson counts with rates `rates` (positive total rate) on a positive
total count equals drawing the total from `zeroTruncPoissonMeasure (∑ i, (rates i : ℝ))` and
allocating it across categories via `multinomialMeasure n p` with normalized weights
`p.weights i = rates i / ∑ j, rates j`. -/
theorem multivariateZeroTruncPoissonMeasure_eq_bind {ι : Type*} [Fintype ι]
    {rates : ι → ℝ≥0} (hr : 0 < ∑ i, rates i) (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, p.weights i = rates i / ∑ j, rates j) :
    multivariateZeroTruncPoissonMeasure rates =
      (zeroTruncPoissonMeasure (∑ i, (rates i : ℝ))).bind (fun n ↦ multinomialMeasure n p) := by
  classical
  have hrR : (0 : ℝ) < ∑ i, (rates i : ℝ) := by exact_mod_cast hr
  have h1 : 0 < 1 - Real.exp (-(∑ i, (rates i : ℝ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrR))
  have hrate : ∀ i, (∑ j, rates j) * p.weights i = rates i := fun i ↦ by
    rw [hp i, mul_div_cancel₀ _ hr.ne']
  have hpi : (Measure.pi fun i ↦ poissonMeasure (rates i)) =
      (poissonMeasure (∑ j, rates j)).bind (fun n ↦ multinomialMeasure n p) := by
    rw [bind_poissonMeasure_multinomialMeasure]
    congr 1
    funext i
    rw [hrate i]
  apply Measure.ext_of_singleton
  intro k
  rw [multivariateZeroTruncPoissonMeasure, cond_apply (.of_discrete),
    pi_poissonMeasure_pos_sum, Measure.bind_apply (measurableSet_singleton k) (.of_discrete),
    lintegral_countable']
  simp only [multinomialMeasure_singleton, ite_mul, zero_mul]
  rw [tsum_eq_single (∑ i, k i)]
  · by_cases hk : 0 < ∑ i, k i
    · have hinter : ({l : ι → ℕ | 0 < ∑ i, l i} ∩ {k}) = {k} := by
        ext l
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
      rw [hinter, hpi, Measure.bind_apply (measurableSet_singleton k) (.of_discrete),
        lintegral_countable']
      simp only [multinomialMeasure_singleton, ite_mul, zero_mul]
      rw [tsum_eq_single (∑ i, k i)]
      · simp only [↓reduceIte, zeroTruncPoissonMeasure_singleton]
        rw [zeroTruncPoissonPMF_of_ne_zero _ (Nat.ne_of_gt hk), poissonMeasure_singleton,
          NNReal.coe_sum, ← ENNReal.ofReal_inv_of_pos h1,
          mul_left_comm (ENNReal.ofReal (1 - Real.exp (-(∑ i, (rates i : ℝ))))⁻¹),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr h1.le)]
        congr 2
        field_simp [h1.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (∑ i, k i)))]
      · intro n hn
        simp [Ne.symm hn]
    · have hk0 : ∑ i, k i = 0 := Nat.eq_zero_of_not_pos hk
      have hinter : ({l : ι → ℕ | 0 < ∑ i, l i} ∩ {k}) = ∅ := by
        ext l
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hl hlk
        exact hk (hlk ▸ hl)
      rw [hinter, measure_empty, mul_zero, ite_eq_left rfl, hk0,
        zeroTruncPoissonMeasure_singleton_zero, mul_zero]
  · intro n hn
    simp [Ne.symm hn]

/-- Exact singleton mass of `multivariateZeroTruncPoissonMeasure rates` in the Fisher–Soper
multinomial times zero-truncated Poisson form. -/
theorem multivariateZeroTruncPoissonMeasure_singleton {ι : Type*} [Fintype ι]
    {rates : ι → ℝ≥0} (hr : 0 < ∑ i, rates i) (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, p.weights i = rates i / ∑ j, rates j) (k : ι → ℕ) :
    multivariateZeroTruncPoissonMeasure rates {k} =
      if 0 < ∑ i, k i then
        ENNReal.ofReal
          ((((∑ i, k i).factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
            (∏ i, (p.weights i : ℝ) ^ k i) *
            (((∑ i, (rates i : ℝ)) ^ (∑ i, k i) * Real.exp (-(∑ i, (rates i : ℝ)))) /
              (((∑ i, k i).factorial : ℝ) * (1 - Real.exp (-(∑ i, (rates i : ℝ)))))))
      else 0 := by
  classical
  rw [multivariateZeroTruncPoissonMeasure_eq_bind hr p hp,
    Measure.bind_apply (measurableSet_singleton k) (.of_discrete), lintegral_countable']
  simp only [multinomialMeasure_singleton, ite_mul, zero_mul]
  rw [tsum_eq_single (∑ i, k i)]
  · rw [ite_eq_left rfl, zeroTruncPoissonMeasure_singleton]
    by_cases hk : 0 < ∑ i, k i
    · rw [ite_eq_left hk, zeroTruncPoissonPMF_of_ne_zero _ (Nat.ne_of_gt hk),
        ← ENNReal.ofReal_toReal (multinomialWeight_ne_top _ _), multinomialWeight_toReal,
        multinomialWeightReal_def]
      have hprod : (∏ i, ((k i).factorial : ℝ)) ≠ 0 := by positivity
      have hcoeff : (Nat.multinomial Finset.univ k : ℝ) =
          ((∑ i, k i).factorial : ℝ) / ∏ i, ((k i).factorial : ℝ) := by
        apply (eq_div_iff hprod).2
        rw [mul_comm]
        exact_mod_cast Nat.multinomial_spec Finset.univ k
      have h1 : 0 < 1 - Real.exp (-(∑ i, (rates i : ℝ))) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hr)))
      rw [hcoeff, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have hk0 : ∑ i, k i = 0 := Nat.eq_zero_of_not_pos hk
      rw [ite_eq_right hk, hk0, zeroTruncPoissonPMF_zero, ENNReal.ofReal_zero, mul_zero]
  · intro n hn
    simp [Ne.symm hn]

/-! ## Section 2: Mixed Zero-Truncated Poisson (`MtP`) Distributions -/

/-- The mixing density `λ ↦ (1 - exp (-λ * κ)) * τ λ / ∫₀^∞ (1 - exp (-x * κ)) * τ x dx`
on `(0, ∞)` (and `0` for `λ ≤ 0`). -/
def mtpMixingDensity (τ : ℝ → ℝ) (κ : ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then
    (1 - Real.exp (-lam * κ)) * τ lam /
      (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)
  else 0

/-- Unfolding lemma for `mtpMixingDensity`. -/
theorem mtpMixingDensity_def (τ : ℝ → ℝ) (κ : ℝ) (lam : ℝ) :
    mtpMixingDensity τ κ lam =
      if 0 < lam then
        (1 - Real.exp (-lam * κ)) * τ lam /
          (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)
      else 0 :=
  (rfl)

/-- For `0 < lam`, `mtpMixingDensity τ κ lam` evaluates to the normalized tilted Lévy density. -/
@[simp]
theorem mtpMixingDensity_of_pos (τ : ℝ → ℝ) (κ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mtpMixingDensity τ κ lam =
      (1 - Real.exp (-lam * κ)) * τ lam /
        (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x) := by
  simp [mtpMixingDensity, hlam]

/-- For `lam ≤ 0`, `mtpMixingDensity τ κ lam` vanishes. -/
@[simp]
theorem mtpMixingDensity_of_nonpos (τ : ℝ → ℝ) (κ : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    mtpMixingDensity τ κ lam = 0 := by
  simp [mtpMixingDensity, hlam.not_gt]

/-- The mixing probability measure on `ℝ` with density `mtpMixingDensity τ κ` with respect to
Lebesgue measure. -/
def mtpMixingMeasure (τ : ℝ → ℝ) (κ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mtpMixingDensity τ κ x)

/-- Unfolding lemma for `mtpMixingMeasure`. -/
theorem mtpMixingMeasure_def (τ : ℝ → ℝ) (κ : ℝ) :
    mtpMixingMeasure τ κ = volume.withDensity fun x ↦ ENNReal.ofReal (mtpMixingDensity τ κ x) :=
  (rfl)

private lemma ae_pos_mtpMixingMeasure (τ : ℝ → ℝ) (κ : ℝ) :
    ∀ᵐ lam ∂mtpMixingMeasure τ κ, 0 < lam := by
  rw [mtpMixingMeasure, ae_iff]
  have hsub : {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ := by
    ext x
    simp
  rw [hsub, withDensity_apply _ measurableSet_Ioi.compl]
  refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
  rw [mem_compl_iff, mem_Ioi, not_lt] at hx
  simp [mtpMixingDensity_of_nonpos τ _ hx]

/-- Under nonnegativity on `(0, ∞)`, integrability of `(1 - exp (-x * κ)) * τ x`, and
positivity of the Laplace exponent integral, `mtpMixingMeasure τ κ` is a probability measure. -/
theorem isProbabilityMeasure_mtpMixingMeasure {τ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hτ_nonneg : ∀ x > 0, 0 ≤ τ x)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x) :
    IsProbabilityMeasure (mtpMixingMeasure τ κ) := by
  refine ⟨?_⟩
  rw [mtpMixingMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (mtpMixingDensity τ κ x) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [mtpMixingDensity_of_nonpos τ κ hx]
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
  have hcongr : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (mtpMixingDensity τ κ x) =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x /
          (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y * κ)) * τ y)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [mtpMixingDensity_of_pos τ κ hx]
  rw [hcongr]
  have hnn : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ (1 - Real.exp (-x * κ)) * τ x /
        (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y * κ)) * τ y) := fun x hx ↦ by
    have h1 : 0 ≤ 1 - Real.exp (-x * κ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out, hκ]))
    exact div_nonneg (mul_nonneg h1 (hτ_nonneg x hx)) hpos.le
  have hint_div : IntegrableOn
      (fun x ↦ (1 - Real.exp (-x * κ)) * τ x /
        (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y * κ)) * τ y)) (Ioi 0) :=
    hint.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)),
    integral_div, div_self hpos.ne', ENNReal.ofReal_one]

/-- For a generalized Gamma Lévy density `ggLevyDensity α ζ θ` with `α < 1`, `0 ≤ ζ`
(and `0 < ζ` when `α ≤ 0`), `0 < θ`, and `0 < κ`, `mtpMixingMeasure (ggLevyDensity α ζ θ) κ`
is a probability measure. -/
theorem isProbabilityMeasure_mtpMixingMeasure_gg {α ζ θ κ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 < θ) (hκ : 0 < κ) :
    IsProbabilityMeasure (mtpMixingMeasure (ggLevyDensity α ζ θ) κ) := by
  refine isProbabilityMeasure_mtpMixingMeasure hκ (fun x _ ↦ ggLevyDensity_nonneg hα hθ.le x)
    (integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos hκ.le) ?_
  rw [integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos hκ.le]
  exact mul_pos hθ (ggLaplaceExponent_pos_val hζ hζ_pos hκ)

/-- The univariate `MtP` probability mass function at `n : ℕ`. -/
def mtpUnivariatePMF (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    κ ^ n * (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-x * κ) * τ x) /
      (n.factorial * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x))

/-- Unfolding lemma for `mtpUnivariatePMF`. -/
theorem mtpUnivariatePMF_def (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) :
    mtpUnivariatePMF τ κ n =
      if n = 0 then 0
      else
        κ ^ n * (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-x * κ) * τ x) /
          (n.factorial * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) :=
  (rfl)

/-- The univariate `MtP` probability mass function vanishes at `0`. -/
@[simp, grind =]
theorem mtpUnivariatePMF_zero (τ : ℝ → ℝ) (κ : ℝ) : mtpUnivariatePMF τ κ 0 = 0 := by
  simp [mtpUnivariatePMF]

/-- For `n ≠ 0`, `mtpUnivariatePMF τ κ n` equals the tilted moment integral divided by
`n! * ∫₀^∞ (1 - exp (-x * κ)) * τ x dx`. -/
theorem mtpUnivariatePMF_of_ne_zero (τ : ℝ → ℝ) (κ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    mtpUnivariatePMF τ κ n =
      κ ^ n * (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-x * κ) * τ x) /
        (n.factorial * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) := by
  simp [mtpUnivariatePMF, hn]

/-- The univariate mixed zero-truncated Poisson (`MtP`) measure on `ℕ`. -/
def mtpUnivariateMeasure (τ : ℝ → ℝ) (κ : ℝ) : Measure ℕ :=
  (mtpMixingMeasure τ κ).bind fun lam ↦ zeroTruncPoissonMeasure (lam * κ)

/-- Unfolding lemma for `mtpUnivariateMeasure`. -/
theorem mtpUnivariateMeasure_def (τ : ℝ → ℝ) (κ : ℝ) :
    mtpUnivariateMeasure τ κ =
      (mtpMixingMeasure τ κ).bind fun lam ↦ zeroTruncPoissonMeasure (lam * κ) :=
  (rfl)

/-- For `0 < κ`, if `mtpMixingMeasure τ κ` is a probability measure, then
`mtpUnivariateMeasure τ κ` is a probability measure. -/
theorem isProbabilityMeasure_mtpUnivariateMeasure {τ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hmix : IsProbabilityMeasure (mtpMixingMeasure τ κ)) :
    IsProbabilityMeasure (mtpUnivariateMeasure τ κ) := by
  rw [mtpUnivariateMeasure]
  have hmeas : Measurable fun lam : ℝ ↦ zeroTruncPoissonMeasure (lam * κ) :=
    measurable_zeroTruncPoissonMeasure.comp (measurable_id.mul_const κ)
  refine isProbabilityMeasure_bind hmeas.aemeasurable ?_
  filter_upwards [ae_pos_mtpMixingMeasure τ κ] with lam hlam
  exact isProbabilityMeasure_zeroTruncPoissonMeasure (mul_pos hlam hκ)

/-- `mtpUnivariateMeasure τ κ` puts zero mass at `{0}`. -/
@[simp]
theorem mtpUnivariateMeasure_singleton_zero (τ : ℝ → ℝ) (κ : ℝ) :
    mtpUnivariateMeasure τ κ {0} = 0 := by
  have hmeas : Measurable fun lam : ℝ ↦ zeroTruncPoissonMeasure (lam * κ) :=
    measurable_zeroTruncPoissonMeasure.comp (measurable_id.mul_const κ)
  rw [mtpUnivariateMeasure, Measure.bind_apply (measurableSet_singleton 0) hmeas.aemeasurable]
  simp

/-- For `0 < κ` and `n ≥ 1`, the singleton mass of `mtpUnivariateMeasure τ κ` at `n` is
`ENNReal.ofReal (mtpUnivariatePMF τ κ n)`. -/
theorem mtpUnivariateMeasure_singleton {τ : ℝ → ℝ} {κ : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hn : 1 ≤ n) (hτ_meas : Measurable τ) (hτ_nonneg : ∀ x > 0, 0 ≤ τ x)
    (hint_mom : IntegrableOn (fun x ↦ x ^ n * Real.exp (-x * κ) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x) :
    mtpUnivariateMeasure τ κ {n} = ENNReal.ofReal (mtpUnivariatePMF τ κ n) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmeas : Measurable fun lam : ℝ ↦ zeroTruncPoissonMeasure (lam * κ) :=
    measurable_zeroTruncPoissonMeasure.comp (measurable_id.mul_const κ)
  have hdens_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (mtpMixingDensity τ κ x) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold mtpMixingDensity
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [mtpUnivariateMeasure, Measure.bind_apply (measurableSet_singleton n) hmeas.aemeasurable]
  simp_rw [zeroTruncPoissonMeasure_singleton]
  rw [mtpMixingMeasure, lintegral_withDensity_eq_lintegral_mul _ hdens_meas
    (by
      refine ENNReal.measurable_ofReal.comp ?_
      simp_rw [zeroTruncPoissonPMF_of_ne_zero _ hn0]
      fun_prop)]
  have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ,
      ENNReal.ofReal (mtpMixingDensity τ κ x) *
        ENNReal.ofReal (zeroTruncPoissonPMF (x * κ) n) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [mtpMixingDensity_of_nonpos τ κ hx]
  change ∫⁻ x, ENNReal.ofReal (mtpMixingDensity τ κ x) *
      ENNReal.ofReal (zeroTruncPoissonPMF (x * κ) n) = _
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
  set ψ := ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y * κ)) * τ y
  have hcongr : ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (mtpMixingDensity τ κ x) *
        ENNReal.ofReal (zeroTruncPoissonPMF (x * κ) n) =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (κ ^ n / (n.factorial * ψ) * (x ^ n * Real.exp (-x * κ) * τ x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h1 : 0 < 1 - Real.exp (-x * κ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.out, hκ]))
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [mtpMixingDensity_of_pos τ κ hx, zeroTruncPoissonPMF_of_ne_zero _ hn0,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h1.le (hτ_nonneg x hx)) hpos.le)]
    congr 1
    have hneg : -(x * κ) = -x * κ := by ring
    have h1' : 1 - Real.exp (-(x * κ)) ≠ 0 := by rw [hneg]; exact h1.ne'
    rw [mul_pow, ← hneg]
    field_simp [h1', hpos.ne', hfac]
  rw [hcongr]
  have hint_scaled : IntegrableOn
      (fun x ↦ κ ^ n / (n.factorial * ψ) * (x ^ n * Real.exp (-x * κ) * τ x)) (Ioi 0) :=
    hint_mom.const_mul _
  have hnn : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ κ ^ n / (n.factorial * ψ) * (x ^ n * Real.exp (-x * κ) * τ x) := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hτx : 0 ≤ τ x := hτ_nonneg x hx0
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)),
    integral_const_mul, mtpUnivariatePMF_of_ne_zero τ κ hn0]
  congr 1
  ring

/-- The multivariate mixed zero-truncated Poisson (`MtP`) measure on `ι → ℕ`, obtained by drawing
a total count from `mtpUnivariateMeasure τ (∑ i, (w i : ℝ))` and allocating it via
`multinomialMeasure n p`. -/
def mtpMultivariateMeasure {ι : Type*} [Fintype ι] (τ : ℝ → ℝ) (w : ι → ℝ≥0)
    (p : StdSimplex ℝ≥0 ι) : Measure (ι → ℕ) :=
  (mtpUnivariateMeasure τ (∑ i, (w i : ℝ))).bind fun n ↦ multinomialMeasure n p

/-- Unfolding lemma for `mtpMultivariateMeasure`. -/
theorem mtpMultivariateMeasure_def {ι : Type*} [Fintype ι] (τ : ℝ → ℝ) (w : ι → ℝ≥0)
    (p : StdSimplex ℝ≥0 ι) :
    mtpMultivariateMeasure τ w p =
      (mtpUnivariateMeasure τ (∑ i, (w i : ℝ))).bind fun n ↦ multinomialMeasure n p :=
  (rfl)

/-- If `mtpUnivariateMeasure τ (∑ i, (w i : ℝ))` is a probability measure, then
`mtpMultivariateMeasure τ w p` is a probability measure. -/
theorem isProbabilityMeasure_mtpMultivariateMeasure {ι : Type*} [Fintype ι]
    {τ : ℝ → ℝ} {w : ι → ℝ≥0} (p : StdSimplex ℝ≥0 ι)
    (huni : IsProbabilityMeasure (mtpUnivariateMeasure τ (∑ i, (w i : ℝ)))) :
    IsProbabilityMeasure (mtpMultivariateMeasure τ w p) := by
  rw [mtpMultivariateMeasure]
  exact isProbabilityMeasure_bind (Measurable.of_discrete).aemeasurable
    (ae_of_all _ fun n ↦ isProbabilityMeasure_multinomialMeasure n p)

/-- Exact singleton mass of `mtpMultivariateMeasure τ w p` at `k : ι → ℕ`. -/
@[simp, grind =]
theorem mtpMultivariateMeasure_singleton {ι : Type*} [Fintype ι]
    (τ : ℝ → ℝ) (w : ι → ℝ≥0) (p : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    mtpMultivariateMeasure τ w p {k} =
      multinomialWeight p.weights k * mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) {∑ i, k i} := by
  classical
  rw [mtpMultivariateMeasure, Measure.bind_apply (measurableSet_singleton k) (.of_discrete),
    lintegral_countable']
  simp only [multinomialMeasure_singleton, ite_mul, zero_mul]
  rw [tsum_eq_single (∑ i, k i)]
  · rw [ite_eq_left rfl]
  · intro n hn
    simp [Ne.symm hn]

/-- `mtpMultivariateMeasure τ w p` puts zero mass at `{0}`. -/
theorem mtpMultivariateMeasure_singleton_zero {ι : Type*} [Fintype ι]
    (τ : ℝ → ℝ) (w : ι → ℝ≥0) (p : StdSimplex ℝ≥0 ι) :
    mtpMultivariateMeasure τ w p {0} = 0 := by
  simp

/-- For `0 < ∑ i, w i` and a nonzero count vector `k` (with `1 ≤ ∑ i, k i`), under measurability,
nonnegativity, moment integrability, and positive Laplace exponent, the singleton mass of
`mtpMultivariateMeasure τ w p` at `k` is the extended-real image of
`multinomialWeightReal p.weights k * mtpUnivariatePMF τ (∑ i, (w i : ℝ)) (∑ i, k i)`. -/
theorem mtpMultivariateMeasure_singleton_of_pos {ι : Type*} [Fintype ι]
    {τ : ℝ → ℝ} {w : ι → ℝ≥0} (p : StdSimplex ℝ≥0 ι) {k : ι → ℕ}
    (hw : 0 < ∑ i, w i) (hk : 1 ≤ ∑ i, k i) (hτ_meas : Measurable τ)
    (hτ_nonneg : ∀ x > 0, 0 ≤ τ x)
    (hint_mom : IntegrableOn
      (fun x ↦ x ^ (∑ i, k i) * Real.exp (-x * ∑ i, (w i : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ i, (w i : ℝ))) * τ x) :
    mtpMultivariateMeasure τ w p {k} =
      ENNReal.ofReal
        (multinomialWeightReal p.weights k *
          mtpUnivariatePMF τ (∑ i, (w i : ℝ)) (∑ i, k i)) := by
  have hwR : (0 : ℝ) < ∑ i, (w i : ℝ) := by exact_mod_cast hw
  rw [mtpMultivariateMeasure_singleton, mtpUnivariateMeasure_singleton hwR hk hτ_meas
    hτ_nonneg hint_mom hpos, ← ENNReal.ofReal_toReal (multinomialWeight_ne_top _ _),
    multinomialWeight_toReal, ← ENNReal.ofReal_mul (multinomialWeightReal_nonneg _ _)]

/-- Mixing `multivariateZeroTruncPoissonMeasure (fun i ↦ lam.toNNReal * w i)` against
`mtpMixingMeasure τ (∑ i, (w i : ℝ))` recovers `mtpMultivariateMeasure τ w p`. -/
theorem mtpMultivariateMeasure_eq_bind_mixing {ι : Type*} [Fintype ι]
    (τ : ℝ → ℝ) {w : ι → ℝ≥0} (hw : 0 < ∑ i, w i) (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, p.weights i = w i / ∑ j, w j) :
    (mtpMixingMeasure τ (∑ i, (w i : ℝ))).bind
        (fun lam ↦ multivariateZeroTruncPoissonMeasure (fun i ↦ lam.toNNReal * w i)) =
      mtpMultivariateMeasure τ w p := by
  classical
  have hmeas_ztp : Measurable fun lam : ℝ ↦ zeroTruncPoissonMeasure (lam * ∑ i, (w i : ℝ)) :=
    measurable_zeroTruncPoissonMeasure.comp (measurable_id.mul_const _)
  have hmeas_mn : Measurable fun n : ℕ ↦ multinomialMeasure n p := .of_discrete
  have hmeas_mztp :
      Measurable fun lam : ℝ ↦
        multivariateZeroTruncPoissonMeasure (fun i ↦ lam.toNNReal * w i) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hpi : Measurable fun lam : ℝ ↦
        Measure.pi fun i ↦ poissonMeasure (lam.toNNReal * w i) := by
      simpa only [mul_comm] using
        (TauCeti.Probability.measurable_pi_poissonMeasure_mul_toNNReal w)
    have hcond :
        (fun lam : ℝ ↦ multivariateZeroTruncPoissonMeasure (fun i ↦ lam.toNNReal * w i) s) =
        fun lam : ℝ ↦
          ((Measure.pi fun i ↦ poissonMeasure (lam.toNNReal * w i)) {k | 0 < ∑ i, k i})⁻¹ *
            (Measure.pi fun i ↦ poissonMeasure (lam.toNNReal * w i))
              ({k | 0 < ∑ i, k i} ∩ s) := by
      funext lam
      rw [multivariateZeroTruncPoissonMeasure, cond_apply (.of_discrete)]
    rw [hcond]
    exact ((Measure.measurable_coe MeasurableSet.of_discrete).comp hpi).inv.mul
      ((Measure.measurable_coe (MeasurableSet.of_discrete.inter hs)).comp hpi)
  have hae_eq : (fun lam : ℝ ↦ multivariateZeroTruncPoissonMeasure (fun i ↦ lam.toNNReal * w i))
      =ᵐ[mtpMixingMeasure τ (∑ i, (w i : ℝ))]
      fun lam : ℝ ↦
        (zeroTruncPoissonMeasure (lam * ∑ i, (w i : ℝ))).bind
          (fun n ↦ multinomialMeasure n p) := by
    filter_upwards [ae_pos_mtpMixingMeasure τ (∑ i, (w i : ℝ))] with lam hlam
    have hlam_nn : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
    have hsum_pos : 0 < ∑ i, lam.toNNReal * w i := by
      rw [← Finset.mul_sum]
      exact mul_pos hlam_nn hw
    have hp_scaled :
        ∀ i, p.weights i = (lam.toNNReal * w i) / ∑ j, lam.toNNReal * w j := fun i ↦ by
      rw [← Finset.mul_sum, mul_div_mul_left _ _ hlam_nn.ne', hp i]
    have hrate_eq : (∑ i, ((lam.toNNReal * w i : ℝ≥0) : ℝ)) = lam * ∑ i, (w i : ℝ) := by
      simp_rw [NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal lam hlam.le]
    rw [multivariateZeroTruncPoissonMeasure_eq_bind hsum_pos p hp_scaled, hrate_eq]
  rw [Measure.bind_congr_right hae_eq, mtpMultivariateMeasure, mtpUnivariateMeasure,
    Measure.bind_bind hmeas_ztp.aemeasurable hmeas_mn.aemeasurable]

/-- Conditioning `mtpMultivariateMeasure τ w p` on total count `{k | ∑ i, k i = n}` (when that
event has positive finite mass) yields `multinomialMeasure n p`. -/
theorem cond_mtpMultivariateMeasure_eq_multinomialMeasure {ι : Type*} [Fintype ι]
    (τ : ℝ → ℝ) (w : ι → ℝ≥0) (p : StdSimplex ℝ≥0 ι) (n : ℕ)
    (hpos : mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) {n} ≠ 0)
    (hfin : mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) {n} ≠ ∞) :
    cond (mtpMultivariateMeasure τ w p) {k | ∑ i, k i = n} = multinomialMeasure n p := by
  classical
  have hmn_prob : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  have hrestrict : (mtpMultivariateMeasure τ w p).restrict {k | ∑ i, k i = n} =
      mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) {n} • multinomialMeasure n p := by
    apply Measure.ext_of_singleton
    intro k
    rw [Measure.restrict_apply (measurableSet_singleton k), _root_.smul_apply, smul_eq_mul,
      multinomialMeasure_singleton]
    by_cases hk : ∑ i, k i = n
    · rw [ite_eq_left hk, Set.singleton_inter_of_mem (s := {l : ι → ℕ | ∑ i, l i = n}) hk,
        mtpMultivariateMeasure_singleton, hk, mul_comm]
    · rw [ite_eq_right hk, mul_zero,
        Set.singleton_inter_of_notMem (s := {l : ι → ℕ | ∑ i, l i = n}) hk, measure_empty]
  have hmass : mtpMultivariateMeasure τ w p {k | ∑ i, k i = n} =
      mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) {n} := by
    have h := congrArg (fun μ : Measure (ι → ℕ) ↦ μ Set.univ) hrestrict
    simpa [Measure.restrict_apply_univ] using h
  rw [ProbabilityTheory.cond, hmass, hrestrict, smul_smul, ENNReal.inv_mul_cancel hpos hfin,
    one_smul]

/-! ## Section 3: Generalized Gamma Closed-Form `MtP` Probability Mass Function -/

/-- The closed-form generalized Gamma `MtP` probability mass function across the three regimes
`0 < α`, `α = 0`, and `α < 0` (vanishing at `m = 0`). -/
def ggMtpPMF (α ζ κ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if 0 < α then
    κ ^ m * (κ + ζ) ^ (α - m) / ((κ + ζ) ^ α - ζ ^ α) *
      (α * Real.Gamma (m - α) / (m.factorial * Real.Gamma (1 - α)))
  else if α = 0 then
    κ ^ m * (κ + ζ) ^ (-(m : ℝ)) / (m * Real.log (1 + κ / ζ))
  else
    κ ^ m * (κ + ζ) ^ (α - m) / (ζ ^ α - (κ + ζ) ^ α) *
      (Real.Gamma (m - α) / (m.factorial * Real.Gamma (-α)))

/-- Unfolding lemma for `ggMtpPMF`. -/
theorem ggMtpPMF_def (α ζ κ : ℝ) (m : ℕ) :
    ggMtpPMF α ζ κ m =
      if m = 0 then 0
      else if 0 < α then
        κ ^ m * (κ + ζ) ^ (α - m) / ((κ + ζ) ^ α - ζ ^ α) *
          (α * Real.Gamma (m - α) / (m.factorial * Real.Gamma (1 - α)))
      else if α = 0 then
        κ ^ m * (κ + ζ) ^ (-(m : ℝ)) / (m * Real.log (1 + κ / ζ))
      else
        κ ^ m * (κ + ζ) ^ (α - m) / (ζ ^ α - (κ + ζ) ^ α) *
          (Real.Gamma (m - α) / (m.factorial * Real.Gamma (-α))) :=
  (rfl)

/-- `ggMtpPMF` vanishes at `m = 0`. -/
@[simp, grind =]
theorem ggMtpPMF_zero (α ζ κ : ℝ) : ggMtpPMF α ζ κ 0 = 0 := by
  simp [ggMtpPMF]

/-- At `α = 0` with `0 < ζ` and `0 < κ`, `ggMtpPMF 0 ζ κ m` coincides with the logarithmic-series
probability mass function `logarithmicSeriesWeightReal (κ / (κ + ζ)) m`. -/
theorem ggMtpPMF_zero_eq_logarithmicSeries {ζ κ : ℝ} (hζ : 0 < ζ) (hκ : 0 < κ) (m : ℕ) :
    ggMtpPMF 0 ζ κ m = logarithmicSeriesWeightReal (κ / (κ + ζ)) m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hκζ : 0 < κ + ζ := add_pos hκ hζ
    rw [ggMtpPMF, ite_eq_right hm, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl,
      logarithmicSeriesWeightReal_eq_div]
    have h1 : 1 - κ / (κ + ζ) = ζ / (κ + ζ) := by
      field_simp [hκζ.ne']
      ring
    have h2 : 1 + κ / ζ = (κ + ζ) / ζ := by
      field_simp [hζ.ne']
      ring
    have hlog : -Real.log (1 - κ / (κ + ζ)) = Real.log (1 + κ / ζ) := by
      rw [h1, h2, ← Real.log_inv, inv_div]
    have hpow : (κ / (κ + ζ)) ^ m = κ ^ m * (κ + ζ) ^ (-(m : ℝ)) := by
      rw [div_pow, Real.rpow_neg hκζ.le, Real.rpow_natCast, div_eq_mul_inv]
    rw [hlog, hpow]
    ring

/-- In the stable (`ζ = 0`, `0 < α`) case, `ggMtpPMF α 0 κ m` simplifies to the Sibuya
probability mass `α * Γ(m - α) / (m! * Γ(1 - α))` for `1 ≤ m`. -/
theorem ggMtpPMF_sibuya {α κ : ℝ} {m : ℕ} (hα0 : 0 < α) (hκ : 0 < κ) (hm : 1 ≤ m) :
    ggMtpPMF α 0 κ m = α * Real.Gamma (m - α) / (m.factorial * Real.Gamma (1 - α)) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [ggMtpPMF, ite_eq_right hm0, ite_eq_left hα0, add_zero, Real.zero_rpow hα0.ne', sub_zero]
  have hpow : κ ^ m * κ ^ (α - (m : ℝ)) = κ ^ α := by
    rw [← Real.rpow_natCast κ m, ← Real.rpow_add hκ]
    congr 1
    ring
  rw [hpow, div_self (Real.rpow_pos_of_pos hκ α).ne', one_mul]

/-- Euler Gamma moment evaluation for the generalized Gamma Lévy density. -/
private lemma integral_gg_moment {α ζ κ θ : ℝ} {m : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hm : 1 ≤ m)
    {τ : ℝ → ℝ}
    (hτ : ∀ x > 0, τ x = θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x)) :
    ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * τ x =
      θ / Real.Gamma (1 - α) * (κ + ζ) ^ (α - m) * Real.Gamma (m - α) := by
  have hshape : 0 < (m : ℝ) - α := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hrate : 0 < κ + ζ := add_pos_of_pos_of_nonneg hκ hζ
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      x ^ m * Real.exp (-x * κ) * τ x =
        (θ / Real.Gamma (1 - α)) * (x ^ ((m : ℝ) - α - 1) * Real.exp (-((κ + ζ) * x))) := by
    intro x hx
    rw [hτ x hx]
    have hpow : x ^ m * x ^ (-α - 1) = x ^ ((m : ℝ) - α - 1) := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx]
      congr 1
      ring
    have hexp : Real.exp (-x * κ) * Real.exp (-ζ * x) = Real.exp (-((κ + ζ) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      x ^ m * Real.exp (-x * κ) *
          (θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x))
          = (θ / Real.Gamma (1 - α)) * ((x ^ m * x ^ (-α - 1)) *
              (Real.exp (-x * κ) * Real.exp (-ζ * x))) := by ring
      _ = (θ / Real.Gamma (1 - α)) * (x ^ ((m : ℝ) - α - 1) * Real.exp (-((κ + ζ) * x))) := by
          rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hshape hrate, one_div, Real.inv_rpow hrate.le,
    ← Real.rpow_neg hrate.le]
  have hexp_eq : -((m : ℝ) - α) = α - m := by ring
  rw [hexp_eq]
  ring

/-- The univariate `MtP` pmf for a generalized Gamma Lévy density `τ` (whose Laplace exponent
equals `θ * ψ_gg` in the corresponding regime) agrees with `ggMtpPMF α ζ κ m` across all three
regimes `0 < α < 1`, `α = 0`, and `α < 0`. -/
theorem mtpUnivariatePMF_gg_eq_ggMtpPMF {α ζ κ θ : ℝ} (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ)
    (hθ : 0 < θ) (hζ_pos : α ≤ 0 → 0 < ζ) {τ : ℝ → ℝ}
    (hτ : ∀ x > 0, τ x = θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x))
    (hψ : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x =
      θ * (if 0 < α then ((κ + ζ) ^ α - ζ ^ α) / α
           else if α = 0 then Real.log (1 + κ / ζ)
           else (ζ ^ α - (κ + ζ) ^ α) / (-α)))
    (m : ℕ) :
    mtpUnivariatePMF τ κ m = ggMtpPMF α ζ κ m := by
  by_cases hm : m = 0
  · simp [hm]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  rw [mtpUnivariatePMF_of_ne_zero τ κ hm, integral_gg_moment hα1 hκ hζ hm1 hτ, hψ,
    ggMtpPMF, ite_eq_right hm]
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  by_cases hα_pos : 0 < α
  · rw [ite_eq_left hα_pos, ite_eq_left hα_pos]
    have hdiff : (κ + ζ) ^ α - ζ ^ α ≠ 0 := by
      have hlt : ζ ^ α < (κ + ζ) ^ α := Real.rpow_lt_rpow hζ (by linarith) hα_pos
      linarith
    field_simp [hθ.ne', hα_pos.ne', hG1, hfac, hdiff]
  · rw [ite_eq_right hα_pos, ite_eq_right hα_pos]
    by_cases hα0 : α = 0
    · subst hα0
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hζp : 0 < ζ := hζ_pos le_rfl
      have hlog : Real.log (1 + κ / ζ) ≠ 0 :=
        (Real.log_pos (by linarith [div_pos hκ hζp])).ne'
      have hGm : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
        have hm' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hm1]
          ring
        rw [hm', Real.Gamma_nat_eq_factorial]
      have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have := Nat.mul_factorial_pred hm
        exact_mod_cast this.symm
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hfac_pred : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      simp only [sub_zero, zero_sub, Real.Gamma_one, div_one]
      rw [hGm, hfac_m]
      field_simp [hθ.ne', hlog, hmR, hfac_pred]
    · rw [ite_eq_right hα0, ite_eq_right hα0]
      have hα_neg : α < 0 := lt_of_le_of_ne (le_of_not_gt hα_pos) hα0
      have hδ : 0 < -α := neg_pos.mpr hα_neg
      have hζp : 0 < ζ := hζ_pos hα_neg.le
      have hGδ : Real.Gamma (-α) ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
      have hGrec : Real.Gamma (1 - α) = (-α) * Real.Gamma (-α) := by
        have h1 : 1 - α = (-α) + 1 := by ring
        rw [h1, Real.Gamma_add_one hδ.ne']
      have hdiff : ζ ^ α - (κ + ζ) ^ α ≠ 0 := by
        have hlt : (κ + ζ) ^ α < ζ ^ α := by
          rw [show α = -(-α) by ring, Real.rpow_neg (by linarith), Real.rpow_neg hζp.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hζp (-α))
            (Real.rpow_lt_rpow hζp.le (by linarith) hδ)
        linarith
      rw [hGrec]
      field_simp [hθ.ne', hδ.ne', hGδ, hfac, hdiff]

/-- Unconditional generalized Gamma `MtP` probability mass formula for `ggLevyDensity α ζ θ`
across all three regimes `0 < α < 1`, `α = 0`, and `α < 0`. -/
theorem mtpUnivariatePMF_ggLevyDensity_eq_ggMtpPMF {α ζ κ θ : ℝ} (hα1 : α < 1) (hκ : 0 < κ)
    (hζ : 0 ≤ ζ) (hθ : 0 < θ) (hζ_pos : α ≤ 0 → 0 < ζ) (m : ℕ) :
    mtpUnivariatePMF (ggLevyDensity α ζ θ) κ m = ggMtpPMF α ζ κ m :=
  mtpUnivariatePMF_gg_eq_ggMtpPMF hα1 hκ hζ hθ hζ_pos
    (fun _ hx ↦ ggLevyDensity_of_pos α ζ θ hx)
    (by rw [integral_one_sub_exp_mul_ggLevyDensity hα1 hζ hζ_pos hκ.le, ggLaplaceExponent_def])
    m

/-- Unconditional singleton mass of `mtpUnivariateMeasure (ggLevyDensity α ζ θ) κ` at any
`m : ℕ`, expressed via `ggMtpPMF α ζ κ m`. -/
theorem mtpUnivariateMeasure_gg_singleton {α ζ κ θ : ℝ} (hα1 : α < 1) (hκ : 0 < κ)
    (hζ : 0 ≤ ζ) (hθ : 0 < θ) (hζ_pos : α ≤ 0 → 0 < ζ) (m : ℕ) :
    mtpUnivariateMeasure (ggLevyDensity α ζ θ) κ {m} =
      ENNReal.ofReal (ggMtpPMF α ζ κ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [mtpUnivariateMeasure_singleton hκ hm (measurable_ggLevyDensity α ζ θ)
        (fun x _ ↦ ggLevyDensity_nonneg hα1 hθ.le x)
        (integrableOn_pow_exp_mul_ggLevyDensity hα1 hm (add_pos_of_pos_of_nonneg hκ hζ))
        (by
          rw [integral_one_sub_exp_mul_ggLevyDensity hα1 hζ hζ_pos hκ.le]
          exact mul_pos hθ (ggLaplaceExponent_pos_val hζ hζ_pos hκ)),
      mtpUnivariatePMF_ggLevyDensity_eq_ggMtpPMF hα1 hκ hζ hθ hζ_pos m]

end Papers.arxiv_2103_11407
