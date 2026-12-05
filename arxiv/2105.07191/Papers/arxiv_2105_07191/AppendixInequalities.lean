module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.CallOption
public import TauCeti.Analysis.Analytic.Binomial
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Negative Binomial Call Expectations and Appendix A Inequalities

This module formalizes the negative binomial call expectation and the auxiliary inequalities in
Appendix A of Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*.

## Main definitions

* `Papers.arxiv_2105_07191.nbCallExpectation`: the expected call payoff
  `𝔼[(N_{r,p} - z)⁺]` under the negative binomial law `negativeBinomialMeasure r p`.
* `Papers.arxiv_2105_07191.ascPoch`: the ascending Pochhammer product `x (x + 1) ⋯ (x + n - 1)`.

## Main results

* `Papers.arxiv_2105_07191.nbCallExpectation_le_uniform` and
  `Papers.arxiv_2105_07191.nbCallExpectation_le_nonuniform`: uniform and non-uniform upper bounds
  on `𝔼[(N_{r,p} - z)⁺]` (Lemma A.1).
* `Papers.arxiv_2105_07191.pochhammerTailBound_one` through
  `Papers.arxiv_2105_07191.pochhammerTailBound_five`: ascending Pochhammer tail series bounds
  (Lemma A.2).

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 1 and
  Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

private lemma rpow_eq_hpow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

/-! ### Negative binomial call expectation -/

/-- The expected call payoff `𝔼[(N_{r,p} - z)⁺]` under the negative binomial distribution with
shape `r` and success probability `p`. -/
@[expose]
def nbCallExpectation (r p z : ℝ) : ℝ :=
  ∫ k : ℕ, ProbabilityTheory.callPayoff z (k : ℝ) ∂
    TauCeti.Probability.negativeBinomialMeasure r p

/-- Unfolding lemma for `nbCallExpectation`. -/
theorem nbCallExpectation_def (r p z : ℝ) :
    nbCallExpectation r p z =
      ∫ k : ℕ, ProbabilityTheory.callPayoff z (k : ℝ) ∂
        TauCeti.Probability.negativeBinomialMeasure r p :=
  rfl

/-- The negative binomial call expectation is non-negative for all parameters. -/
theorem nbCallExpectation_nonneg (r p z : ℝ) : 0 ≤ nbCallExpectation r p z :=
  integral_nonneg fun k ↦ ProbabilityTheory.callPayoff_nonneg z (k : ℝ)

/-- Integrability of the natural-number cast under `negativeBinomialMeasure` in the valid
parameter range. -/
theorem integrable_natCast_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.negativeBinomialMeasure r p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp0 hp1
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [TauCeti.Probability.negativeBinomialMeasure_zero hp0 hp1]
    exact integrable_dirac (by norm_num)
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · rw [TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one
      hr_pos.le]
    exact integrable_dirac (by norm_num)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1_lt
  set t : ℝ := 1 + p / (2 * (1 - p))
  have ht_gt_one : 1 < t := by
    dsimp [t]
    have : 0 < p / (2 * (1 - p)) := by positivity
    linarith
  have ht_abs : |(1 - p) * t| < 1 := by
    have hnonneg : 0 ≤ (1 - p) * t := by positivity
    rw [abs_of_nonneg hnonneg]
    have hcalc : (1 - p) * t = 1 - p / 2 := by
      dsimp [t]
      field_simp
      ring
    linarith
  have hint_pow : Integrable (fun k : ℕ ↦ t ^ k)
      (TauCeti.Probability.negativeBinomialMeasure r p) :=
    (TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hr_pos hp0 hp1 t).mpr ht_abs
  have htsub_pos : 0 < t - 1 := sub_pos.mpr ht_gt_one
  refine (hint_pow.const_mul (t - 1)⁻¹).mono'
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hbern : 1 + (k : ℝ) * (t - 1) ≤ t ^ k := by
    have h1 : 1 + (k : ℝ) * (t - 1) ≤ (1 + (t - 1)) ^ k :=
      one_add_mul_le_pow (by linarith) k
    simpa only [add_sub_cancel] using h1
  have hk_le : (k : ℝ) * (t - 1) ≤ t ^ k := by linarith
  calc
    (k : ℝ) = (t - 1)⁻¹ * ((k : ℝ) * (t - 1)) := by
      rw [mul_comm (k : ℝ), ← mul_assoc, inv_mul_cancel₀ htsub_pos.ne', one_mul]
    _ ≤ (t - 1)⁻¹ * t ^ k := by gcongr

/-- Integrability of the call payoff under `negativeBinomialMeasure` for all parameters. -/
theorem integrable_callPayoff_negativeBinomialMeasure (r p z : ℝ) :
    Integrable (fun k : ℕ ↦ ProbabilityTheory.callPayoff z (k : ℝ))
      (TauCeti.Probability.negativeBinomialMeasure r p) := by
  by_cases hparam : 0 ≤ r ∧ 0 < p ∧ p ≤ 1
  · obtain ⟨hr, hp0, hp1⟩ := hparam
    have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp0 hp1
    have hint_cast := integrable_natCast_negativeBinomialMeasure hr hp0 hp1
    refine (hint_cast.add (integrable_const |z|)).mono'
      (measurable_of_countable fun k : ℕ ↦
        ProbabilityTheory.callPayoff z (k : ℝ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (ProbabilityTheory.callPayoff_nonneg z (k : ℝ))]
    rw [ProbabilityTheory.callPayoff_apply]
    dsimp only [Pi.add_apply]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hz_nonneg : 0 ≤ |z| := abs_nonneg z
    apply max_le
    · linarith [neg_abs_le z]
    · linarith
  · rw [TauCeti.Probability.negativeBinomialMeasure_eq_zero_of_invalid hparam]
    exact integrable_zero_measure

/-- Expresses `nbCallExpectation` as `ProbabilityTheory.callPriceMeasure` of the pushed-forward
negative binomial law on `ℝ`. -/
theorem nbCallExpectation_eq_callPriceMeasure (r p z : ℝ) :
    nbCallExpectation r p z =
      ProbabilityTheory.callPriceMeasure
        ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) z := by
  rw [ProbabilityTheory.callPriceMeasure_apply, nbCallExpectation_def,
    integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
      (ProbabilityTheory.lipschitzWith_one_callPayoff_right z).continuous.aestronglyMeasurable]

/-- Series expansion of `nbCallExpectation` over `ℕ`. -/
theorem nbCallExpectation_eq_tsum {r p : ℝ} (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) (z : ℝ) :
    nbCallExpectation r p z =
      ∑' k : ℕ, ProbabilityTheory.callPayoff z (k : ℝ) *
        TauCeti.Probability.negativeBinomialWeightReal r p k := by
  rw [nbCallExpectation_def, TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp0 hp1]
  have hint : Integrable (fun k : ℕ ↦ ProbabilityTheory.callPayoff z (k : ℝ))
      (Measure.sum fun k ↦ TauCeti.Probability.negativeBinomialWeight r p k • Measure.dirac k) := by
    rw [← TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp0 hp1]
    exact integrable_callPayoff_negativeBinomialMeasure r p z
  rw [integral_sum_measure hint]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm,
    TauCeti.Probability.negativeBinomialWeight_toReal hr hp0.le hp1 k]

/-! ### Ascending Pochhammer products and multichoose identities -/

/-- The ascending Pochhammer product `ascPoch x n = x (x + 1) ⋯ (x + n - 1)`. -/
@[expose]
def ascPoch (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x + (i : ℝ))

/-- Unfolding lemma for `ascPoch`. -/
theorem ascPoch_def (x : ℝ) (n : ℕ) :
    ascPoch x n = ∏ i ∈ Finset.range n, (x + (i : ℝ)) :=
  rfl

@[simp]
theorem ascPoch_zero (x : ℝ) : ascPoch x 0 = 1 := by
  simp [ascPoch_def]

@[simp]
theorem ascPoch_one (x : ℝ) : ascPoch x 1 = x := by
  simp [ascPoch_def]

theorem ascPoch_succ_right (x : ℝ) (n : ℕ) :
    ascPoch x (n + 1) = ascPoch x n * (x + (n : ℝ)) := by
  rw [ascPoch_def, Finset.prod_range_succ, ← ascPoch_def]

theorem ascPoch_succ_left (x : ℝ) (n : ℕ) :
    ascPoch x (n + 1) = x * ascPoch (x + 1) n := by
  rw [ascPoch_def, Finset.prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [ascPoch_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

theorem ascPoch_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < ascPoch x n := by
  rw [ascPoch_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  positivity

theorem ascPoch_one_eq_factorial (n : ℕ) : ascPoch (1 : ℝ) n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPoch_succ_right, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

theorem ascPoch_eq_ascPochhammer_eval (x : ℝ) (n : ℕ) :
    ascPoch x n = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPoch_succ_right, ascPochhammer_succ_eval, ih]

theorem factorial_mul_multichoose_eq_ascPoch (x : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.multichoose x n = ascPoch x n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact h.trans (ascPoch_eq_ascPochhammer_eval x n).symm

theorem multichoose_eq_ascPoch_div_factorial (x : ℝ) (n : ℕ) :
    Ring.multichoose x n = ascPoch x n / (n.factorial : ℝ) := by
  rw [← factorial_mul_multichoose_eq_ascPoch x n]
  field_simp

private theorem succ_mul_multichoose (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.multichoose x (n + 1) = x * Ring.multichoose (x + 1) n := by
  rw [multichoose_eq_ascPoch_div_factorial, multichoose_eq_ascPoch_div_factorial,
    ascPoch_succ_left, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem multichoose_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ Ring.multichoose x n := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · cases n with
    | zero => simp
    | succ n => simp
  · rw [multichoose_eq_ascPoch_div_factorial]
    exact div_nonneg (ascPoch_pos hx_pos n).le (Nat.cast_nonneg _)

/-! ### Lemma A.1: Uniform and non-uniform bounds on the NB call expectation -/

/-- **Lemma A.1 (i)**: Uniform upper bound on the negative binomial call expectation
`𝔼[(N_{r,p} - z)⁺] ≤ r (1 - p) / p` for `z ≥ 0`. -/
theorem nbCallExpectation_le_uniform {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) :
    nbCallExpectation r p z ≤ r * (1 - p) / p := by
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [nbCallExpectation_eq_tsum hr_pos.le hp0 hp1.le z]
  have hterm_le (k : ℕ) :
      ProbabilityTheory.callPayoff z (k : ℝ) *
          TauCeti.Probability.negativeBinomialWeightReal r p k ≤
        (k : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p k := by
    have hw_nonneg : 0 ≤ TauCeti.Probability.negativeBinomialWeightReal r p k := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le k]
      exact mul_nonneg (mul_nonneg (multichoose_nonneg hr_pos.le k)
        (Real.rpow_pos_of_pos hp0 r).le) (pow_nonneg hq_pos.le k)
    refine mul_le_mul_of_nonneg_right ?_ hw_nonneg
    rw [ProbabilityTheory.callPayoff_apply]
    exact max_le (by linarith) (Nat.cast_nonneg k)
  have hgeo := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r + 1) (x := 1 - p)
    (by rw [abs_of_pos hq_pos]; linarith)
  have hden : 1 - (1 - p) = p := by ring
  rw [hden] at hgeo
  have hshift (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p (k + 1) =
        (r * (1 - p) * Real.rpow p r) * (Ring.multichoose (r + 1) k * (1 - p) ^ k) := by
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le (k + 1)]
    calc
      ((k + 1 : ℕ) : ℝ) * (Ring.multichoose r (k + 1) * Real.rpow p r * (1 - p) ^ (k + 1)) =
          (((k + 1 : ℕ) : ℝ) * Ring.multichoose r (k + 1)) *
            (Real.rpow p r * ((1 - p) * (1 - p) ^ k)) := by
        rw [pow_succ']
        ring
      _ = (r * Ring.multichoose (r + 1) k) * (Real.rpow p r * ((1 - p) * (1 - p) ^ k)) := by
        rw [succ_mul_multichoose]
      _ = (r * (1 - p) * Real.rpow p r) * (Ring.multichoose (r + 1) k * (1 - p) ^ k) := by
        ring
  have hsum_shift :
      HasSum (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p (k + 1))
        ((r * (1 - p) * Real.rpow p r) * (1 / Real.rpow p (r + 1))) :=
    HasSum.congr_fun (hgeo.mul_left (r * (1 - p) * Real.rpow p r)) hshift
  have hsum_all :
      HasSum (fun k : ℕ ↦ (k : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p k)
        ((r * (1 - p) * Real.rpow p r) * (1 / Real.rpow p (r + 1)) + 0) := by
    have h0 :
        ∑ i ∈ Finset.range 1,
          (i : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p i = 0 := by simp
    rw [← h0]
    exact (hasSum_nat_add_iff
      (f := fun k : ℕ ↦ (k : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p k) 1).mp
      hsum_shift
  have hsum_lhs :
      Summable (fun k : ℕ ↦
        ProbabilityTheory.callPayoff z (k : ℝ) *
          TauCeti.Probability.negativeBinomialWeightReal r p k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) hterm_le hsum_all.summable
    have hw_nonneg : 0 ≤ TauCeti.Probability.negativeBinomialWeightReal r p k := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le k]
      exact mul_nonneg (mul_nonneg (multichoose_nonneg hr_pos.le k)
        (Real.rpow_pos_of_pos hp0 r).le) (pow_nonneg hq_pos.le k)
    exact mul_nonneg (ProbabilityTheory.callPayoff_nonneg z (k : ℝ)) hw_nonneg
  calc
    ∑' k : ℕ, ProbabilityTheory.callPayoff z (k : ℝ) *
        TauCeti.Probability.negativeBinomialWeightReal r p k ≤
      ∑' k : ℕ, (k : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p k :=
      hsum_lhs.tsum_le_tsum hterm_le hsum_all.summable
    _ = (r * (1 - p) * Real.rpow p r) * (1 / Real.rpow p (r + 1)) + 0 := hsum_all.tsum_eq
    _ = r * (1 - p) / p := by
      rw [add_zero, rpow_eq_hpow p r, rpow_eq_hpow p (r + 1), Real.rpow_add_one hp0.ne']
      have hpr : p ^ r ≠ 0 := (Real.rpow_pos_of_pos hp0 r).ne'
      field_simp

private lemma callPayoff_le_nat_mul_sub_one_div {z : ℝ} (hz : 1 < z) (k : ℕ) :
    ProbabilityTheory.callPayoff z (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / z := by
  have hz_pos : 0 < z := by linarith
  by_cases hkz : (k : ℝ) ≤ z
  · rw [ProbabilityTheory.callPayoff_of_le hkz]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
        have : 0 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by nlinarith
        exact div_nonneg this hz_pos.le
  · push Not at hkz
    rw [ProbabilityTheory.callPayoff_of_ge hkz.le, le_div_iff₀ hz_pos]
    have hprod : 0 ≤ ((k : ℝ) - z) * ((k : ℝ) + z - 1) := by nlinarith
    nlinarith

/-- **Lemma A.1 (ii)**: Non-uniform upper bound on the negative binomial call expectation
`𝔼[(N_{r,p} - z)⁺] ≤ r (r + 1) (1 - p)² / (z p²)` for `z > 1`. -/
theorem nbCallExpectation_le_nonuniform {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 1 < z) :
    nbCallExpectation r p z ≤ r * (r + 1) * (1 - p) ^ 2 / (z * p ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hz_pos : 0 < z := by linarith
  rw [nbCallExpectation_eq_tsum hr_pos.le hp0 hp1.le z]
  have hterm_le (k : ℕ) :
      ProbabilityTheory.callPayoff z (k : ℝ) *
          TauCeti.Probability.negativeBinomialWeightReal r p k ≤
        ((k : ℝ) * ((k : ℝ) - 1) / z) *
          TauCeti.Probability.negativeBinomialWeightReal r p k := by
    have hw_nonneg : 0 ≤ TauCeti.Probability.negativeBinomialWeightReal r p k := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le k]
      exact mul_nonneg (mul_nonneg (multichoose_nonneg hr_pos.le k)
        (Real.rpow_pos_of_pos hp0 r).le) (pow_nonneg hq_pos.le k)
    exact mul_le_mul_of_nonneg_right (callPayoff_le_nat_mul_sub_one_div hz k) hw_nonneg
  have hgeo := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r + 2) (x := 1 - p)
    (by rw [abs_of_pos hq_pos]; linarith)
  have hden : 1 - (1 - p) = p := by ring
  rw [hden] at hgeo
  have hshift (k : ℕ) :
      (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / z) *
          TauCeti.Probability.negativeBinomialWeightReal r p (k + 2) =
        (r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z) *
          (Ring.multichoose (r + 2) k * (1 - p) ^ k) := by
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le (k + 2)]
    have hk_sub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hk_sub]
    have hmc1 :
        ((k + 2 : ℕ) : ℝ) * Ring.multichoose r (k + 2) = r * Ring.multichoose (r + 1) (k + 1) :=
      succ_mul_multichoose r (k + 1)
    have hmc2 :
        ((k + 1 : ℕ) : ℝ) * Ring.multichoose (r + 1) (k + 1) =
          (r + 1) * Ring.multichoose (r + 2) k := by
      have h := succ_mul_multichoose (r + 1) k
      have hr2 : r + 1 + 1 = r + 2 := by ring
      rwa [hr2] at h
    have hmc :
        ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Ring.multichoose r (k + 2)) =
          r * (r + 1) * Ring.multichoose (r + 2) k := by
      calc
        ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Ring.multichoose r (k + 2)) =
            ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * Ring.multichoose r (k + 2)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (r * Ring.multichoose (r + 1) (k + 1)) := by rw [hmc1]
        _ = r * (((k + 1 : ℕ) : ℝ) * Ring.multichoose (r + 1) (k + 1)) := by ring
        _ = r * ((r + 1) * Ring.multichoose (r + 2) k) := by rw [hmc2]
        _ = r * (r + 1) * Ring.multichoose (r + 2) k := by ring
    calc
      (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / z) *
          (Ring.multichoose r (k + 2) * Real.rpow p r * (1 - p) ^ (k + 2)) =
        (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Ring.multichoose r (k + 2))) *
          (Real.rpow p r * ((1 - p) ^ 2 * (1 - p) ^ k) / z) := by
        rw [pow_add, mul_comm ((1 - p) ^ k) ((1 - p) ^ 2)]
        ring
      _ = (r * (r + 1) * Ring.multichoose (r + 2) k) *
          (Real.rpow p r * ((1 - p) ^ 2 * (1 - p) ^ k) / z) := by
        rw [hmc]
      _ = (r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z) *
          (Ring.multichoose (r + 2) k * (1 - p) ^ k) := by
        ring
  have hsum_shift :
      HasSum (fun k : ℕ ↦
          (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / z) *
            TauCeti.Probability.negativeBinomialWeightReal r p (k + 2))
        ((r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z) * (1 / Real.rpow p (r + 2))) :=
    HasSum.congr_fun (hgeo.mul_left (r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z)) hshift
  have hsum_all :
      HasSum (fun k : ℕ ↦
          ((k : ℝ) * ((k : ℝ) - 1) / z) *
            TauCeti.Probability.negativeBinomialWeightReal r p k)
        ((r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z) * (1 / Real.rpow p (r + 2)) + 0) := by
    have h01 :
        ∑ i ∈ Finset.range 2,
            ((i : ℝ) * ((i : ℝ) - 1) / z) *
              TauCeti.Probability.negativeBinomialWeightReal r p i = 0 := by
      simp [Finset.sum_range_succ]
    rw [← h01]
    exact (hasSum_nat_add_iff
      (f := fun k : ℕ ↦
        ((k : ℝ) * ((k : ℝ) - 1) / z) *
          TauCeti.Probability.negativeBinomialWeightReal r p k) 2).mp hsum_shift
  have hsum_lhs :
      Summable (fun k : ℕ ↦
        ProbabilityTheory.callPayoff z (k : ℝ) *
          TauCeti.Probability.negativeBinomialWeightReal r p k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) hterm_le hsum_all.summable
    have hw_nonneg : 0 ≤ TauCeti.Probability.negativeBinomialWeightReal r p k := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le k]
      exact mul_nonneg (mul_nonneg (multichoose_nonneg hr_pos.le k)
        (Real.rpow_pos_of_pos hp0 r).le) (pow_nonneg hq_pos.le k)
    exact mul_nonneg (ProbabilityTheory.callPayoff_nonneg z (k : ℝ)) hw_nonneg
  calc
    ∑' k : ℕ, ProbabilityTheory.callPayoff z (k : ℝ) *
        TauCeti.Probability.negativeBinomialWeightReal r p k ≤
      ∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) / z) *
        TauCeti.Probability.negativeBinomialWeightReal r p k :=
      hsum_lhs.tsum_le_tsum hterm_le hsum_all.summable
    _ = (r * (r + 1) * (1 - p) ^ 2 * Real.rpow p r / z) * (1 / Real.rpow p (r + 2)) + 0 :=
      hsum_all.tsum_eq
    _ = r * (r + 1) * (1 - p) ^ 2 / (z * p ^ 2) := by
      rw [add_zero, rpow_eq_hpow p r, rpow_eq_hpow p (r + 2), Real.rpow_add hp0 r 2,
        Real.rpow_two p]
      have hpr : p ^ r ≠ 0 := (Real.rpow_pos_of_pos hp0 r).ne'
      field_simp

/-! ### Lemma A.2: Ascending Pochhammer tail series bounds -/

private lemma tsum_le_of_step {f : ℕ → ℕ → ℝ} {k₀ : ℕ} {B : ℝ}
    (hbase : ∑' j : ℕ, f k₀ j ≤ B)
    (hstep : ∀ k ≥ k₀, ∀ j : ℕ, f (k + 1) j ≤ f k j)
    (hsumm : ∀ k ≥ k₀, Summable (f k)) :
    ∀ k ≥ k₀, ∑' j : ℕ, f k j ≤ B := by
  intro k hk
  induction hk with
  | refl => exact hbase
  | step hk ih =>
    rename_i m
    calc
      ∑' j : ℕ, f (m + 1) j ≤ ∑' j : ℕ, f m j :=
        (hsumm (m + 1) (Nat.le_succ_of_le hk)).tsum_le_tsum (hstep m hk) (hsumm m hk)
      _ ≤ B := ih

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ)
    (h0 : ∀ i ∈ Finset.range n, 0 ≤ f i) (hfg : ∀ i ∈ Finset.range n, f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (fun i hi ↦ h0 i (Finset.mem_range_succ_iff.mpr
        (le_of_lt (Finset.mem_range.mp hi))))
      (fun i hi ↦ hfg i (Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hi)))))
      (hfg n (Finset.self_mem_range_succ n)) (h0 n (Finset.self_mem_range_succ n)) ?_
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hi' := Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hi))
    exact le_trans (h0 i hi') (hfg i hi')

private lemma ascPoch_step_ratio_le {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (n : ℕ) (hcross : ∀ i ∈ Finset.range n, (b + i) * (c + i) ≤ (a + i) * (d + i)) :
    ascPoch b n / ascPoch d n ≤ ascPoch a n / ascPoch c n := by
  have hd_pos : 0 < ascPoch d n := ascPoch_pos hd n
  have hc_pos : 0 < ascPoch c n := ascPoch_pos hc n
  rw [div_le_div_iff₀ hd_pos hc_pos, ascPoch_def, ascPoch_def, ascPoch_def, ascPoch_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact prod_range_le_prod_range n (fun i _ ↦ by positivity) hcross

private lemma ascPoch_le_ascPoch {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ascPoch a n ≤ ascPoch b n := by
  rw [ascPoch_def, ascPoch_def]
  refine prod_range_le_prod_range n (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · linarith [Nat.cast_nonneg (α := ℝ) i]
  · linarith

private lemma one_le_ascPoch {b : ℝ} (hb : 1 ≤ b) (n : ℕ) : 1 ≤ ascPoch b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPoch_succ_right]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem ascPoch_add (x : ℝ) (m n : ℕ) :
    ascPoch x (m + n) = ascPoch x m * ascPoch (x + (m : ℝ)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ascPoch_succ_right, ascPoch_succ_right, ih]
    push_cast
    ring

/-- Geometric series summability for ascending Pochhammer ratios. -/
theorem summable_ascPoch_ratio_mul_pow {a b q : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (s t : ℕ) :
    Summable (fun j : ℕ ↦ (ascPoch a (j + s) / ascPoch b (j + t)) * q ^ j) := by
  set M : ℕ := Nat.ceil a + s
  have haM : a ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil a]
  have hM1 : 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    have : 1 ≤ (Nat.ceil a : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr ha
    linarith
  have hM_pos : 0 < 2 * M := by
    dsimp [M]
    have : 0 < Nat.ceil a := Nat.ceil_pos.mpr ha
    omega
  have hgeo := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := ((2 * M : ℕ) : ℝ)) (x := q) (by rw [abs_of_nonneg hq0]; exact hq1)).summable
  have hscale := hgeo.mul_left (ascPoch (M : ℝ) M / ascPoch b t)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hscale
  · exact mul_nonneg (div_nonneg (ascPoch_pos ha (j + s)).le (ascPoch_pos (by linarith) (j + t)).le)
      (pow_nonneg hq0 j)
  · have hnum : ascPoch a (j + s) ≤ ascPoch (M : ℝ) M * ascPoch ((2 * M : ℕ) : ℝ) j := by
      calc
        ascPoch a (j + s) ≤ ascPoch (M : ℝ) (j + s) := ascPoch_le_ascPoch ha.le haM (j + s)
        _ ≤ ascPoch (M : ℝ) ((j + s) + (M - s)) := by
          conv_rhs => rw [ascPoch_add]
          have h1 : 1 ≤ ascPoch ((M : ℝ) + ((j + s : ℕ) : ℝ)) (M - s) := by
            refine one_le_ascPoch ?_ (M - s)
            have hjs : (0 : ℝ) ≤ ((j + s : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1
            (ascPoch_pos (x := (M : ℝ)) (by positivity) (j + s)).le
          rwa [mul_one] at h2
        _ = ascPoch (M : ℝ) (M + j) := by
          congr 1
          omega
        _ = ascPoch (M : ℝ) M * ascPoch ((2 * M : ℕ) : ℝ) j := by
          rw [ascPoch_add]
          congr 2
          push_cast
          ring
    have hden : ascPoch b t * (j.factorial : ℝ) ≤ ascPoch b (j + t) := by
      rw [Nat.add_comm j t, ascPoch_add, ← ascPoch_one_eq_factorial j]
      exact mul_le_mul_of_nonneg_left
        (ascPoch_le_ascPoch zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) t]) j)
        (ascPoch_pos (by linarith) t).le
    have hnum_nonneg : 0 ≤ ascPoch (M : ℝ) M * ascPoch ((2 * M : ℕ) : ℝ) j :=
      mul_nonneg (ascPoch_pos (by linarith) M).le (ascPoch_pos (by exact_mod_cast hM_pos) j).le
    have hden'_pos : 0 < ascPoch b t * (j.factorial : ℝ) :=
      mul_pos (ascPoch_pos (by linarith) t) (Nat.cast_pos.mpr (Nat.factorial_pos j))
    have hdiv :
        ascPoch a (j + s) / ascPoch b (j + t) ≤
          (ascPoch (M : ℝ) M / ascPoch b t) * Ring.multichoose ((2 * M : ℕ) : ℝ) j := by
      calc
        ascPoch a (j + s) / ascPoch b (j + t) ≤
            (ascPoch (M : ℝ) M * ascPoch ((2 * M : ℕ) : ℝ) j) /
              (ascPoch b t * (j.factorial : ℝ)) :=
          div_le_div₀ hnum_nonneg hnum hden'_pos hden
        _ = (ascPoch (M : ℝ) M / ascPoch b t) * Ring.multichoose ((2 * M : ℕ) : ℝ) j := by
          rw [multichoose_eq_ascPoch_div_factorial]
          ring
    calc
      (ascPoch a (j + s) / ascPoch b (j + t)) * q ^ j ≤
          ((ascPoch (M : ℝ) M / ascPoch b t) * Ring.multichoose ((2 * M : ℕ) : ℝ) j) * q ^ j :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg hq0 j)
      _ = (ascPoch (M : ℝ) M / ascPoch b t) * (Ring.multichoose ((2 * M : ℕ) : ℝ) j * q ^ j) := by
        ring

private lemma hasSum_multichoose_rpow_neg {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose s n * (1 - p) ^ n) (Real.rpow p (-s)) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hgeo := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := s) (x := 1 - p)
    (by rw [abs_of_pos hq_pos]; linarith)
  have h1 : 1 - (1 - p) = p := by ring
  rwa [h1, ← inv_eq_one_div, ← Real.rpow_neg hp0.le s, ← rpow_eq_hpow] at hgeo

private lemma hasSum_multichoose_tail_one {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun j : ℕ ↦ Ring.multichoose s (j + 1) * (1 - p) ^ (j + 1)) (Real.rpow p (-s) - 1) := by
  have hgeo := hasSum_multichoose_rpow_neg (s := s) hp0 hp1
  have hsplit :
      Real.rpow p (-s) =
        (Real.rpow p (-s) - 1) + ∑ i ∈ Finset.range 1, Ring.multichoose s i * (1 - p) ^ i := by
    simp
  rw [hsplit] at hgeo
  exact (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ Ring.multichoose s n * (1 - p) ^ n) 1).mpr hgeo

private lemma hasSum_multichoose_tail_two {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun j : ℕ ↦ Ring.multichoose s (j + 2) * (1 - p) ^ (j + 2))
      (Real.rpow p (-s) - 1 - s * (1 - p)) := by
  have hgeo := hasSum_multichoose_rpow_neg (s := s) hp0 hp1
  have h01 : ∑ i ∈ Finset.range 2, Ring.multichoose s i * (1 - p) ^ i = 1 + s * (1 - p) := by
    simp [Finset.sum_range_succ]
  have hsplit :
      Real.rpow p (-s) = (Real.rpow p (-s) - 1 - s * (1 - p)) + (1 + s * (1 - p)) := by
    ring
  rw [hsplit, ← h01] at hgeo
  exact (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ Ring.multichoose s n * (1 - p) ^ n) 2).mpr hgeo

private lemma hasSum_multichoose_tail_three {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun j : ℕ ↦ Ring.multichoose s (j + 3) * (1 - p) ^ (j + 3))
      (Real.rpow p (-s) - 1 - s * (1 - p) - (s * (s + 1) / 2) * (1 - p) ^ 2) := by
  have hgeo := hasSum_multichoose_rpow_neg (s := s) hp0 hp1
  have hmc2 : Ring.multichoose s 2 = s * (s + 1) / 2 := by
    rw [multichoose_eq_ascPoch_div_factorial, ascPoch_succ_right, ascPoch_one]
    norm_num
  have h012 :
      ∑ i ∈ Finset.range 3, Ring.multichoose s i * (1 - p) ^ i =
        1 + s * (1 - p) + (s * (s + 1) / 2) * (1 - p) ^ 2 := by
    simp [Finset.sum_range_succ, hmc2]
  have hsplit :
      Real.rpow p (-s) =
        (Real.rpow p (-s) - 1 - s * (1 - p) - (s * (s + 1) / 2) * (1 - p) ^ 2) +
          (1 + s * (1 - p) + (s * (s + 1) / 2) * (1 - p) ^ 2) := by
    ring
  rw [hsplit, ← h012] at hgeo
  exact (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ Ring.multichoose s n * (1 - p) ^ n) 3).mpr hgeo

/-- Monotonicity of ascending Pochhammer ratios under simultaneous unit shifts. -/
theorem ascPoch_shift_ratio_le {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ascPoch (a + ((m + 1 : ℕ) : ℝ)) n / ascPoch ((m + 1 : ℕ) : ℝ) n ≤
      ascPoch (a + (m : ℝ)) n / ascPoch (m : ℝ) n := by
  refine ascPoch_step_ratio_le (by positivity)
    (c := (m : ℝ)) (d := ((m + 1 : ℕ) : ℝ))
    (by exact_mod_cast hm) (by exact_mod_cast (by omega : 0 < m + 1)) n fun i _ ↦ ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- **Lemma A.2 (i)**: First ascending Pochhammer tail bound for `k ≥ 1`. -/
theorem pochhammerTailBound_one {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) :
    ∑' j : ℕ, (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch (k : ℝ) (j + 1)) * (1 - p) ^ (j + 1) ≤
      Real.rpow p (-(r + 1)) - 1 := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  refine tsum_le_of_step
    (f := fun m j ↦ (ascPoch (r + (m : ℝ)) (j + 1) / ascPoch (m : ℝ) (j + 1)) * (1 - p) ^ (j + 1))
    ?_ (fun m hm j ↦ ?_) (fun m hm ↦ ?_) k hk
  · have hbase_eq :
        (fun j : ℕ ↦
          (ascPoch (r + ((1 : ℕ) : ℝ)) (j + 1) / ascPoch ((1 : ℕ) : ℝ) (j + 1)) *
            (1 - p) ^ (j + 1)) =
        (fun j : ℕ ↦ Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1)) := by
      funext j
      rw [Nat.cast_one, ascPoch_one_eq_factorial, multichoose_eq_ascPoch_div_factorial]
    rw [hbase_eq, (hasSum_multichoose_tail_one hp0 hp1).tsum_eq]
  · exact mul_le_mul_of_nonneg_right
      (ascPoch_shift_ratio_le (by positivity) (by omega) (j + 1))
      (pow_nonneg hq_pos.le (j + 1))
  · have hsum := (summable_ascPoch_ratio_mul_pow (a := r + (m : ℝ)) (b := (m : ℝ))
      (by positivity) (by exact_mod_cast hm) hq_pos.le (by linarith) 1 1).mul_right (1 - p)
    refine hsum.congr fun j ↦ ?_
    rw [pow_succ]
    ring

/-- **Lemma A.2 (ii)**: Second ascending Pochhammer tail bound for `k ≥ 1`. -/
theorem pochhammerTailBound_two {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) :
    ∑' j : ℕ,
        (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch ((k + 1 : ℕ) : ℝ) (j + 1)) *
          (1 - p) ^ (j + 1) ≤
      (Real.rpow p (-r) - 1) / (r * (1 - p)) - 1 := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  refine tsum_le_of_step
    (f := fun m j ↦
      (ascPoch (r + (m : ℝ)) (j + 1) / ascPoch ((m + 1 : ℕ) : ℝ) (j + 1)) * (1 - p) ^ (j + 1))
    ?_ (fun m hm j ↦ ?_) (fun m hm ↦ ?_) k hk
  · have hrq : r * (1 - p) ≠ 0 := by positivity
    have hbase_eq :
        (fun j : ℕ ↦
          (ascPoch (r + ((1 : ℕ) : ℝ)) (j + 1) / ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1)) *
            (1 - p) ^ (j + 1)) =
        (fun j : ℕ ↦
          (1 / (r * (1 - p))) * (Ring.multichoose r (j + 2) * (1 - p) ^ (j + 2))) := by
      funext j
      have hnum : r * ascPoch (r + ((1 : ℕ) : ℝ)) (j + 1) = ascPoch r (j + 2) := by
        rw [Nat.cast_one, ← ascPoch_succ_left]
      have hden : ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1) = ((j + 2).factorial : ℝ) := by
        have h1 : ascPoch (1 : ℝ) (j + 2) = 1 * ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1) := by
          rw [ascPoch_succ_left]
          norm_num
        rw [← one_mul (ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1)), ← h1, ascPoch_one_eq_factorial]
      have hpow : (1 - p) ^ (j + 2) = (1 - p) ^ (j + 1) * (1 - p) := pow_succ (1 - p) (j + 1)
      rw [hden, multichoose_eq_ascPoch_div_factorial, ← hnum, hpow]
      field_simp
    rw [hbase_eq, tsum_mul_left, (hasSum_multichoose_tail_two hp0 hp1).tsum_eq]
    field_simp
    exact le_rfl
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le (j + 1))
    refine ascPoch_step_ratio_le (by positivity) (by positivity) (by positivity)
      (j + 1) fun i _ ↦ ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · have hsum := (summable_ascPoch_ratio_mul_pow (a := r + (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
      (by positivity) (by exact_mod_cast Nat.le_add_left 1 m) hq_pos.le (by linarith) 1 1).mul_right
      (1 - p)
    refine hsum.congr fun j ↦ ?_
    rw [pow_succ]
    ring

/-- **Lemma A.2 (iii)**: Third ascending Pochhammer tail bound for `k ≥ 1`. -/
theorem pochhammerTailBound_three {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) :
    ∑' j : ℕ,
        (ascPoch (r + (k : ℝ) + 1) (j + 1) / ascPoch ((k + 1 : ℕ) : ℝ) (j + 1)) *
          (1 - p) ^ (j + 2) ≤
      (Real.rpow p (-(r + 1)) - 1) / r - (1 - p) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  refine tsum_le_of_step
    (f := fun m j ↦
      (ascPoch (r + (m : ℝ) + 1) (j + 1) / ascPoch ((m + 1 : ℕ) : ℝ) (j + 1)) *
        (1 - p) ^ (j + 2))
    ?_ (fun m hm j ↦ ?_) (fun m hm ↦ ?_) k hk
  · have hr1_ne : r + 1 ≠ 0 := by linarith
    have hbase_eq :
        (fun j : ℕ ↦
          (ascPoch (r + ((1 : ℕ) : ℝ) + 1) (j + 1) / ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1)) *
            (1 - p) ^ (j + 2)) =
        (fun j : ℕ ↦
          (1 / (r + 1)) * (Ring.multichoose (r + 1) (j + 2) * (1 - p) ^ (j + 2))) := by
      funext j
      have hnum : (r + 1) * ascPoch (r + ((1 : ℕ) : ℝ) + 1) (j + 1) = ascPoch (r + 1) (j + 2) := by
        have harg : r + ((1 : ℕ) : ℝ) + 1 = (r + 1) + 1 := by
          push_cast
          ring
        rw [harg, ← ascPoch_succ_left]
      have hden : ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1) = ((j + 2).factorial : ℝ) := by
        have h1 : ascPoch (1 : ℝ) (j + 2) = 1 * ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1) := by
          rw [ascPoch_succ_left]
          norm_num
        rw [← one_mul (ascPoch ((1 + 1 : ℕ) : ℝ) (j + 1)), ← h1, ascPoch_one_eq_factorial]
      rw [hden, multichoose_eq_ascPoch_div_factorial, ← hnum]
      field_simp
    rw [hbase_eq, tsum_mul_left, (hasSum_multichoose_tail_two hp0 hp1).tsum_eq]
    have hrew :
        (1 / (r + 1)) * (Real.rpow p (-(r + 1)) - 1 - (r + 1) * (1 - p)) =
          (Real.rpow p (-(r + 1)) - 1) / (r + 1) - (1 - p) := by
      field_simp
    rw [hrew]
    have hnum_nonneg : 0 ≤ Real.rpow p (-(r + 1)) - 1 := by
      have hp_lt : p ^ (r + 1) < 1 := Real.rpow_lt_one hp0.le hp1 (by linarith)
      have hp_pos : 0 < p ^ (r + 1) := Real.rpow_pos_of_pos hp0 (r + 1)
      rw [rpow_eq_hpow p (-(r + 1)), Real.rpow_neg hp0.le (r + 1)]
      have : 1 < (p ^ (r + 1))⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
      linarith
    have hdiv_le :
        (Real.rpow p (-(r + 1)) - 1) / (r + 1) ≤ (Real.rpow p (-(r + 1)) - 1) / r :=
      div_le_div_of_nonneg_left hnum_nonneg (by linarith) (by linarith)
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le (j + 2))
    refine ascPoch_step_ratio_le (by positivity) (by positivity) (by positivity)
      (j + 1) fun i _ ↦ ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · have hsum := (summable_ascPoch_ratio_mul_pow (a := r + (m : ℝ) + 1) (b := ((m + 1 : ℕ) : ℝ))
      (by positivity) (by exact_mod_cast Nat.le_add_left 1 m) hq_pos.le (by linarith) 1 1).mul_right
      ((1 - p) ^ 2)
    refine hsum.congr fun j ↦ ?_
    rw [pow_add]
    ring

/-- **Lemma A.2 (iv)**: Fourth ascending Pochhammer tail bound for `k ≥ 2`. -/
theorem pochhammerTailBound_four {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 2 ≤ k) :
    ∑' j : ℕ,
        (ascPoch (r + (k : ℝ) + 1) (j + 1) / ascPoch (k : ℝ) (j + 1)) * (1 - p) ^ (j + 1) ≤
      (Real.rpow p (-(r + 2)) - 1) / ((r + 1) * (1 - p)) - 1 := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  refine tsum_le_of_step
    (f := fun m j ↦
      (ascPoch (r + (m : ℝ) + 1) (j + 1) / ascPoch (m : ℝ) (j + 1)) * (1 - p) ^ (j + 1))
    ?_ (fun m hm j ↦ ?_) (fun m hm ↦ ?_) k hk
  · have hr2q : (r + 2) * (1 - p) ≠ 0 := by positivity
    have hbase_eq :
        (fun j : ℕ ↦
          (ascPoch (r + ((2 : ℕ) : ℝ) + 1) (j + 1) / ascPoch ((2 : ℕ) : ℝ) (j + 1)) *
            (1 - p) ^ (j + 1)) =
        (fun j : ℕ ↦
          (1 / ((r + 2) * (1 - p))) * (Ring.multichoose (r + 2) (j + 2) * (1 - p) ^ (j + 2))) := by
      funext j
      have hnum : (r + 2) * ascPoch (r + ((2 : ℕ) : ℝ) + 1) (j + 1) = ascPoch (r + 2) (j + 2) := by
        have harg : r + ((2 : ℕ) : ℝ) + 1 = (r + 2) + 1 := by
          push_cast
          ring
        rw [harg, ← ascPoch_succ_left]
      have hden : ascPoch ((2 : ℕ) : ℝ) (j + 1) = ((j + 2).factorial : ℝ) := by
        have h1 : ascPoch (1 : ℝ) (j + 2) = 1 * ascPoch ((2 : ℕ) : ℝ) (j + 1) := by
          rw [ascPoch_succ_left]
          norm_num
        rw [← one_mul (ascPoch ((2 : ℕ) : ℝ) (j + 1)), ← h1, ascPoch_one_eq_factorial]
      have hpow : (1 - p) ^ (j + 2) = (1 - p) ^ (j + 1) * (1 - p) := pow_succ (1 - p) (j + 1)
      rw [hden, multichoose_eq_ascPoch_div_factorial, ← hnum, hpow]
      field_simp
    rw [hbase_eq, tsum_mul_left, (hasSum_multichoose_tail_two hp0 hp1).tsum_eq]
    have hrew :
        (1 / ((r + 2) * (1 - p))) * (Real.rpow p (-(r + 2)) - 1 - (r + 2) * (1 - p)) =
          (Real.rpow p (-(r + 2)) - 1) / ((r + 2) * (1 - p)) - 1 := by
      field_simp
    rw [hrew]
    have hnum_nonneg : 0 ≤ Real.rpow p (-(r + 2)) - 1 := by
      have hp_lt : p ^ (r + 2) < 1 := Real.rpow_lt_one hp0.le hp1 (by linarith)
      have hp_pos : 0 < p ^ (r + 2) := Real.rpow_pos_of_pos hp0 (r + 2)
      rw [rpow_eq_hpow p (-(r + 2)), Real.rpow_neg hp0.le (r + 2)]
      have : 1 < (p ^ (r + 2))⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
      linarith
    have hdiv_le :
        (Real.rpow p (-(r + 2)) - 1) / ((r + 2) * (1 - p)) ≤
          (Real.rpow p (-(r + 2)) - 1) / ((r + 1) * (1 - p)) :=
      div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by nlinarith)
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le (j + 1))
    have hstep := ascPoch_shift_ratio_le (a := r + 1) (by positivity) (m := m) (by omega) (j + 1)
    have harg1 : r + 1 + ((m + 1 : ℕ) : ℝ) = r + ((m + 1 : ℕ) : ℝ) + 1 := by ring
    have harg2 : r + 1 + (m : ℝ) = r + (m : ℝ) + 1 := by ring
    rwa [harg1, harg2] at hstep
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ m)
    have hsum := (summable_ascPoch_ratio_mul_pow (a := r + (m : ℝ) + 1) (b := (m : ℝ))
      (by positivity) hm1 hq_pos.le (by linarith) 1 1).mul_right (1 - p)
    refine hsum.congr fun j ↦ ?_
    rw [pow_succ]
    ring

/-- **Lemma A.2 (v)**: Fifth ascending Pochhammer tail bound for `k ≥ 2`. -/
theorem pochhammerTailBound_five {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 2 ≤ k) :
    ∑' j : ℕ,
        (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch (k : ℝ) (j + 2)) * (1 - p) ^ (j + 1) ≤
      (Real.rpow p (-r) - 1) / (r * (r + 1) * (1 - p) ^ 2) - 1 / 2 := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  refine tsum_le_of_step
    (f := fun m j ↦
      (ascPoch (r + (m : ℝ)) (j + 1) / ascPoch (m : ℝ) (j + 2)) * (1 - p) ^ (j + 1))
    ?_ (fun m hm j ↦ ?_) (fun m hm ↦ ?_) k hk
  · have hrq2 : r * (r + 1) * (1 - p) ^ 2 ≠ 0 := by positivity
    have hbase_eq :
        (fun j : ℕ ↦
          (ascPoch (r + ((2 : ℕ) : ℝ)) (j + 1) / ascPoch ((2 : ℕ) : ℝ) (j + 2)) *
            (1 - p) ^ (j + 1)) =
        (fun j : ℕ ↦
          (1 / (r * (r + 1) * (1 - p) ^ 2)) *
            (Ring.multichoose r (j + 3) * (1 - p) ^ (j + 3))) := by
      funext j
      have hnum : r * (r + 1) * ascPoch (r + ((2 : ℕ) : ℝ)) (j + 1) = ascPoch r (j + 3) := by
        have h1 : ascPoch r (j + 3) = r * ascPoch (r + 1) (j + 2) := ascPoch_succ_left r (j + 2)
        have h2 : ascPoch (r + 1) (j + 2) = (r + 1) * ascPoch ((r + 1) + 1) (j + 1) :=
          ascPoch_succ_left (r + 1) (j + 1)
        have harg : (r + 1) + 1 = r + ((2 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [h1, h2, harg]
        ring
      have hden : ascPoch ((2 : ℕ) : ℝ) (j + 2) = ((j + 3).factorial : ℝ) := by
        have h1 : ascPoch (1 : ℝ) (j + 3) = 1 * ascPoch ((2 : ℕ) : ℝ) (j + 2) := by
          rw [ascPoch_succ_left]
          norm_num
        rw [← one_mul (ascPoch ((2 : ℕ) : ℝ) (j + 2)), ← h1, ascPoch_one_eq_factorial]
      rw [hden, multichoose_eq_ascPoch_div_factorial, ← hnum]
      have hpow : (1 - p) ^ (j + 3) = (1 - p) ^ (j + 1) * (1 - p) ^ 2 := by
        rw [← pow_add]
      rw [hpow]
      field_simp
    rw [hbase_eq, tsum_mul_left, (hasSum_multichoose_tail_three hp0 hp1).tsum_eq]
    have hrew :
        (1 / (r * (r + 1) * (1 - p) ^ 2)) *
            (Real.rpow p (-r) - 1 - r * (1 - p) - (r * (r + 1) / 2) * (1 - p) ^ 2) =
          (Real.rpow p (-r) - 1) / (r * (r + 1) * (1 - p) ^ 2) -
            1 / ((r + 1) * (1 - p)) - 1 / 2 := by
      have hr_ne : r ≠ 0 := by linarith
      have hr1_ne : r + 1 ≠ 0 := by linarith
      have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
      field_simp
    rw [hrew]
    have hsub_pos : 0 < 1 / ((r + 1) * (1 - p)) := by positivity
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le (j + 1))
    rw [ascPoch_succ_right ((m + 1 : ℕ) : ℝ) (j + 1), ascPoch_succ_right (m : ℝ) (j + 1),
      div_mul_eq_div_div, div_mul_eq_div_div,
      div_eq_mul_one_div _ (((m + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)),
      div_eq_mul_one_div _ ((m : ℝ) + ((j + 1 : ℕ) : ℝ))]
    have hlast :
        1 / (((m + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) ≤
          1 / ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
      refine one_div_le_one_div_of_le ?_ ?_
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
      · push_cast
        linarith
    exact mul_le_mul (ascPoch_shift_ratio_le (by positivity) (m := m) (by omega) (j + 1)) hlast
      (by positivity) (div_nonneg (ascPoch_pos (by positivity) (j + 1)).le
        (ascPoch_pos (by exact_mod_cast (by omega : 0 < m)) (j + 1)).le)
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ m)
    have hsum := (summable_ascPoch_ratio_mul_pow (a := r + (m : ℝ)) (b := (m : ℝ))
      (by positivity) hm1 hq_pos.le (by linarith) 1 2).mul_right (1 - p)
    refine hsum.congr fun j ↦ ?_
    rw [pow_succ]
    ring

end Papers.arxiv_2105_07191
end
