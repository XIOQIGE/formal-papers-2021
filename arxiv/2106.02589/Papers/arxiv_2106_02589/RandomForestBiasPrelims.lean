module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.GeneratingFunction

/-!
# Preliminaries for Centered Random Forest Bias (`arXiv:2106.02589`)

Foundational bounds and measure-theoretic identities for Section 2.4 and Appendices A.6--A.8 of
`arXiv:2106.02589`:

* Binomial inverse second moment bounds (`integral_inv_one_add_sq_binomial_le_two`,
  `integral_inv_one_add_sq_binomial_le_sharp`), Cauchy--Schwarz product bound
  (`integral_inv_one_add_mul_cauchy_schwarz`), and counterexamples to the paper's factor-1 claim
  (`paper_binomial_inv_sq_counterexample`).
* Dyadic split variance identities (`integral_two_pow_neg_two_mul_binomial_eq`,
  `integral_two_pow_neg_two_mul_binomial_le`, `tendsto_rpow_logb_one_sub_three_quarters_zero`).
* Remark 4 dyadic box measure identity (`remark4_dyadicBox_lebesgueMeasure`) and exponent
  counterexample (`remark4_exponent_counterexample`).
* Uniform cell expectations, absolute-distance bounds, variance identity, sparse Gaussian `L^2`
  identities, split-count binomial laws, and i.i.d. cluster-mixture data measures.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Binomial Inverse Second Moment and Dyadic Variance Bounds -/

section BinomialInverseMoments

private lemma choose_div_add_one_mul_add_two (m k : ℕ) :
    ((m.choose k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (((m + 2).choose (k + 2) : ℝ)) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have h1 := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq m k)
  have h2 := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (m + 1) (k + 1))
  push_cast at h1 h2
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  nlinarith

private lemma choose_div_add_one_mul_add_two_mul_add_three (m k : ℕ) :
    ((m.choose k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
      (((m + 3).choose (k + 3) : ℝ)) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
  have h1 := choose_div_add_one_mul_add_two m k
  have h3 := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (m + 2) (k + 2))
  push_cast at h3
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  calc
    (m.choose k : ℝ) / ((↑k + 1) * (↑k + 2) * (↑k + 3))
        = ((m.choose k : ℝ) / ((↑k + 1) * (↑k + 2))) / (↑k + 3) := by rw [div_div]
    _ = (((m + 2).choose (k + 2) : ℝ) / ((↑m + 1) * (↑m + 2))) / (↑k + 3) := by rw [h1]
    _ = ((m + 2).choose (k + 2) : ℝ) * ((↑k + 3))⁻¹ / ((↑m + 1) * (↑m + 2)) := by ring
    _ = (((m + 3).choose (k + 3) : ℝ) / (↑m + 3)) / ((↑m + 1) * (↑m + 2)) := by
          congr 1
          field_simp
          linarith
    _ = ((m + 3).choose (k + 3) : ℝ) / ((↑m + 1) * (↑m + 2) * (↑m + 3)) := by
          field_simp [hm1, hm2, hm3]

private lemma binomial_shifted_sum_le_one (m s : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic m,
        ((m + s).choose (k + s) : ℝ) * (p : ℝ) ^ (k + s) * (1 - (p : ℝ)) ^ (m - k) ≤ 1 := by
  have hterm_nonneg : ∀ j ∈ Finset.range (m + s + 1),
      (0 : ℝ) ≤ ((m + s).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + s - j) := by
    intro j _
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  have hsub :
      ∑ k ∈ Finset.Iic m,
          ((m + s).choose (k + s) : ℝ) * (p : ℝ) ^ (k + s) * (1 - (p : ℝ)) ^ (m - k) =
        ∑ j ∈ (Finset.Iic m).image (· + s),
          ((m + s).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + s - j) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : m + s - (k + s) = m - k := by omega
    rw [hpow]
  have him_sub : (Finset.Iic m).image (· + s) ⊆ Finset.range (m + s + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_Iic] at hk
    rw [Finset.mem_range]
    omega
  calc
    ∑ k ∈ Finset.Iic m,
        ((m + s).choose (k + s) : ℝ) * (p : ℝ) ^ (k + s) * (1 - (p : ℝ)) ^ (m - k)
        = ∑ j ∈ (Finset.Iic m).image (· + s),
            ((m + s).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + s - j) := hsub
    _ ≤ ∑ j ∈ Finset.range (m + s + 1),
          ((m + s).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + s - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg him_sub fun j hj _ ↦ hterm_nonneg j hj
    _ = ((p : ℝ) + (1 - (p : ℝ))) ^ (m + s) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = 1 := by ring_nf

private lemma sum_binomial_inv_add_one_add_two_le (m : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) ≤
      1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) := by
  have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
  have hrewrite :
      ∑ k ∈ Finset.Iic m,
          (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
            ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) =
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ *
          ∑ k ∈ Finset.Iic m,
            ((m + 2).choose (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (m - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := choose_div_add_one_mul_add_two m k
    calc
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (((k : ℝ) + 1) * (k + 2))⁻¹
          = ((m.choose k : ℝ) / ((k + 1) * (k + 2))) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by
            ring
      _ = (((m + 2).choose (k + 2) : ℝ) / ((m + 1) * (m + 2))) *
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by rw [hc]
      _ = (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ *
            (((m + 2).choose (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (m - k)) := by
            rw [pow_add]
            field_simp [hp_ne]
  rw [hrewrite, one_div]
  have hpos : 0 ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ := by positivity
  calc
    (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.Iic m,
          ((m + 2).choose (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (m - k)
        ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (binomial_shifted_sum_le_one m 2 p) hpos
    _ = (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)⁻¹ := mul_one _

private lemma sum_binomial_inv_add_one_add_two_add_three_le (m : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹) ≤
      1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3) := by
  have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
  have hrewrite :
      ∑ k ∈ Finset.Iic m,
          (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
            ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹) =
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ *
          ∑ k ∈ Finset.Iic m,
            ((m + 3).choose (k + 3) : ℝ) * (p : ℝ) ^ (k + 3) * (1 - (p : ℝ)) ^ (m - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := choose_div_add_one_mul_add_two_mul_add_three m k
    calc
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          (((k : ℝ) + 1) * (k + 2) * (k + 3))⁻¹
          = ((m.choose k : ℝ) / ((k + 1) * (k + 2) * (k + 3))) *
              (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by ring
      _ = (((m + 3).choose (k + 3) : ℝ) / ((m + 1) * (m + 2) * (m + 3))) *
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by rw [hc]
      _ = (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ *
            (((m + 3).choose (k + 3) : ℝ) * (p : ℝ) ^ (k + 3) * (1 - (p : ℝ)) ^ (m - k)) := by
            rw [pow_add]
            field_simp [hp_ne]
  rw [hrewrite, one_div]
  have hpos : 0 ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ := by
    positivity
  calc
    (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ *
        ∑ k ∈ Finset.Iic m,
          ((m + 3).choose (k + 3) : ℝ) * (p : ℝ) ^ (k + 3) * (1 - (p : ℝ)) ^ (m - k)
        ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (binomial_shifted_sum_le_one m 3 p) hpos
    _ = (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)⁻¹ := mul_one _

/-- Factor-2 binomial inverse second moment bound: for `Z ∼ Bin(m, p)` with `p > 0`,
`E[(1 + Z)⁻²] ≤ 2 / ((m + 1) * (m + 2) * p²)`. -/
theorem integral_inv_one_add_sq_binomial_le_two (m : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(m, p) ≤
      2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) := by
  rw [integral_binomial]
  simp only [smul_eq_mul]
  have hpt : ∀ k ∈ Finset.Iic m,
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹ ≤
        2 * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) := fun k _ ↦ by
    have hcoeff : 0 ≤ (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) :=
      binomial_nonneg
    have hinv : ((1 + (k : ℝ)) ^ 2)⁻¹ ≤ 2 * ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [← one_div ((1 + (k : ℝ)) ^ 2), ← one_div (((k : ℝ) + 1) * ((k : ℝ) + 2)),
        mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹
          ≤ (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              (2 * ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) :=
            mul_le_mul_of_nonneg_left hinv hcoeff
      _ = 2 * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
            ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) := by ring
  calc
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Iic m,
            2 * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) := Finset.sum_le_sum hpt
    _ = 2 * ∑ k ∈ Finset.Iic m,
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ 2 * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_binomial_inv_add_one_add_two_le m hp) zero_le_two
    _ = 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) := by ring

/-- Sharp binomial inverse second moment bound: for `Z ∼ Bin(m, p)` with `p > 0`,
`E[(1 + Z)⁻²] ≤ (1 + 3 / ((m + 3) * p)) / ((m + 1) * (m + 2) * p²)`, yielding the `[1 + o(1)]`
factor whenever `m * p → ∞`. -/
theorem integral_inv_one_add_sq_binomial_le_sharp (m : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(m, p) ≤
      (1 + 3 / (((m : ℝ) + 3) * (p : ℝ))) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) := by
  rw [integral_binomial]
  simp only [smul_eq_mul]
  have hpt : ∀ k ∈ Finset.Iic m,
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹ ≤
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) +
        3 * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹)) := fun k _ ↦ by
    have hcoeff : 0 ≤ (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) :=
      binomial_nonneg
    have hinv : ((1 + (k : ℝ)) ^ 2)⁻¹ ≤
        (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ +
          3 * ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have heq1 : ((1 + (k : ℝ)) ^ 2)⁻¹ =
          (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ +
            (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2))⁻¹ := by
        field_simp
        ring
      have hsub : (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2))⁻¹ ≤
          3 * ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹) := by
        rw [← one_div (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)),
          ← one_div (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)),
          mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    calc
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹
          ≤ (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ +
                3 * ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹)) :=
            mul_le_mul_of_nonneg_left hinv hcoeff
      _ = _ := by ring
  have h1 := sum_binomial_inv_add_one_add_two_le m hp
  have h2 := sum_binomial_inv_add_one_add_two_add_three_le m hp
  have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
  have hm_ne : ((m : ℝ) + 3) ≠ 0 := by positivity
  calc
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * ((1 + (k : ℝ)) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Iic m,
            ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) +
            3 * ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹))) :=
          Finset.sum_le_sum hpt
    _ = (∑ k ∈ Finset.Iic m,
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) +
          3 * (∑ k ∈ Finset.Iic m,
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
              ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) +
          3 * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (p : ℝ) ^ 3)) := by
          gcongr
    _ = (1 + 3 / (((m : ℝ) + 3) * (p : ℝ))) /
          (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p : ℝ) ^ 2) := by
          field_simp [hp_ne, hm_ne]

private lemma integral_mul_le_zero_of_integral_sq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u v : Ω → ℝ} (hu2 : Integrable (fun ω ↦ u ω ^ 2) P)
    (hv2 : Integrable (fun ω ↦ v ω ^ 2) P) (huv : Integrable (fun ω ↦ u ω * v ω) P)
    (h0 : ∫ ω, u ω ^ 2 ∂P = 0) :
    ∫ ω, u ω * v ω ∂P ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set t : ℝ := ((∫ ω, v ω ^ 2 ∂P) + 1) / (2 * ∫ ω, u ω * v ω ∂P)
  have hfun : (fun ω ↦ (t * u ω - v ω) ^ 2) =
      fun ω ↦ t ^ 2 * u ω ^ 2 + (v ω ^ 2 - 2 * t * (u ω * v ω)) := by
    ext ω; ring
  have hnonneg : 0 ≤ ∫ ω, (t * u ω - v ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hint_sub : Integrable (fun ω ↦ v ω ^ 2 - 2 * t * (u ω * v ω)) P :=
    hv2.sub (huv.const_mul (2 * t))
  rw [hfun, integral_add (hu2.const_mul (t ^ 2)) hint_sub,
    integral_const_mul, h0, mul_zero, zero_add,
    integral_sub hv2 (huv.const_mul (2 * t)), integral_const_mul] at hnonneg
  have hmul : 2 * t * ∫ ω, u ω * v ω ∂P = (∫ ω, v ω ^ 2 ∂P) + 1 := by
    dsimp only [t]
    have hne : ∫ ω, u ω * v ω ∂P ≠ 0 := hpos.ne'
    field_simp [hne]
  linarith

lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have hA_nonneg : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  by_cases hA : ∫ ω, f ω ^ 2 ∂P = 0
  · rw [hA, Real.sqrt_zero, zero_mul]
    exact integral_mul_le_zero_of_integral_sq_zero hf2 hg2 hfg hA
  · by_cases hB : ∫ ω, g ω ^ 2 ∂P = 0
    · rw [hB, Real.sqrt_zero, mul_zero]
      have hfg' : Integrable (fun ω ↦ g ω * f ω) P := by simpa [mul_comm] using hfg
      simpa [mul_comm] using integral_mul_le_zero_of_integral_sq_zero hg2 hf2 hfg' hB
    · have hA_pos : 0 < ∫ ω, f ω ^ 2 ∂P := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
      have hB_pos : 0 < ∫ ω, g ω ^ 2 ∂P := lt_of_le_of_ne hB_nonneg (Ne.symm hB)
      set A : ℝ := √(∫ ω, f ω ^ 2 ∂P)
      set B : ℝ := √(∫ ω, g ω ^ 2 ∂P)
      have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂P := Real.sq_sqrt hA_nonneg
      have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂P := Real.sq_sqrt hB_nonneg
      have hA_sqrt_pos : 0 < A := Real.sqrt_pos.mpr hA_pos
      have hB_sqrt_pos : 0 < B := Real.sqrt_pos.mpr hB_pos
      have hfun : (fun ω ↦ ((B / A) * f ω - g ω) ^ 2) =
          fun ω ↦ (B / A) ^ 2 * f ω ^ 2 + (g ω ^ 2 - 2 * (B / A) * (f ω * g ω)) := by
        ext ω; ring
      have ht : 0 ≤ ∫ ω, ((B / A) * f ω - g ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hint_sub : Integrable (fun ω ↦ g ω ^ 2 - 2 * (B / A) * (f ω * g ω)) P :=
        hg2.sub (hfg.const_mul _)
      rw [hfun, integral_add (hf2.const_mul _) hint_sub,
        integral_const_mul, integral_sub hg2 (hfg.const_mul _), integral_const_mul,
        ← hA_sq, ← hB_sq] at ht
      have hcalc : (B / A) ^ 2 * A ^ 2 + (B ^ 2 - 2 * (B / A) * ∫ ω, f ω * g ω ∂P) =
          2 * B ^ 2 - 2 * (B / A) * ∫ ω, f ω * g ω ∂P := by
        field_simp [hA_sqrt_pos.ne']
        ring
      rw [hcalc] at ht
      have hle : (B / A) * ∫ ω, f ω * g ω ∂P ≤ B ^ 2 := by linarith
      have h1 : B * ∫ ω, f ω * g ω ∂P ≤ A * B ^ 2 := by
        have := mul_le_mul_of_nonneg_left hle hA_sqrt_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hA_sqrt_pos.ne'] at this
      have h2 : B * ∫ ω, f ω * g ω ∂P ≤ B * (A * B) := by linarith
      exact (mul_le_mul_iff_right₀ hB_sqrt_pos).mp h2

/-- Cauchy--Schwarz bound for products of inverse binomial counts: if `Z₁ ∼ Bin(m, p₁)` and
`Z₂ ∼ Bin(m, p₂)` on `(Ω, P)` with `0 < pmin ≤ p₁, p₂`, then
`E[((1 + Z₁) * (1 + Z₂))⁻¹] ≤ (1 + 3 / ((m + 3) * pmin)) / ((m + 1) * (m + 2) * p₁ * p₂)`. -/
theorem integral_inv_one_add_mul_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {p₁ p₂ : unitInterval} {pmin : ℝ}
    (hpmin_pos : 0 < pmin) (hpmin₁ : pmin ≤ (p₁ : ℝ)) (hpmin₂ : pmin ≤ (p₂ : ℝ))
    {Z₁ Z₂ : Ω → ℕ} (hZ₁ : HasLaw Z₁ Bin(m, p₁) P) (hZ₂ : HasLaw Z₂ Bin(m, p₂) P) :
    ∫ ω, ((1 + (Z₁ ω : ℝ)) * (1 + (Z₂ ω : ℝ)))⁻¹ ∂P ≤
      (1 + 3 / (((m : ℝ) + 3) * pmin)) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₁ : ℝ) * (p₂ : ℝ)) := by
  let f : Ω → ℝ := fun ω ↦ (1 + (Z₁ ω : ℝ))⁻¹
  let g : Ω → ℝ := fun ω ↦ (1 + (Z₂ ω : ℝ))⁻¹
  have hf_meas : AEStronglyMeasurable f P :=
    ((Measurable.of_discrete (f := fun z : ℕ ↦ (1 + (z : ℝ))⁻¹)).comp_aemeasurable
      hZ₁.aemeasurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g P :=
    ((Measurable.of_discrete (f := fun z : ℕ ↦ (1 + (z : ℝ))⁻¹)).comp_aemeasurable
      hZ₂.aemeasurable).aestronglyMeasurable
  have hf_bound : ∀ ω, ‖f ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Z₁ ω)])
  have hg_bound : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Z₂ ω)])
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P :=
    Integrable.of_bound (hf_meas.pow 2) 1 (ae_of_all _ fun ω ↦ by
      have h1 := hf_bound ω
      rw [Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (f ω)])
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    Integrable.of_bound (hg_meas.pow 2) 1 (ae_of_all _ fun ω ↦ by
      have h2 := hg_bound ω
      rw [Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (g ω)])
  have hfg : Integrable (fun ω ↦ f ω * g ω) P :=
    Integrable.of_bound (hf_meas.mul hg_meas) 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hf_bound ω
      have h2 := hg_bound ω
      rw [Real.norm_eq_abs] at h1 h2
      nlinarith [abs_nonneg (f ω), abs_nonneg (g ω)])
  have hcs := integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg
  have hmul_eq : (fun ω ↦ ((1 + (Z₁ ω : ℝ)) * (1 + (Z₂ ω : ℝ)))⁻¹) = fun ω ↦ f ω * g ω := by
    ext ω; dsimp only [f, g]; rw [mul_inv]
  have hZ1_int : ∫ ω, f ω ^ 2 ∂P = ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(m, p₁) := by
    have hlaw : (fun ω ↦ f ω ^ 2) = (fun z : ℕ ↦ ((1 + (z : ℝ)) ^ 2)⁻¹) ∘ Z₁ := by
      ext ω; dsimp only [f, Function.comp_apply]; rw [inv_pow]
    rw [hlaw, ← hZ₁.integral_comp Measurable.of_discrete.aestronglyMeasurable]
  have hZ2_int : ∫ ω, g ω ^ 2 ∂P = ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(m, p₂) := by
    have hlaw : (fun ω ↦ g ω ^ 2) = (fun z : ℕ ↦ ((1 + (z : ℝ)) ^ 2)⁻¹) ∘ Z₂ := by
      ext ω; dsimp only [g, Function.comp_apply]; rw [inv_pow]
    rw [hlaw, ← hZ₂.integral_comp Measurable.of_discrete.aestronglyMeasurable]
  have hp₁ : 0 < (p₁ : ℝ) := hpmin_pos.trans_le hpmin₁
  have hp₂ : 0 < (p₂ : ℝ) := hpmin_pos.trans_le hpmin₂
  have hb₁ := integral_inv_one_add_sq_binomial_le_sharp m hp₁
  have hb₂ := integral_inv_one_add_sq_binomial_le_sharp m hp₂
  set c : ℝ := 1 + 3 / (((m : ℝ) + 3) * pmin)
  have hc_pos : 0 < c := by positivity
  have h₁_le : ∫ ω, f ω ^ 2 ∂P ≤ c / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₁ : ℝ) ^ 2) := by
    rw [hZ1_int]
    refine hb₁.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    dsimp only [c]
    gcongr
  have h₂_le : ∫ ω, g ω ^ 2 ∂P ≤ c / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₂ : ℝ) ^ 2) := by
    rw [hZ2_int]
    refine hb₂.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    dsimp only [c]
    gcongr
  have hsqrt1 : √(∫ ω, f ω ^ 2 ∂P) ≤ √c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₁ : ℝ)) := by
    calc
      √(∫ ω, f ω ^ 2 ∂P) ≤ √(c / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₁ : ℝ) ^ 2)) :=
        Real.sqrt_le_sqrt h₁_le
      _ = √c / √(((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₁ : ℝ) ^ 2) :=
        Real.sqrt_div hc_pos.le _
      _ = √c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₁ : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp₁.le]
  have hsqrt2 : √(∫ ω, g ω ^ 2 ∂P) ≤ √c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₂ : ℝ)) := by
    calc
      √(∫ ω, g ω ^ 2 ∂P) ≤ √(c / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₂ : ℝ) ^ 2)) :=
        Real.sqrt_le_sqrt h₂_le
      _ = √c / √(((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₂ : ℝ) ^ 2) :=
        Real.sqrt_div hc_pos.le _
      _ = √c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₂ : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp₂.le]
  rw [hmul_eq]
  calc
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := hcs
    _ ≤ (√c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₁ : ℝ))) *
          (√c / (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₂ : ℝ))) :=
        mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)
    _ = c / (((m : ℝ) + 1) * ((m : ℝ) + 2) * (p₁ : ℝ) * (p₂ : ℝ)) := by
        have hm12 : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hc_pos.le]
        congr 1
        calc
          √(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₁ : ℝ) *
              (√(((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₂ : ℝ))
              = (√(((m : ℝ) + 1) * ((m : ℝ) + 2))) ^ 2 * (p₁ : ℝ) * (p₂ : ℝ) := by ring
          _ = (((m : ℝ) + 1) * ((m : ℝ) + 2)) * (p₁ : ℝ) * (p₂ : ℝ) := by
              rw [Real.sq_sqrt hm12.le]

/-- Counterexample refuting the factor-1 binomial inverse second moment inequality in
`main.tex` line 960 (`E[(1 + Z)⁻²] ≤ 1 / ((m + 1)(m + 2)p²)`): both `(m = 1, p = 1)`
(`1/4 > 1/6`) and interior `(m = 2, p = 3/4)` (`7/32 > 4/27`) violate it. -/
theorem paper_binomial_inv_sq_counterexample :
    (∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(1, (1 : unitInterval)) = 1 / 4 ∧
      (1 : ℝ) / ((1 + 1) * (1 + 2) * ((1 : unitInterval) : ℝ) ^ 2) = 1 / 6 ∧
      (1 / 6 : ℝ) < 1 / 4) ∧
    (let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
     ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹ ∂Bin(2, p) = 7 / 32 ∧
      (1 : ℝ) / ((2 + 1) * (2 + 2) * (p : ℝ) ^ 2) = 4 / 27 ∧
      (4 / 27 : ℝ) < 7 / 32) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, ?_⟩
  · rw [integral_binomial]
    have hIic1 : Finset.Iic 1 = {0, 1} := by decide
    rw [hIic1]
    norm_num [Nat.choose]
  · norm_num
  · dsimp only
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [integral_binomial]
    have hIic : Finset.Iic 2 = {0, 1, 2} := by decide
    rw [hIic]
    norm_num [Nat.choose]

/-- Exact dyadic split variance identity: for `K ∼ Bin(L, q)`,
`E[2^(-2K)] = (1 - 3q/4)^L`. -/
theorem integral_two_pow_neg_two_mul_binomial_eq (L : ℕ) (q : unitInterval) :
    ∫ k : ℕ, (2 : ℝ) ^ (-(2 * (k : ℤ))) ∂Bin(L, q) = (1 - 3 * (q : ℝ) / 4) ^ L := by
  have hfun : (fun k : ℕ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ)))) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
    ext k
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      ← one_div, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← one_div_pow]
  rw [hfun]
  have hpgf := TauCeti.Probability.pgf_binomial L q (1 / 4 : ℝ)
  rw [TauCeti.Probability.pgf_def] at hpgf
  simp only [id_eq] at hpgf
  rw [hpgf]
  congr 1
  ring

/-- Upper bound for the dyadic split variance when `k_n > 1`, `0 < p_n ≤ q`, and
`L = treeDepth k_n`: `E[2^(-2K)] ≤ k_n ^ (logb 2 (1 - 3 * p_n / 4))`. -/
theorem integral_two_pow_neg_two_mul_binomial_le {k_n p_n : ℝ} (hk : 1 < k_n)
    (hp : 0 < p_n) {q : unitInterval} (hpq : p_n ≤ (q : ℝ)) :
    ∫ k : ℕ, (2 : ℝ) ^ (-(2 * (k : ℤ))) ∂Bin(treeDepth k_n, q) ≤
      k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
  rw [integral_two_pow_neg_two_mul_binomial_eq]
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hp1 : p_n ≤ 1 := hpq.trans hq1
  have hbase_q : 0 < 1 - 3 * (q : ℝ) / 4 := by linarith
  have hbase_p : 0 < 1 - 3 * p_n / 4 := by linarith
  have hbase_p_lt : 1 - 3 * p_n / 4 < 1 := by linarith
  have hpow1 : (1 - 3 * (q : ℝ) / 4) ^ treeDepth k_n ≤
      (1 - 3 * p_n / 4) ^ treeDepth k_n := by
    exact pow_le_pow_left₀ hbase_q.le (by linarith) _
  have hk_pos : 0 < k_n := zero_lt_one.trans hk
  have hlog_le : Real.logb 2 k_n ≤ (treeDepth k_n : ℝ) := by
    rw [treeDepth_def]
    exact Nat.le_ceil _
  have hpow2 : (1 - 3 * p_n / 4) ^ treeDepth k_n ≤
      (1 - 3 * p_n / 4) ^ Real.logb 2 k_n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_p hbase_p_lt.le hlog_le
  have hrpow_eq : (1 - 3 * p_n / 4) ^ Real.logb 2 k_n =
      k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
    rw [Real.rpow_def_of_pos hbase_p, Real.rpow_def_of_pos hk_pos, Real.logb, Real.logb]
    congr 1
    ring
  exact hpow1.trans (hpow2.trans_eq hrpow_eq)

/-- Under `p_n * log k_n → ∞` (with `k_n > 1` and `0 < p_n ≤ 1`), the rate factor
`k_n ^ logb 2 (1 - 3 * p_n / 4)` converges to `0`. -/
theorem tendsto_rpow_logb_one_sub_three_quarters_zero {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (_hp_pos : ∀ n, 0 < p_n n) (hp_le : ∀ n, p_n n ≤ 1)
    (hlim : Tendsto (fun n ↦ p_n n * Real.log (k_n n)) atTop atTop) :
    Tendsto (fun n ↦ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < 3 / (4 * Real.log 2) := by positivity
  have hpos_mul : Tendsto (fun n ↦ (3 / (4 * Real.log 2)) * (p_n n * Real.log (k_n n)))
      atTop atTop :=
    hlim.const_mul_atTop hc
  have hexp : Tendsto (fun n ↦ -(3 / (4 * Real.log 2)) * (p_n n * Real.log (k_n n)))
      atTop atBot :=
    (Filter.tendsto_neg_atBot_iff.mpr hpos_mul).congr fun n ↦ by ring
  have hlog_le : ∀ n,
      Real.log (k_n n) * Real.logb 2 (1 - 3 * p_n n / 4) ≤
        -(3 / (4 * Real.log 2)) * (p_n n * Real.log (k_n n)) := fun n ↦ by
    have hbase : 0 < 1 - 3 * p_n n / 4 := by linarith [hp_le n]
    have hlog_neg : Real.log (1 - 3 * p_n n / 4) ≤ -(3 * p_n n / 4) := by
      have h := Real.log_le_sub_one_of_pos hbase
      linarith
    have hklog : 0 ≤ Real.log (k_n n) := (Real.log_pos (hk n)).le
    rw [Real.logb]
    calc
      Real.log (k_n n) * (Real.log (1 - 3 * p_n n / 4) / Real.log 2)
          = (Real.log (k_n n) / Real.log 2) * Real.log (1 - 3 * p_n n / 4) := by ring
      _ ≤ (Real.log (k_n n) / Real.log 2) * (-(3 * p_n n / 4)) :=
          mul_le_mul_of_nonneg_left hlog_neg (div_nonneg hklog hlog2.le)
      _ = -(3 / (4 * Real.log 2)) * (p_n n * Real.log (k_n n)) := by ring
  have hmain : Tendsto (fun n ↦ Real.exp (Real.log (k_n n) * Real.logb 2 (1 - 3 * p_n n / 4)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_mono hlog_le hexp)
  refine hmain.congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans (hk n))]

end BinomialInverseMoments

/-! ### Section 2: Remark 4, Dyadic Cell Geometry, and Uniform Cell Bounds -/

section Remark4AndCellGeometry

/-- Side length of a Remark 4 dyadic cell on an interval of width `1/2`:
`dyadicRightEndpoint a (1/2) K u - dyadicLeftEndpoint a (1/2) K u = 2^(-K - 1)`. -/
theorem remark4_dyadicCell_sideLength (a : ℝ) (K : ℕ) (u : ℝ) :
    dyadicRightEndpoint a (1 / 2) K u - dyadicLeftEndpoint a (1 / 2) K u =
      (2 : ℝ) ^ (-(K : ℤ) - 1) := by
  rw [dyadicRightEndpoint_sub_left, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm (-1 : ℤ) (-(K : ℤ)), sub_eq_add_neg]

/-- **Remark 4 (`main.tex:878--897`)**: a box with side lengths `2^(-K_j - 1)` and
`∑_{j ∈ S} K_j = L` has Lebesgue measure `2^(-L - |S|)`. -/
theorem remark4_dyadicBox_lebesgueMeasure {p : ℕ} (S : Finset (Fin p)) (L : ℕ)
    (a b : Fin p → ℝ) (K : Fin p → ℕ)
    (hside : ∀ j ∈ S, b j - a j = (2 : ℝ) ^ (-(K j : ℤ) - 1))
    (hsum : ∑ j ∈ S, K j = L) :
    ∏ j ∈ S, (b j - a j) = (2 : ℝ) ^ (-(L : ℤ) - (S.card : ℤ)) := by
  have hprod : ∏ j ∈ S, (2 : ℝ) ^ (-(K j : ℤ) - 1) =
      (2 : ℝ) ^ (∑ j ∈ S, (-(K j : ℤ) - 1)) := by
    clear hside hsum
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    ∏ j ∈ S, (b j - a j)
        = ∏ j ∈ S, (2 : ℝ) ^ (-(K j : ℤ) - 1) := Finset.prod_congr rfl hside
    _ = (2 : ℝ) ^ (∑ j ∈ S, (-(K j : ℤ) - 1)) := hprod
    _ = (2 : ℝ) ^ (-(L : ℤ) - (S.card : ℤ)) := by
        congr 1
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_neg_one]
        have hsumZ : ∑ j ∈ S, (K j : ℤ) = (L : ℤ) := by exact_mod_cast hsum
        rw [Finset.sum_neg_distrib, hsumZ]

/-- Counterexample refuting `main.tex` line 894 (`2^(-⌈log₂ k_n⌉ - 1)`): at `S.card = 2`, `L = 1`,
the box measure is `2^(-3) = 1/8 ≠ 1/4 = 2^(-1 - 1)`. -/
theorem remark4_exponent_counterexample :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let K : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun j ↦ (2 : ℝ) ^ (-(K j : ℤ) - 1)
    ∑ j : Fin 2, K j = 1 ∧
      (∀ j : Fin 2, b j - a j = (2 : ℝ) ^ (-(K j : ℤ) - 1)) ∧
      ∏ j : Fin 2, (b j - a j) = (2 : ℝ) ^ (-(1 : ℤ) - (2 : ℤ)) ∧
      ∏ j : Fin 2, (b j - a j) = 1 / 8 ∧
      (1 / 8 : ℝ) ≠ (2 : ℝ) ^ (-(1 : ℤ) - 1) := by
  dsimp only
  refine ⟨by decide, fun j ↦ by simp, ?_, ?_, by norm_num⟩
  · have h := remark4_dyadicBox_lebesgueMeasure (Finset.univ : Finset (Fin 2)) 1
      (fun _ ↦ 0) (fun j ↦ (2 : ℝ) ^ (-(if j = 0 then (1 : ℤ) else 0) - 1))
      (fun j ↦ if j = 0 then 1 else 0) (fun j _ ↦ by
        split_ifs <;> simp) (by decide)
    simpa using h
  · simp [Fin.prod_univ_two]
    norm_num

lemma dyadicLeftEndpoint_ge {a ω : ℝ} (hω : 0 ≤ ω) (K : ℕ) (u : ℝ) :
    a ≤ dyadicLeftEndpoint a ω K u := by
  rw [dyadicLeftEndpoint_def]
  have hnonneg : 0 ≤ ω * ((dyadicIndex K u : ℝ) / (2 : ℝ) ^ K) := by positivity
  linarith

lemma dyadicRightEndpoint_le {a ω : ℝ} (hω : 0 ≤ ω) (K : ℕ) (u : ℝ) :
    dyadicRightEndpoint a ω K u ≤ a + ω := by
  rw [dyadicRightEndpoint_def]
  have hlt : dyadicIndex K u < 2 ^ K := dyadicIndex_lt K u
  have hle : (dyadicIndex K u : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hlt
  have hdiv : ((dyadicIndex K u : ℝ) + 1) / (2 : ℝ) ^ K ≤ 1 :=
    (div_le_one (by positivity)).mpr hle
  nlinarith

lemma dyadicLeftEndpoint_lt_right {a ω : ℝ} (hω : 0 < ω) (K : ℕ) (u : ℝ) :
    dyadicLeftEndpoint a ω K u < dyadicRightEndpoint a ω K u := by
  have hdiff : dyadicRightEndpoint a ω K u - dyadicLeftEndpoint a ω K u =
      ω * (2 : ℝ) ^ (-(K : ℤ)) := dyadicRightEndpoint_sub_left a ω K u
  have hpos : 0 < ω * (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  linarith

lemma mem_Icc_dyadicEndpoints_of_mem_Icc {a ω : ℝ} (hω : 0 < ω) (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a (a + ω)) :
    x ∈ Set.Icc (dyadicLeftEndpoint a ω K ((x - a) / ω))
      (dyadicRightEndpoint a ω K ((x - a) / ω)) := by
  set u : ℝ := (x - a) / ω
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) hω.le
  have hu1 : u ≤ 1 := (div_le_one hω).mpr (by linarith [hx.2])
  have hx_eq : x = a + ω * u := by
    dsimp only [u]; field_simp [hω.ne']; ring
  rw [dyadicLeftEndpoint_def, dyadicRightEndpoint_def]
  rcases eq_or_lt_of_le hu1 with hu_eq | hu_lt
  · rw [hu_eq]
    rw [hu_eq] at hx_eq
    have hidx : dyadicIndex K 1 = 2 ^ K - 1 := by
      rw [dyadicIndex_def, one_mul, show (2 : ℝ) ^ K = ((2 ^ K : ℕ) : ℝ) by norm_cast,
        Nat.floor_natCast]
      exact min_eq_left (Nat.sub_le _ _)
    rw [hidx]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ one_le_two
    have hcast : (((2 ^ K - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ K - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hdiv_le : ((2 : ℝ) ^ K - 1) / (2 : ℝ) ^ K ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hdiv_eq : (((2 : ℝ) ^ K - 1) + 1) / (2 : ℝ) ^ K = 1 := by
      field_simp; ring
    rw [hdiv_eq]
    refine ⟨?_, ?_⟩
    · nlinarith [hx_eq]
    · linarith [hx_eq]
  · have hu2 : u * (2 : ℝ) ^ K < (2 : ℝ) ^ K := (mul_lt_iff_lt_one_left (by positivity)).mpr hu_lt
    have hfl_lt : Nat.floor (u * (2 : ℝ) ^ K) < 2 ^ K := by
      exact (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hu2)
    have hidx : dyadicIndex K u = Nat.floor (u * (2 : ℝ) ^ K) := by
      rw [dyadicIndex_def]
      exact min_eq_right (Nat.le_pred_of_lt hfl_lt)
    rw [hidx]
    have hfl_le : (Nat.floor (u * (2 : ℝ) ^ K) : ℝ) ≤ u * (2 : ℝ) ^ K :=
      Nat.floor_le (by positivity)
    have hlt_fl : u * (2 : ℝ) ^ K < (Nat.floor (u * (2 : ℝ) ^ K) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have h1 : (Nat.floor (u * (2 : ℝ) ^ K) : ℝ) / (2 : ℝ) ^ K ≤ u :=
      (div_le_iff₀ hpow_pos).mpr hfl_le
    have h2 : u ≤ ((Nat.floor (u * (2 : ℝ) ^ K) : ℝ) + 1) / (2 : ℝ) ^ K :=
      (le_div_iff₀ hpow_pos).mpr hlt_fl.le
    refine ⟨?_, ?_⟩ <;> nlinarith [hx_eq]

lemma dyadicInterval_subset_Ioc {a ω : ℝ} (hω : 0 ≤ ω) (K : ℕ) (u : ℝ) :
    Set.Ioc (dyadicLeftEndpoint a ω K u) (dyadicRightEndpoint a ω K u) ⊆ Set.Ioc a (a + ω) := by
  intro x hx
  exact ⟨(dyadicLeftEndpoint_ge hω K u).trans_lt hx.1,
    hx.2.trans (dyadicRightEndpoint_le hω K u)⟩

/-- Uniform measure of a `K`-split dyadic interval inside `(a, a + ω]` is `2^(-K)`. -/
theorem uniformMeasure_dyadicInterval {a ω : ℝ} (hω : 0 < ω) (K : ℕ) (u : ℝ) :
    (TauCeti.Probability.uniformMeasure a (a + ω))
        (Set.Ioc (dyadicLeftEndpoint a ω K u) (dyadicRightEndpoint a ω K u)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(K : ℤ))) := by
  have hinter :
      Set.Ioc (dyadicLeftEndpoint a ω K u) (dyadicRightEndpoint a ω K u) ∩ Set.Ioc a (a + ω) =
        Set.Ioc (dyadicLeftEndpoint a ω K u) (dyadicRightEndpoint a ω K u) :=
    Set.inter_eq_left.mpr (dyadicInterval_subset_Ioc hω.le K u)
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc, add_sub_cancel_left,
    dyadicRightEndpoint_sub_left, ENNReal.ofReal_mul hω.le,
    ENNReal.inv_mul_cancel_left (by simpa using hω) ENNReal.ofReal_ne_top]

/-- Real-valued uniform measure of a `K`-split dyadic interval inside `(a, a + ω]` is `2^(-K)`. -/
theorem uniformMeasure_dyadicInterval_real {a ω : ℝ} (hω : 0 < ω) (K : ℕ) (u : ℝ) :
    (TauCeti.Probability.uniformMeasure a (a + ω)).real
        (Set.Ioc (dyadicLeftEndpoint a ω K u) (dyadicRightEndpoint a ω K u)) =
      (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [Measure.real, uniformMeasure_dyadicInterval hω K u, ENNReal.toReal_ofReal (by positivity)]

/-- Exact uniform cell mean on a `1/2`-width Remark 4 interval. -/
theorem integral_id_uniformMeasure_dyadicInterval (a : ℝ) (K : ℕ) (u : ℝ) :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure
        (dyadicLeftEndpoint a (1 / 2) K u) (dyadicRightEndpoint a (1 / 2) K u) =
      (dyadicLeftEndpoint a (1 / 2) K u + dyadicRightEndpoint a (1 / 2) K u) / 2 :=
  TauCeti.Probability.integral_id_uniformMeasure (dyadicLeftEndpoint_lt_right (by norm_num) K u)

/-- Exact conditional `L¹` distance in a uniform cell `(ℓ, r]` around `xStar ∈ [ℓ, r]`:
`E[|X - x_*|] = ((x_* - ℓ)² + (r - x_*)²) / (2 * (r - ℓ))`. -/
theorem integral_abs_sub_uniformMeasure_eq {ℓ r xStar : ℝ} (hlr : ℓ < r)
    (hx : xStar ∈ Set.Icc ℓ r) :
    ∫ x, |x - xStar| ∂TauCeti.Probability.uniformMeasure ℓ r =
      ((xStar - ℓ) ^ 2 + (r - xStar) ^ 2) / (2 * (r - ℓ)) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ |x - xStar|) volume ℓ xStar :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable ℓ xStar
  have h2 : IntervalIntegrable (fun x : ℝ ↦ |x - xStar|) volume xStar r :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable xStar r
  have hint1 : ∫ x in ℓ..xStar, |x - xStar| = (xStar - ℓ) ^ 2 / 2 := by
    have hcongr : ∫ x in ℓ..xStar, |x - xStar| = ∫ x in ℓ..xStar, (xStar - x) := by
      refine intervalIntegral.integral_congr fun x hx' ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hx'
      rw [abs_of_nonpos (sub_nonpos.mpr hx'.2), neg_sub]
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume ℓ xStar :=
      continuous_id.intervalIntegrable ℓ xStar
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hint2 : ∫ x in xStar..r, |x - xStar| = (r - xStar) ^ 2 / 2 := by
    have hcongr : ∫ x in xStar..r, |x - xStar| = ∫ x in xStar..r, (x - xStar) := by
      refine intervalIntegral.integral_congr fun x hx' ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hx'
      exact abs_of_nonneg (sub_nonneg.mpr hx'.1)
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume xStar r :=
      continuous_id.intervalIntegrable xStar r
    rw [hcongr, intervalIntegral.integral_sub hid intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [TauCeti.Probability.integral_uniformMeasure hlr.le, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hint1, hint2]
  have hrl : r - ℓ ≠ 0 := (sub_pos.mpr hlr).ne'
  field_simp [hrl]

/-- Uniform cell `L¹` displacement bound: for `X ∼ Unif(ℓ, r)` and `x_* ∈ [ℓ, r]`,
`E[|X - x_*|] ≤ (r - ℓ) / 2`. -/
theorem integral_abs_sub_uniformMeasure_le {ℓ r xStar : ℝ} (hlr : ℓ < r)
    (hx : xStar ∈ Set.Icc ℓ r) :
    ∫ x, |x - xStar| ∂TauCeti.Probability.uniformMeasure ℓ r ≤ (r - ℓ) / 2 := by
  rw [integral_abs_sub_uniformMeasure_eq hlr hx]
  have ha : 0 ≤ xStar - ℓ := sub_nonneg.mpr hx.1
  have hb : 0 ≤ r - xStar := sub_nonneg.mpr hx.2
  have hsq : (xStar - ℓ) ^ 2 + (r - xStar) ^ 2 ≤ (r - ℓ) ^ 2 := by nlinarith
  have hden : (0 : ℝ) < 2 * (r - ℓ) := by linarith
  rw [div_le_div_iff₀ hden zero_lt_two]
  nlinarith

/-- Indicator `L¹` cell bound under `Unif(a, a + ω)` on any subinterval `(ℓ, r] ⊆ (a, a + ω]`:
`∫ x, (if x ∈ (ℓ, r] then |x - x_*| else 0) dUnif(a, a + ω) ≤ ((r - ℓ) / ω) * ((r - ℓ) / 2)`. -/
theorem integral_ite_mem_Ioc_abs_sub_le {a ω ℓ r xStar : ℝ} (hω : 0 < ω) (hlr : ℓ < r)
    (hsub : Set.Ioc ℓ r ⊆ Set.Ioc a (a + ω)) (hx : xStar ∈ Set.Icc ℓ r) :
    ∫ x, (if x ∈ Set.Ioc ℓ r then |x - xStar| else 0)
        ∂TauCeti.Probability.uniformMeasure a (a + ω) ≤
      ((r - ℓ) / ω) * ((r - ℓ) / 2) := by
  have hae_sub : Set.Ioc a (a + ω) ∩ Set.Ioc ℓ r = Set.Ioc ℓ r := Set.inter_eq_right.mpr hsub
  have hinter :
      ∫ x, (if x ∈ Set.Ioc ℓ r then |x - xStar| else 0)
          ∂TauCeti.Probability.uniformMeasure a (a + ω) =
        ((r - ℓ) / ω) * ∫ x, |x - xStar| ∂TauCeti.Probability.uniformMeasure ℓ r := by
    have heq_ind : (fun x ↦ if x ∈ Set.Ioc ℓ r then |x - xStar| else 0) =
        (Set.Ioc ℓ r).indicator (fun x ↦ |x - xStar|) := by
      ext x; simp [Set.indicator]
    rw [heq_ind, TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure,
      setIntegral_indicator measurableSet_Ioc, hae_sub,
      TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_inv, add_sub_cancel_left,
      ENNReal.toReal_ofReal hω.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le),
      smul_eq_mul, smul_eq_mul]
    have hrl : r - ℓ ≠ 0 := (sub_pos.mpr hlr).ne'
    field_simp [hω.ne', hrl]
  rw [hinter]
  exact mul_le_mul_of_nonneg_left (integral_abs_sub_uniformMeasure_le hlr hx)
    (div_nonneg (sub_nonneg.mpr hlr.le) hω.le)

/-- Variance identity for a uniform cell `(ℓ, r]`:
`Var[id; Unif(ℓ, r)] = (r - ℓ)² / 12 ≤ (r - ℓ)² / 4`. -/
theorem variance_id_uniformMeasure_le {ℓ r : ℝ} (hlr : ℓ < r) :
    Var[id; TauCeti.Probability.uniformMeasure ℓ r] = (r - ℓ) ^ 2 / 12 ∧
      Var[id; TauCeti.Probability.uniformMeasure ℓ r] ≤ (r - ℓ) ^ 2 / 4 := by
  have h := TauCeti.Probability.variance_id_uniformMeasure hlr
  refine ⟨h, ?_⟩
  rw [h]
  nlinarith [sq_nonneg (r - ℓ)]

end Remark4AndCellGeometry

/-! ### Section 3: Sparse Gaussian Regression, Split Counts, and Clustered Mixtures -/

section SparseGaussianAndClusters

/-- Distribution of the sparse regression vector `β ∈ ℝ^p` with `β_j ∼ N(0, 1)` independently
for `j ∈ S` and `β_j = 0` for `j ∉ S`. -/
@[nolint defsWithUnderscore]
def betaMeasure {p : ℕ} (S : Finset (Fin p)) : Measure (Fin p → ℝ) :=
  Measure.pi fun j : Fin p ↦ if j ∈ S then gaussianReal 0 1 else Measure.dirac 0

lemma betaMeasure_def {p : ℕ} (S : Finset (Fin p)) :
    betaMeasure S =
      Measure.pi fun j : Fin p ↦ if j ∈ S then gaussianReal 0 1 else Measure.dirac 0 := by rfl

scoped instance isProbabilityMeasure_betaMeasure {p : ℕ} (S : Finset (Fin p)) :
    IsProbabilityMeasure (betaMeasure S) := by
  rw [betaMeasure_def]
  have : ∀ j : Fin p,
      IsProbabilityMeasure (if j ∈ S then gaussianReal 0 1 else Measure.dirac 0) := fun j ↦ by
    split_ifs <;> infer_instance
  infer_instance

private lemma betaMeasure_eval_measurePreserving {p : ℕ} (S : Finset (Fin p)) (j : Fin p) :
    MeasurePreserving (Function.eval j) (betaMeasure S)
      (if j ∈ S then gaussianReal 0 1 else Measure.dirac 0) := by
  have : ∀ i : Fin p,
      IsProbabilityMeasure (if i ∈ S then gaussianReal 0 1 else Measure.dirac 0) := fun i ↦ by
    split_ifs <;> infer_instance
  rw [betaMeasure_def]
  exact measurePreserving_eval
    (fun i : Fin p ↦ if i ∈ S then gaussianReal 0 1 else Measure.dirac 0) j

private lemma betaMeasure_coord_memLp2 {p : ℕ} (S : Finset (Fin p)) (j : Fin p) :
    MemLp (fun β : Fin p → ℝ ↦ β j) 2 (betaMeasure S) := by
  have heval := betaMeasure_eval_measurePreserving S j
  have hmem : MemLp id 2 (if j ∈ S then gaussianReal 0 1 else Measure.dirac 0) := by
    split_ifs
    · exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    · refine (memLp_const (0 : ℝ)).ae_eq ?_
      rw [Filter.EventuallyEq, ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_id)]
      rfl
  exact hmem.comp_measurePreserving heval

private lemma betaMeasure_coord_integral {p : ℕ} (S : Finset (Fin p)) (j : Fin p) :
    ∫ β : Fin p → ℝ, β j ∂betaMeasure S = 0 := by
  have heval := betaMeasure_eval_measurePreserving S j
  have hmp := integral_map (μ := betaMeasure S) (φ := Function.eval j)
    (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable
  rw [heval.map_eq] at hmp
  simp only [id_eq] at hmp
  split_ifs at hmp
  · rw [integral_id_gaussianReal] at hmp
    simpa using hmp.symm
  · simp at hmp
    simpa using hmp.symm

private lemma betaMeasure_coord_sq_integral {p : ℕ} (S : Finset (Fin p)) {j : Fin p}
    (hj : j ∈ S) :
    ∫ β : Fin p → ℝ, β j ^ 2 ∂betaMeasure S = 1 := by
  have heval := betaMeasure_eval_measurePreserving S j
  have hmp := integral_map (μ := betaMeasure S) (φ := Function.eval j)
    (measurable_pi_apply j).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
  rw [heval.map_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at hmp
  simp only [id_eq] at hmp
  rw [TauCeti.Probability.integral_sq_gaussianReal] at hmp
  simpa using hmp.symm

/-- Bilinear `L²` identity for `β_S ∼ N(0, I_S)`:
`E_β[(x₁_S^T β_S) * (x₂_S^T β_S)] = ∑ j ∈ S, x₁ j * x₂ j`. -/
theorem integral_linearRegFun_mul_linearRegFun {p : ℕ} (S : Finset (Fin p))
    (v₁ v₂ : Fin p → ℝ) :
    ∫ β : Fin p → ℝ, linearRegFun S β v₁ * linearRegFun S β v₂ ∂betaMeasure S =
      ∑ j ∈ S, v₁ j * v₂ j := by
  have : ∀ i : Fin p,
      IsProbabilityMeasure (if i ∈ S then gaussianReal 0 1 else Measure.dirac 0) := fun i ↦ by
    split_ifs <;> infer_instance
  have hindep : iIndepFun (fun j (β : Fin p → ℝ) ↦ β j) (betaMeasure S) := by
    rw [betaMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun i : Fin p ↦ if i ∈ S then gaussianReal 0 1 else Measure.dirac 0)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hexp : (fun β : Fin p → ℝ ↦ linearRegFun S β v₁ * linearRegFun S β v₂) =
      fun β ↦ ∑ j ∈ S, ∑ k ∈ S, (v₁ j * v₂ k) * (β j * β k) := by
    ext β
    rw [linearRegFun_def, linearRegFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_prod : ∀ j k : Fin p, Integrable (fun β : Fin p → ℝ ↦ β j * β k) (betaMeasure S) :=
    fun j k ↦ (betaMeasure_coord_memLp2 S j).integrable_mul (betaMeasure_coord_memLp2 S k)
  rw [hexp, integral_finsetSum S fun j _ ↦
      integrable_finsetSum S fun k _ ↦ (hint_prod j k).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S fun k _ ↦ (hint_prod j k).const_mul _]
  rw [Finset.sum_eq_single j]
  · rw [integral_const_mul, show (fun β : Fin p → ℝ ↦ β j * β j) = fun β ↦ β j ^ 2 by
        ext β; ring, betaMeasure_coord_sq_integral S hj, mul_one]
  · intro k hk hkj
    rw [integral_const_mul]
    have hmul : ∫ β : Fin p → ℝ, β j * β k ∂betaMeasure S =
        (∫ β : Fin p → ℝ, β j ∂betaMeasure S) * ∫ β : Fin p → ℝ, β k ∂betaMeasure S :=
      ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hindep.indepFun hkj.symm)
        (betaMeasure_coord_memLp2 S j).aestronglyMeasurable
        (betaMeasure_coord_memLp2 S k).aestronglyMeasurable
    rw [hmul, betaMeasure_coord_integral S j, betaMeasure_coord_integral S k, mul_zero, mul_zero]
  · intro h; exact absurd hj h

/-- `L²` norm identity for `β_S ∼ N(0, I_S)`:
`E_β[(f(v))^2] = ∑ j ∈ S, v j ^ 2`. -/
theorem integral_linearRegFun_sq {p : ℕ} (S : Finset (Fin p)) (v : Fin p → ℝ) :
    ∫ β : Fin p → ℝ, linearRegFun S β v ^ 2 ∂betaMeasure S = ∑ j ∈ S, v j ^ 2 := by
  have h := integral_linearRegFun_mul_linearRegFun S v v
  simp_rw [← sq] at h
  exact h

/-- Product split measure on `L` i.i.d. coordinate choices `θ : Fin L → Fin p` with marginal
`splitMeasure prob`. -/
@[nolint defsWithUnderscore]
def forestSplitMeasure {p : ℕ} (L : ℕ) (prob : Fin p → unitInterval) :
    Measure (Fin L → Fin p) :=
  Measure.pi fun _ : Fin L ↦ splitMeasure prob

lemma forestSplitMeasure_def {p : ℕ} (L : ℕ) (prob : Fin p → unitInterval) :
    forestSplitMeasure L prob = Measure.pi fun _ : Fin L ↦ splitMeasure prob := by rfl

lemma isProbabilityMeasure_forestSplitMeasure {p : ℕ} (L : ℕ)
    (prob : Fin p → unitInterval) (hsum : ∑ j : Fin p, (prob j : ℝ) = 1) :
    IsProbabilityMeasure (forestSplitMeasure L prob) := by
  have : IsProbabilityMeasure (splitMeasure prob) :=
    isProbabilityMeasure_splitMeasure prob hsum
  rw [forestSplitMeasure_def]
  infer_instance

private lemma ennreal_ofReal_unitInterval_eq (p : unitInterval) :
    ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

private lemma ennreal_ofReal_one_sub_unitInterval_eq (p : unitInterval) :
    ENNReal.ofReal (1 - (p : ℝ)) = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

private lemma hasLaw_decide_eval_splitMeasure {p : ℕ} (prob : Fin p → unitInterval)
    (hsum : ∑ j : Fin p, (prob j : ℝ) = 1) (j : Fin p) :
    HasLaw (fun u : Fin p ↦ if u = j then (1 : ℕ) else 0) Ber((1 : ℕ), 0, prob j)
      (splitMeasure prob) := by
  have : IsProbabilityMeasure (splitMeasure prob) :=
    isProbabilityMeasure_splitMeasure prob hsum
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hsum_dirac : ∀ s : Finset (Fin p),
      (∑ i ∈ s, ENNReal.ofReal (prob i : ℝ) • Measure.dirac i)
          ((fun u : Fin p ↦ if u = j then (1 : ℕ) else 0) ⁻¹' {k}) =
        ∑ i ∈ s, if (if i = j then (1 : ℕ) else 0) = k then ENNReal.ofReal (prob i : ℝ) else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha,
        smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ ((MeasurableSet.singleton k).preimage Measurable.of_discrete)]
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
      split_ifs <;> simp
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton k), splitMeasure_def,
    hsum_dirac]
  rcases eq_or_ne k 1 with rfl | hk1
  · have hsum_j :
        (∑ i : Fin p, if (if i = j then (1 : ℕ) else 0) = 1 then
            ENNReal.ofReal (prob i : ℝ) else 0) =
          ENNReal.ofReal (prob j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum_j, bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton 1) rfl
      (by simp), ennreal_ofReal_unitInterval_eq]
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hsum_ne :
          (∑ i : Fin p, if (if i = j then (1 : ℕ) else 0) = 0 then
              ENNReal.ofReal (prob i : ℝ) else 0) =
            ENNReal.ofReal (1 - (prob j : ℝ)) := by
        have hcomp :
            (∑ i : Fin p, if (if i = j then (1 : ℕ) else 0) = 0 then
                ENNReal.ofReal (prob i : ℝ) else 0) =
              ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (prob i : ℝ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp [eq_comm]
        rw [hcomp, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (prob i).2.1)]
        have hsub : ∑ i ∈ Finset.univ.erase j, (prob i : ℝ) = 1 - (prob j : ℝ) := by
          have := Finset.add_sum_erase Finset.univ (fun i : Fin p ↦ (prob i : ℝ))
            (Finset.mem_univ j)
          linarith
        rw [hsub]
      rw [hsum_ne, bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton 0)
        (by simp) rfl, ennreal_ofReal_one_sub_unitInterval_eq]
    · have hzero :
          (∑ i : Fin p, if (if i = j then (1 : ℕ) else 0) = k then
              ENNReal.ofReal (prob i : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs <;> simp_all
      rw [hzero, bernoulliMeasure_apply_of_notMem_of_notMem _ (MeasurableSet.singleton k)
        (by simp [hk1.symm]) (by simp [hk0.symm])]

/-- Under `forestSplitMeasure L prob`, the number of splits `splitCount θ j` on coordinate `j`
has distribution `Bin(L, prob j)`. -/
theorem hasLaw_splitCount {p : ℕ} (L : ℕ) (prob : Fin p → unitInterval)
    (hsum : ∑ j : Fin p, (prob j : ℝ) = 1) (j : Fin p) :
    HasLaw (fun θ : Fin L → Fin p ↦ splitCount θ j) Bin(L, prob j)
      (forestSplitMeasure L prob) := by
  classical
  have : IsProbabilityMeasure (splitMeasure prob) :=
    isProbabilityMeasure_splitMeasure prob hsum
  have hpi : iIndepFun (fun ℓ (θ : Fin L → Fin p) ↦ if θ ℓ = j then (1 : ℕ) else 0)
      (forestSplitMeasure L prob) := by
    rw [forestSplitMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin L ↦ splitMeasure prob)
      (X := fun _ (u : Fin p) ↦ if u = j then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hcoord : ∀ ℓ : Fin L,
      HasLaw (fun θ : Fin L → Fin p ↦ if θ ℓ = j then (1 : ℕ) else 0) Ber((1 : ℕ), 0, prob j)
        (forestSplitMeasure L prob) := fun ℓ ↦ by
    have heval : MeasurePreserving (Function.eval ℓ) (forestSplitMeasure L prob)
        (splitMeasure prob) := by
      rw [forestSplitMeasure_def]
      exact measurePreserving_eval (fun _ : Fin L ↦ splitMeasure prob) ℓ
    exact (hasLaw_decide_eval_splitMeasure prob hsum j).comp heval.hasLaw
  have hsum_eq : (fun θ : Fin L → Fin p ↦ splitCount θ j) =
      fun θ ↦ ∑ ℓ : Fin L, if θ ℓ = j then (1 : ℕ) else 0 := by
    ext θ
    rw [splitCount_def, Finset.card_filter]
  rw [hsum_eq]
  simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hpi hcoord

/-- Exact split-count second moment under `forestSplitMeasure (treeDepth k_n) prob`:
`E_θ[2^(-2 * splitCount θ j)] = (1 - 3 * prob j / 4) ^ (treeDepth k_n)`. -/
theorem integral_two_pow_neg_two_mul_splitCount {p : ℕ} (L : ℕ) (prob : Fin p → unitInterval)
    (hsum : ∑ j : Fin p, (prob j : ℝ) = 1) (j : Fin p) :
    ∫ θ : Fin L → Fin p, (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ)))
        ∂forestSplitMeasure L prob =
      (1 - 3 * (prob j : ℝ) / 4) ^ L := by
  have hlaw := hasLaw_splitCount L prob hsum j
  have hint := hlaw.integral_comp (f := fun k : ℕ ↦ (2 : ℝ) ^ (-(2 * (k : ℤ))))
    Measurable.of_discrete.aestronglyMeasurable
  exact hint.trans (integral_two_pow_neg_two_mul_binomial_eq L (prob j))

/-- Equal-weight `K`-cluster uniform mixture measure on `Fin K × (Fin p → ℝ)`: cluster `t` is
drawn uniformly from `Fin K` and covariates `x ∼ ∏_j Unif(a t, b t)`. Matches both the test-point
mixture (`main.tex:372`) and the per-observation i.i.d. equal-weight mixture (`main.tex:370`,
Appendices A.7--A.8). -/
@[nolint defsWithUnderscore]
def clusterPointMeasure (K p : ℕ) (a b : Fin K → ℝ) :
    Measure (Fin K × (Fin p → ℝ)) :=
  ∑ t : Fin K, ((K : ℝ≥0∞)⁻¹) •
    (Measure.dirac t).prod
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))

lemma clusterPointMeasure_def (K p : ℕ) (a b : Fin K → ℝ) :
    clusterPointMeasure K p a b =
      ∑ t : Fin K, ((K : ℝ≥0∞)⁻¹) •
        (Measure.dirac t).prod
          (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := by rfl

lemma isProbabilityMeasure_clusterPointMeasure (K p : ℕ) [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    IsProbabilityMeasure (clusterPointMeasure K p a b) := by
  constructor
  have : ∀ t : Fin K, IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    infer_instance
  have hsum_meas : ∀ s : Finset (Fin K),
      (∑ t ∈ s, ((K : ℝ≥0∞)⁻¹) • ((Measure.dirac t).prod
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))))
        Set.univ = ∑ _t ∈ s, (K : ℝ≥0∞)⁻¹ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.sum_insert ht, add_apply, ih, Finset.sum_insert ht,
        smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [clusterPointMeasure_def, hsum_meas Finset.univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  exact ENNReal.mul_inv_cancel hK0 hKtop

lemma integral_clusterPointMeasure {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (g : Fin K × (Fin p → ℝ) → ℝ)
    (hg : ∀ t : Fin K, Integrable (fun x : Fin p → ℝ ↦ g (t, x))
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) :
    ∫ z, g z ∂clusterPointMeasure K p a b =
      (K : ℝ)⁻¹ * ∑ t : Fin K, ∫ x, g (t, x)
        ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := by
  have : ∀ t : Fin K, IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    infer_instance
  have haesm : ∀ t : Fin K, AEStronglyMeasurable g
      ((Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)).map
        (Prod.mk t)) := fun t ↦ by
    let μt := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)
    rcases (hg t).aestronglyMeasurable with ⟨g', hg'_sm, hg'_ae⟩
    refine ⟨fun z ↦ g' z.2, hg'_sm.comp_measurable measurable_snd, ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    let T := toMeasurable μt {x | g (t, x) ≠ g' x}
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
    have hsT : {x | g (t, x) ≠ g' x} ⊆ T := subset_toMeasurable _ _
    have hT0 : μt T = 0 := by rwa [measure_toMeasurable, ← ae_iff]
    let U : Set (Fin K × (Fin p → ℝ)) :=
      ({t} ×ˢ T) ∪ ({t} ×ˢ (Set.univ : Set (Fin p → ℝ)))ᶜ
    have hsub : {z : Fin K × (Fin p → ℝ) | ¬ g z = g' z.2} ⊆ U := by
      rintro ⟨s, x⟩ hx
      by_cases hst : s = t
      · subst hst; exact Or.inl ⟨rfl, hsT hx⟩
      · exact Or.inr fun h ↦ hst h.1
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply measurable_prodMk_left ((MeasurableSet.singleton t).prod hT_meas)]
      have hpre : Prod.mk t ⁻¹' ({t} ×ˢ T) = T := by ext x; simp
      rw [hpre, hT0]
    · rw [Measure.map_apply measurable_prodMk_left
        ((MeasurableSet.singleton t).prod
          (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin p → ℝ)))).compl]
      have hpre : Prod.mk t ⁻¹' ({t} ×ˢ (Set.univ : Set (Fin p → ℝ)))ᶜ = ∅ := by ext x; simp
      rw [hpre, measure_empty]
  have hdirac_int : ∀ t : Fin K, Integrable g
      (((K : ℝ≥0∞)⁻¹) • (Measure.dirac t).prod
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) := by
    intro t
    have hint1 : Integrable g
        ((Measure.dirac t).prod
          (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) := by
      rw [Measure.dirac_prod]
      exact (integrable_map_measure (haesm t) measurable_prodMk_left.aemeasurable).mpr (hg t)
    exact hint1.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne K)))
  rw [clusterPointMeasure_def, integral_finsetSum_measure (fun t _ ↦ hdirac_int t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable (haesm t)]

/-- I.i.d. sample measure for `n` training points `(C_i, x_i) ∼ clusterPointMeasure K p a b`,
matching the i.i.d. equal-weight mixture model (`main.tex:370`, Appendices A.7--A.8). For the
deterministic equal-cluster-count model (`n_t = m`, `n = K * m`, `main.tex:368`), see
`detTrainingDataMeasure` (`RandomForestBiasDeterministicEngine`) and the corresponding
deterministic Theorems 3 & 5 (`RandomForestBiasDeterministicTheorems`). -/
@[nolint defsWithUnderscore]
def trainingDataMeasure (K n p : ℕ) (a b : Fin K → ℝ) :
    Measure (Fin n → Fin K × (Fin p → ℝ)) :=
  Measure.pi fun _ : Fin n ↦ clusterPointMeasure K p a b

lemma trainingDataMeasure_def (K n p : ℕ) (a b : Fin K → ℝ) :
    trainingDataMeasure K n p a b =
      Measure.pi fun _ : Fin n ↦ clusterPointMeasure K p a b := by rfl

lemma isProbabilityMeasure_trainingDataMeasure (K n p : ℕ) [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    IsProbabilityMeasure (trainingDataMeasure K n p a b) := by
  have : IsProbabilityMeasure (clusterPointMeasure K p a b) :=
    isProbabilityMeasure_clusterPointMeasure K p hab
  rw [trainingDataMeasure_def]
  infer_instance

private lemma hasLaw_ite_one_zero_bernoulli {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : α → Prop} [DecidablePred E] (hE : MeasurableSet {z | E z})
    {pE : unitInterval} (hpE : (pE : ℝ) = μ.real {z | E z}) :
    HasLaw (fun z : α ↦ if E z then (1 : ℕ) else 0) Ber((1 : ℕ), 0, pE) μ := by
  refine ⟨(Measurable.ite hE measurable_const measurable_const).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (Measurable.ite hE measurable_const measurable_const)
      (MeasurableSet.singleton k)]
  rcases eq_or_ne k 1 with rfl | hk1
  · have hpre : (fun z : α ↦ if E z then (1 : ℕ) else 0) ⁻¹' {1} = {z | E z} := by ext z; simp
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← hpE,
      bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton 1) rfl (by simp),
      ennreal_ofReal_unitInterval_eq]
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hpre : (fun z : α ↦ if E z then (1 : ℕ) else 0) ⁻¹' {0} = {z | E z}ᶜ := by
        ext z; simp
      rw [hpre, measure_compl hE (measure_ne_top μ _), measure_univ,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← hpE,
        bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton 0) (by simp) rfl]
      have h1m : (1 : ℝ≥0∞) - ENNReal.ofReal (pE : ℝ) = ENNReal.ofReal (1 - (pE : ℝ)) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ pE.2.1]
      rw [h1m, ennreal_ofReal_one_sub_unitInterval_eq]
    · have hpre : (fun z : α ↦ if E z then (1 : ℕ) else 0) ⁻¹' {k} = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> [exact hk1.symm; exact hk0.symm]
      rw [hpre, measure_empty,
        bernoulliMeasure_apply_of_notMem_of_notMem _ (MeasurableSet.singleton k)
          (by simp [hk1.symm]) (by simp [hk0.symm])]

/-- Under `Measure.pi (fun _ : Fin n ↦ μ)`, counting how many coordinates in `{i | i ≠ i₁ ∧ i ≠ i₂}`
satisfy a measurable predicate `E` has law `Bin(n - 2, p_E)`. -/
lemma hasLaw_count_filter_ne_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    {E : α → Prop} [DecidablePred E] (hE : MeasurableSet {z | E z})
    {pE : unitInterval} (hpE : (pE : ℝ) = μ.real {z | E z}) :
    HasLaw (fun ω : Fin n → α ↦
        (Finset.univ.filter fun i : Fin n ↦ i ≠ i₁ ∧ i ≠ i₂ ∧ E (ω i)).card)
      Bin(n - 2, pE) (Measure.pi fun _ : Fin n ↦ μ) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≠ i₁ ∧ i ≠ i₂
  let R := {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}
  have hcard : Fintype.card R = n - 2 := by
    have hsub : s = (Finset.univ.erase i₁).erase i₂ := by
      ext i
      simp [s, and_comm]
    rw [Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin n ↦ i ≠ i₁ ∧ i ≠ i₂) = s from rfl,
      hsub, Finset.card_erase_of_mem (by simp [hne.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hpi : iIndepFun (fun (r : R) (ω : Fin n → α) ↦ if E (ω r.1) then (1 : ℕ) else 0)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have hbase := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ (z : α) ↦ if E z then (1 : ℕ) else 0)
      (fun _ ↦ (Measurable.ite hE measurable_const measurable_const).aemeasurable)
    exact hbase.precomp Subtype.coe_injective
  have hcoord : ∀ r : R,
      HasLaw (fun ω : Fin n → α ↦ if E (ω r.1) then (1 : ℕ) else 0) Ber((1 : ℕ), 0, pE)
        (Measure.pi fun _ : Fin n ↦ μ) := fun r ↦
    (hasLaw_ite_one_zero_bernoulli μ hE hpE).comp
      (measurePreserving_eval (fun _ : Fin n ↦ μ) r.1).hasLaw
  have hsum_eq :
      (fun ω : Fin n → α ↦
          (Finset.univ.filter fun i : Fin n ↦ i ≠ i₁ ∧ i ≠ i₂ ∧ E (ω i)).card) =
        fun ω ↦ ∑ r : R, if E (ω r.1) then (1 : ℕ) else 0 := by
    ext ω
    have h1 : (∑ r : R, if E (ω r.1) then (1 : ℕ) else 0) =
        ∑ i ∈ s, if E (ω i) then (1 : ℕ) else 0 := by
      rw [← Finset.sum_coe_sort s (fun i ↦ if E (ω i) then (1 : ℕ) else 0)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [s])) _ _ (fun _ ↦ rfl)
    have h2 : (∑ i ∈ s, if E (ω i) then (1 : ℕ) else 0) = (s.filter fun i ↦ E (ω i)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : s.filter (fun i ↦ E (ω i)) =
        Finset.univ.filter (fun i : Fin n ↦ i ≠ i₁ ∧ i ≠ i₂ ∧ E (ω i)) := by
      ext i; simp [s, and_assoc]
    rw [h1, h2, h3]
  rw [hsum_eq, ← hcard]
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hpi hcoord

/-- Under `Measure.pi (fun _ : Fin n ↦ μ)`, counting how many coordinates `i ≠ i₀` satisfy `E`
has law `Bin(n - 1, p_E)`. -/
lemma hasLaw_count_filter_ne_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (i₀ : Fin n)
    {E : α → Prop} [DecidablePred E] (hE : MeasurableSet {z | E z})
    {pE : unitInterval} (hpE : (pE : ℝ) = μ.real {z | E z}) :
    HasLaw (fun ω : Fin n → α ↦
        (Finset.univ.filter fun i : Fin n ↦ i ≠ i₀ ∧ E (ω i)).card)
      Bin(n - 1, pE) (Measure.pi fun _ : Fin n ↦ μ) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≠ i₀
  let R := {i : Fin n // i ≠ i₀}
  have hcard : Fintype.card R = n - 1 := by
    have hsub : s = Finset.univ.erase i₀ := by ext i; simp [s]
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i : Fin n ↦ i ≠ i₀) = s from rfl,
      hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpi : iIndepFun (fun (r : R) (ω : Fin n → α) ↦ if E (ω r.1) then (1 : ℕ) else 0)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have hbase := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ (z : α) ↦ if E z then (1 : ℕ) else 0)
      (fun _ ↦ (Measurable.ite hE measurable_const measurable_const).aemeasurable)
    exact hbase.precomp Subtype.coe_injective
  have hcoord : ∀ r : R,
      HasLaw (fun ω : Fin n → α ↦ if E (ω r.1) then (1 : ℕ) else 0) Ber((1 : ℕ), 0, pE)
        (Measure.pi fun _ : Fin n ↦ μ) := fun r ↦
    (hasLaw_ite_one_zero_bernoulli μ hE hpE).comp
      (measurePreserving_eval (fun _ : Fin n ↦ μ) r.1).hasLaw
  have hsum_eq :
      (fun ω : Fin n → α ↦
          (Finset.univ.filter fun i : Fin n ↦ i ≠ i₀ ∧ E (ω i)).card) =
        fun ω ↦ ∑ r : R, if E (ω r.1) then (1 : ℕ) else 0 := by
    ext ω
    have h1 : (∑ r : R, if E (ω r.1) then (1 : ℕ) else 0) =
        ∑ i ∈ s, if E (ω i) then (1 : ℕ) else 0 := by
      rw [← Finset.sum_coe_sort s (fun i ↦ if E (ω i) then (1 : ℕ) else 0)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [s])) _ _ (fun _ ↦ rfl)
    have h2 : (∑ i ∈ s, if E (ω i) then (1 : ℕ) else 0) = (s.filter fun i ↦ E (ω i)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : s.filter (fun i ↦ E (ω i)) =
        Finset.univ.filter (fun i : Fin n ↦ i ≠ i₀ ∧ E (ω i)) := by
      ext i; simp [s]
    rw [h1, h2, h3]
  rw [hsum_eq, ← hcard]
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hpi hcoord

/-- Factorizes an expectation under `Measure.pi (fun _ : ι ↦ μ)` into coordinate `i₀` and
the remaining coordinates `{i // i ≠ i₀}`. -/
lemma integral_pi_splitOne {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (i₀ : ι)
    (F : α → ℝ) (G : (ι → α) → ℝ)
    (hG_indep : ∀ ω ω' : ι → α, (∀ i ≠ i₀, ω i = ω' i) → G ω = G ω')
    (_hF : Integrable F μ) (_hG : Integrable G (Measure.pi fun _ : ι ↦ μ)) :
    ∫ ω : ι → α, F (ω i₀) * G ω ∂(Measure.pi fun _ : ι ↦ μ) =
      (∫ z : α, F z ∂μ) * ∫ ω : ι → α, G ω ∂(Measure.pi fun _ : ι ↦ μ) := by
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let z₀ : α := Classical.arbitrary α
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (fun i ↦ i = i₀)
  let _instU : Unique {i : ι // i = i₀} := ⟨⟨i₀, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  let e₂ : ({i : ι // i = i₀} → α) ≃ᵐ α := MeasurableEquiv.piUnique _
  let e : (ι → α) ≃ᵐ α × ({i : ι // i ≠ i₀} → α) :=
    e₁.trans (e₂.prodCongr (MeasurableEquiv.refl _))
  have hmp₁ : MeasurePreserving e₁ (Measure.pi fun _ : ι ↦ μ)
      ((Measure.pi fun _ : {i : ι // i = i₀} ↦ μ).prod
        (Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ μ)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (fun i ↦ i = i₀)
  have hmp₂ : MeasurePreserving e₂ (Measure.pi fun _ : {i : ι // i = i₀} ↦ μ) μ := by
    convert measurePreserving_piUnique (fun _ : {i : ι // i = i₀} ↦ μ)
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ μ)
      (μ.prod (Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ μ)) :=
    (hmp₂.prod (MeasurePreserving.id _)).comp hmp₁
  have he_symm_eq : ∀ (p : α × ({i : ι // i ≠ i₀} → α)) (i : ι),
      e.symm p i = if h : i = i₀ then p.1 else p.2 ⟨i, h⟩ := by
    intro p i
    change (e₁.symm ((e₂.symm p.1), p.2)) i = _
    split_ifs with h
    · have h1 : e₁.symm ((e₂.symm p.1), p.2) i = (e₂.symm p.1) ⟨i, h⟩ := by
        simp [e₁, h]
      rw [h1]
      rfl
    · simp [e₁, h]
  let G' : ({i : ι // i ≠ i₀} → α) → ℝ := fun ω' ↦ G (e.symm (z₀, ω'))
  have hG_symm : ∀ p : α × ({i : ι // i ≠ i₀} → α), G (e.symm p) = G' p.2 := fun p ↦ by
    apply hG_indep
    intro i hi
    rw [he_symm_eq p i, he_symm_eq (z₀, p.2) i]
    split_ifs
    · contradiction
    · rfl
  have hF_symm : ∀ p : α × ({i : ι // i ≠ i₀} → α), F ((e.symm p) i₀) = F p.1 := fun p ↦ by
    rw [he_symm_eq p i₀]
    split_ifs <;> [rfl; contradiction]
  have hG_eq_prod :
      ∫ ω : ι → α, G ω ∂(Measure.pi fun _ : ι ↦ μ) =
        ∫ ω' : {i : ι // i ≠ i₀} → α, G' ω' ∂(Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ μ) := by
    rw [← hmp.symm.integral_comp' (g := G)]
    simp_rw [hG_symm]
    have hmul1 : (fun p : α × ({i : ι // i ≠ i₀} → α) ↦ G' p.2) = fun p ↦ (1 : ℝ) * G' p.2 := by
      ext p; simp
    rw [hmul1, integral_prod_mul (f := fun _ : α ↦ (1 : ℝ)) (g := G')]
    simp
  have hFG_eq_prod :
      ∫ ω : ι → α, F (ω i₀) * G ω ∂(Measure.pi fun _ : ι ↦ μ) =
        ∫ p : α × ({i : ι // i ≠ i₀} → α), F p.1 * G' p.2
          ∂(μ.prod (Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ μ)) := by
    rw [← hmp.symm.integral_comp' (g := fun ω ↦ F (ω i₀) * G ω)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hF_symm p, hG_symm p]
  rw [hFG_eq_prod, hG_eq_prod, integral_prod_mul]

/-- Factorizes an expectation under `Measure.pi (fun _ : Fin n ↦ μ)` into two distinct
coordinates `i₁ ≠ i₂` and the remaining coordinates `{i // i ≠ i₁ ∧ i ≠ i₂}`. -/
lemma integral_pi_splitTwo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (F₁ F₂ : α → ℝ) (G : (Fin n → α) → ℝ)
    (hG_indep : ∀ ω ω' : Fin n → α, (∀ i, i ≠ i₁ → i ≠ i₂ → ω i = ω' i) → G ω = G ω')
    (hF₁ : Integrable F₁ μ) (hF₂ : Integrable F₂ μ)
    (hG : Integrable G (Measure.pi fun _ : Fin n ↦ μ))
    (hF₂G : Integrable (fun ω : Fin n → α ↦ F₂ (ω i₂) * G ω) (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ ω : Fin n → α, F₁ (ω i₁) * F₂ (ω i₂) * G ω ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫ z : α, F₁ z ∂μ) * (∫ z : α, F₂ z ∂μ) *
        ∫ ω : Fin n → α, G ω ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hassoc : (fun ω : Fin n → α ↦ F₁ (ω i₁) * F₂ (ω i₂) * G ω) =
      fun ω ↦ F₁ (ω i₁) * (F₂ (ω i₂) * G ω) := by
    ext ω; ring
  have h1 := integral_pi_splitOne μ i₁ F₁ (fun ω ↦ F₂ (ω i₂) * G ω) (fun ω ω' h ↦ by
    rw [h i₂ hne.symm, hG_indep ω ω' fun i hi1 _ ↦ h i hi1]) hF₁ hF₂G
  have h2 := integral_pi_splitOne μ i₂ F₂ G (fun ω ω' h ↦ by
    exact hG_indep ω ω' fun i _ hi2 ↦ h i hi2) hF₂ hG
  rw [hassoc, h1, h2, mul_assoc]

end SparseGaussianAndClusters

end Papers.arxiv_2106_02589
