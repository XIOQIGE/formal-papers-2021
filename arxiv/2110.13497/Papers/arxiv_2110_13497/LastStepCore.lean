module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13497.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Markov-Chain `L²` Remainder Bounds for Initial-Plus-Last Memory

This module develops the core conditional-expectation recursion, mean remainder estimates, and
`L²` remainder bounds for a delayed elephant random walk with the initial-plus-last memory profile
`initLastMem m` (`m ≥ 1`).

Let `a = p - q`, `s = p + q`, `ρ = a / (m + 1)`, and consider the centered steps
`centeredLastStep p q m X k ω = X k ω - a * partialSum X m ω / (m + 1 - a)`.
For `k > m`, the conditional expectation of the centered step satisfies the linear contraction
`P[Z_k | ℱ_k] = ρ * Z_{k - 1}` with `|ρ| ≤ 1 / 2`. Iterating this contraction via the tower
property yields exponential covariance decay between centered steps and a clean `O(n - m)` bound
on the `L²` distance between `partialSum X n` and its linear predictor in `partialSum X m`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-- Centered step `X_k - (p - q) * S_m / (m + 1 - (p - q))` for the initial-plus-last memory
profile `initLastMem m`. -/
noncomputable def centeredLastStep {Ω : Type*} (p q : ℝ) (m : ℕ) (X : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  X k ω - (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))

lemma centeredLastStep_def {Ω : Type*} (p q : ℝ) (m : ℕ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    centeredLastStep p q m X k ω =
      X k ω - (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q)) := by
  rfl

namespace IsDelayedERWWithMemory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
  {m : ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-! ## Parameter Bounds and Geometric Sum Helpers -/

private lemma sum_pq_nonneg (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) :
    0 ≤ p + q := by linarith [h.hp, h.hq]

private lemma sum_pq_le_one (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) :
    p + q ≤ 1 := by linarith [h.hr, h.hpqr]

private lemma abs_sub_pq_le_sum (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) :
    |p - q| ≤ p + q :=
  abs_le.mpr ⟨by linarith [h.hp, h.hq], by linarith [h.hp, h.hq]⟩

private lemma one_sub_pq_nonneg (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) :
    0 ≤ 1 - (p - q) := by
  have := (abs_le.mp (le_trans h.abs_sub_pq_le_sum h.sum_pq_le_one)).2; linarith

private lemma denom_pos (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) (hm : 1 ≤ m) :
    0 < (m : ℝ) + 1 - (p - q) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  linarith [h.one_sub_pq_nonneg]

private lemma abs_rho_le_half (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) : |(p - q) / ((m : ℝ) + 1)| ≤ (1 / 2 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith [le_trans h.abs_sub_pq_le_sum h.sum_pq_le_one]

private lemma geom_sum_half_le_two (k : ℕ) :
    ∑ d ∈ Finset.range k, (1 / 2 : ℝ) ^ d ≤ 2 := by
  have heq : ∑ d ∈ Finset.range k, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma sum_half_pow_symm_le_three {a b i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    ∑ j ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤ 3 := by
  rw [← Finset.sum_Ico_consecutive
    (f := fun j ↦ (1 / 2 : ℝ) ^ ((i - j) + (j - i))) hai hib]
  have hleft : ∑ j ∈ Finset.Ico a i, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤ 1 := by
    have hbij : ∑ j ∈ Finset.Ico a i, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) =
        ∑ d ∈ Finset.range (i - a), (1 / 2 : ℝ) ^ (d + 1) := by
      refine Finset.sum_nbij (fun j ↦ i - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at hEq; omega
      · intro d hd; rw [Finset.mem_coe, Finset.mem_range] at hd
        exact ⟨i - 1 - d, by rw [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj
        congr 1; omega
    have hmul : ∑ d ∈ Finset.range (i - a), (1 / 2 : ℝ) ^ (d + 1) =
        (1 / 2 : ℝ) * ∑ d ∈ Finset.range (i - a), (1 / 2 : ℝ) ^ d := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hbij, hmul]; linarith [geom_sum_half_le_two (i - a)]
  have hright : ∑ j ∈ Finset.Ico i b, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤ 2 := by
    have hrew : ∑ j ∈ Finset.Ico i b, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) =
        ∑ d ∈ Finset.range (b - i), (1 / 2 : ℝ) ^ d := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ by congr 1; omega
    rw [hrew]; exact geom_sum_half_le_two (b - i)
  linarith

/-! ## Step Conditional Expectations and Second-Moment Bound -/

/-- At step `m`, the conditional expectation of `X m` given `ℱ m` under `initLastMem m`. -/
lemma condExp_step_of_initLastMem_eq (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) :
    P[X m | ℱ m] =ᵐ[P] fun ω ↦ (p - q) * partialSum X m ω / (m : ℝ) := by
  filter_upwards [h.condExp_step m hm] with ω hω
  rw [hω, initLastMem_of_le le_rfl, card_fullMem, fullMem_def, partialSum_def]

/-- At step `m`, the conditional expectation of `X m ^ 2` given `ℱ m` under `initLastMem m`. -/
lemma condExp_step_sq_of_initLastMem_eq (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) :
    P[fun ω ↦ X m ω ^ 2 | ℱ m] =ᵐ[P] fun ω ↦ (p + q) * nonZeroCount X m ω / (m : ℝ) := by
  filter_upwards [h.condExp_step_sq m hm] with ω hω
  rw [hω, initLastMem_of_le le_rfl, card_fullMem, fullMem_def, nonZeroCount_def]

/-- For `k > m`, the conditional expectation of `X k` given `ℱ k` under `initLastMem m`. -/
lemma condExp_step_of_initLastMem_gt (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m < k) :
    P[X k | ℱ k] =ᵐ[P]
      fun ω ↦ (p - q) * (partialSum X m ω + X (k - 1) ω) / ((m : ℝ) + 1) := by
  filter_upwards [h.condExp_step k (by omega)] with ω hω
  rw [hω, sum_initLastMem_of_gt hmk, card_initLastMem_of_gt hmk, Nat.cast_add, Nat.cast_one,
    partialSum_def, add_comm (X (k - 1) ω)]

/-- For `k > m`, the conditional expectation of `X k ^ 2` given `ℱ k` under `initLastMem m`. -/
lemma condExp_step_sq_of_initLastMem_gt (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m < k) :
    P[fun ω ↦ X k ω ^ 2 | ℱ k] =ᵐ[P]
      fun ω ↦ (p + q) * (nonZeroCount X m ω + X (k - 1) ω ^ 2) / ((m : ℝ) + 1) := by
  filter_upwards [h.condExp_step_sq k (by omega)] with ω hω
  rw [hω, sum_initLastMem_of_gt hmk, card_initLastMem_of_gt hmk, Nat.cast_add, Nat.cast_one,
    nonZeroCount_def, add_comm (X (k - 1) ω ^ 2)]

/-- Uniform second-moment upper bound for every step `k ≥ m` under `initLastMem m`. -/
lemma integral_step_sq_le_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m ≤ k) :
    ∫ ω, X k ω ^ 2 ∂P ≤ (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hs0 : 0 ≤ p + q := h.sum_pq_nonneg
  have h1s : 0 ≤ 1 - (p + q) := by linarith [h.sum_pq_le_one]
  have hE0 : 0 ≤ ∫ ω, nonZeroCount X m ω ∂P :=
    integral_nonneg fun ω ↦ nonZeroCount_nonneg X m ω
  induction k, hmk using Nat.le_induction with
  | base =>
    have hEq : ∫ ω, X m ω ^ 2 ∂P = (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
      rw [← integral_condExp (ℱ.le m), integral_congr_ae (h.condExp_step_sq_of_initLastMem_eq hm),
        integral_div, integral_const_mul]
    exact hEq.le
  | succ k hmk ih =>
    have hEq : ∫ ω, X (k + 1) ω ^ 2 ∂P =
        (p + q) * ((∫ ω, nonZeroCount X m ω ∂P) + ∫ ω, X k ω ^ 2 ∂P) / ((m : ℝ) + 1) := by
      rw [← integral_condExp (ℱ.le (k + 1))]
      have hce := h.condExp_step_sq_of_initLastMem_gt hm (by omega : m < k + 1)
      rw [integral_congr_ae (by simpa only [Nat.add_sub_cancel] using hce), integral_div,
        integral_const_mul, integral_add (h.integrable_nonZeroCount m) (h.integrable_step_sq k)]
    rw [hEq]
    have hstep : (p + q) * ((∫ ω, nonZeroCount X m ω ∂P) + ∫ ω, X k ω ^ 2 ∂P) / ((m : ℝ) + 1) ≤
        (p + q) * ((∫ ω, nonZeroCount X m ω ∂P) +
          (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) / ((m : ℝ) + 1) := by gcongr
    have hdiff :
        (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) -
          (p + q) * ((∫ ω, nonZeroCount X m ω ∂P) +
            (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) / ((m : ℝ) + 1) =
          (p + q) * (1 - (p + q)) * (∫ ω, nonZeroCount X m ω ∂P) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp [hm0.ne', hm1.ne']; ring
    have hnn : 0 ≤ (p + q) * (1 - (p + q)) * (∫ ω, nonZeroCount X m ω ∂P) /
        ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
    linarith

/-! ## Centered-Step Contraction, Covariance Decay, and Second-Moment Bound -/

private lemma stronglyMeasurable_drift (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    {k : ℕ} (hmk : m ≤ k) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) := by
  have hsm := (h.stronglyMeasurable_partialSum m).mono (ℱ.mono hmk)
  simpa only [div_eq_mul_inv] using (hsm.const_mul (p - q)).mul_const ((m : ℝ) + 1 - (p - q))⁻¹

private lemma memLp_drift [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) (p' : ℝ≥0∞) :
    MemLp (fun ω ↦ (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) p' P := by
  simpa only [div_eq_mul_inv] using
    ((h.memLp_partialSum m p').const_mul (p - q)).mul_const ((m : ℝ) + 1 - (p - q))⁻¹

private lemma stronglyMeasurable_centeredLastStep
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) {k : ℕ} (hmk : m ≤ k) :
    StronglyMeasurable[ℱ (k + 1)] (centeredLastStep p q m X k) :=
  (h.adapted k).sub (h.stronglyMeasurable_drift (by omega))

private lemma memLp_centeredLastStep [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) (k : ℕ) (p' : ℝ≥0∞) :
    MemLp (centeredLastStep p q m X k) p' P :=
  (h.memLp_step k p').sub (h.memLp_drift p')

private lemma integrable_centeredLastStep [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P) (k : ℕ) :
    Integrable (centeredLastStep p q m X k) P :=
  (h.memLp_centeredLastStep k 1).integrable le_rfl

/-- One-step Markov contraction for centered steps when `m < k`. -/
lemma condExp_centered_step_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m < k) :
    P[centeredLastStep p q m X k | ℱ k] =ᵐ[P]
      fun ω ↦ ((p - q) / ((m : ℝ) + 1)) * centeredLastStep p q m X (k - 1) ω := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have hden : (m : ℝ) + 1 - (p - q) ≠ 0 := (h.denom_pos hm).ne'
  let c : Ω → ℝ := fun ω ↦ (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))
  have hc_int : Integrable c P := (h.memLp_drift 1).integrable le_rfl
  have hc_ce : P[c | ℱ k] = c :=
    condExp_of_stronglyMeasurable (ℱ.le k) (h.stronglyMeasurable_drift hmk.le) hc_int
  have hsub : centeredLastStep p q m X k = X k - c := by ext ω; rfl
  rw [hsub]
  filter_upwards [condExp_sub (h.integrable_step k) hc_int (ℱ k),
    h.condExp_step_of_initLastMem_gt hm hmk] with ω hω1 hω2
  rw [hω1, Pi.sub_apply, hω2, hc_ce]
  simp only [c, centeredLastStep_def]
  field_simp [hm1, hden]; ring

/-- Iterated Markov contraction for centered steps for all `m ≤ i ≤ j`. -/
lemma condExp_centered_step_iter_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {i j : ℕ} (hmi : m ≤ i) (hij : i ≤ j) :
    P[centeredLastStep p q m X j | ℱ (i + 1)] =ᵐ[P]
      fun ω ↦ ((p - q) / ((m : ℝ) + 1)) ^ (j - i) * centeredLastStep p q m X i ω := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hce : P[centeredLastStep p q m X i | ℱ (i + 1)] = centeredLastStep p q m X i :=
      condExp_of_stronglyMeasurable (ℱ.le (i + 1))
        (h.stronglyMeasurable_centeredLastStep hmi) (h.integrable_centeredLastStep i)
    filter_upwards with ω; simp [hce]
  | succ j hij ih =>
    have hstep : P[centeredLastStep p q m X (j + 1) | ℱ (j + 1)] =ᵐ[P]
        ((p - q) / ((m : ℝ) + 1)) • centeredLastStep p q m X j := by
      filter_upwards [h.condExp_centered_step_of_initLastMem hm (by omega : m < j + 1)] with ω hω
      simpa only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul] using hω
    have htower : P[centeredLastStep p q m X (j + 1) | ℱ (i + 1)] =ᵐ[P]
        ((p - q) / ((m : ℝ) + 1)) • P[centeredLastStep p q m X j | ℱ (i + 1)] :=
      ((condExp_condExp_of_le (ℱ.mono (Nat.succ_le_succ hij)) (ℱ.le (j + 1))).symm.trans
        (condExp_congr_ae hstep)).trans (condExp_smul _ _ _)
    filter_upwards [htower, ih] with ω hω1 hω2
    rw [hω1, Pi.smul_apply, smul_eq_mul, hω2, show j + 1 - i = (j - i) + 1 by omega, pow_succ']
    ring

/-- Exponential covariance formula for centered steps when `m ≤ i ≤ j`. -/
lemma integral_centered_step_mul_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {i j : ℕ} (hmi : m ≤ i) (hij : i ≤ j) :
    ∫ ω, centeredLastStep p q m X i ω * centeredLastStep p q m X j ω ∂P =
      ((p - q) / ((m : ℝ) + 1)) ^ (j - i) * ∫ ω, centeredLastStep p q m X i ω ^ 2 ∂P := by
  have hmul : P[centeredLastStep p q m X i * centeredLastStep p q m X j | ℱ (i + 1)] =ᵐ[P]
      fun ω ↦ ((p - q) / ((m : ℝ) + 1)) ^ (j - i) * centeredLastStep p q m X i ω ^ 2 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (h.stronglyMeasurable_centeredLastStep hmi)
      ((h.memLp_centeredLastStep i 2).integrable_mul (h.memLp_centeredLastStep j 2))
      (h.integrable_centeredLastStep j)
    filter_upwards [hpull, h.condExp_centered_step_iter_of_initLastMem hm hmi hij] with ω h1 h2
    simp only [Pi.mul_apply] at h1; rw [h1, h2]; ring
  change ∫ ω, (centeredLastStep p q m X i * centeredLastStep p q m X j) ω ∂P = _
  rw [← integral_condExp (ℱ.le (i + 1)), integral_congr_ae hmul, integral_const_mul]

/-- Uniform second-moment bound for centered steps when `m ≤ k`. -/
lemma integral_centered_step_sq_le_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m ≤ k) :
    ∫ ω, centeredLastStep p q m X k ω ^ 2 ∂P ≤
      4 * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ge : (m : ℝ) ≤ (m : ℝ) + 1 - (p - q) := by linarith [h.one_sub_pq_nonneg]
  have hdrift_ae : ∀ᵐ ω ∂P,
      ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2 ≤
        (p + q) * nonZeroCount X m ω / (m : ℝ) := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range m, X j ω = 1 ∨ X j ω = -1 ∨ X j ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ h.ae_values j
    filter_upwards [hall] with ω hω
    have habs_le : |partialSum X m ω| ≤ nonZeroCount X m ω := by
      rw [partialSum_def, nonZeroCount_def]
      calc |∑ j ∈ Finset.range m, X j ω|
          ≤ ∑ j ∈ Finset.range m, |X j ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, X j ω ^ 2 := Finset.sum_congr rfl fun j hj ↦ by
            rcases hω j hj with h1 | h1 | h1 <;> norm_num [h1]
    have hN0 : 0 ≤ nonZeroCount X m ω := nonZeroCount_nonneg X m ω
    have hN_le : nonZeroCount X m ω ≤ (m : ℝ) := nonZeroCount_le X m ω fun j hj ↦ by
      rcases hω j (Finset.mem_range.mpr hj) with h1 | h1 | h1 <;> norm_num [h1]
    have hbase : |(p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))| ≤
        (p + q) * nonZeroCount X m ω / (m : ℝ) := by
      have hden_pos : 0 < (m : ℝ) + 1 - (p - q) := h.denom_pos hm
      rw [abs_div, abs_mul, abs_of_pos hden_pos]
      calc |p - q| * |partialSum X m ω| / ((m : ℝ) + 1 - (p - q))
          ≤ (p + q) * nonZeroCount X m ω / ((m : ℝ) + 1 - (p - q)) := by
            gcongr
            · exact h.sum_pq_nonneg
            · exact h.abs_sub_pq_le_sum
        _ ≤ (p + q) * nonZeroCount X m ω / (m : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg h.sum_pq_nonneg hN0) hm0 hden_ge
    have ht_le_one : (p + q) * nonZeroCount X m ω / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm0]; nlinarith [h.sum_pq_nonneg, h.sum_pq_le_one]
    have ht0 : 0 ≤ (p + q) * nonZeroCount X m ω / (m : ℝ) :=
      div_nonneg (mul_nonneg h.sum_pq_nonneg hN0) hm0.le
    rw [← sq_abs]
    calc |(p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))| ^ 2
        ≤ ((p + q) * nonZeroCount X m ω / (m : ℝ)) ^ 2 := by gcongr
      _ ≤ (p + q) * nonZeroCount X m ω / (m : ℝ) := by nlinarith
  have hdrift_int : Integrable
      (fun ω ↦ ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2) P :=
    (h.memLp_drift 2).integrable_sq
  have hdrift_le :
      ∫ ω, ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2 ∂P ≤
        (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
    calc ∫ ω, ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2 ∂P
        ≤ ∫ ω, (p + q) * nonZeroCount X m ω / (m : ℝ) ∂P :=
          integral_mono_ae hdrift_int
            (((h.integrable_nonZeroCount m).const_mul (p + q)).div_const (m : ℝ)) hdrift_ae
      _ = (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
          rw [integral_div, integral_const_mul]
  have hle : ∫ ω, centeredLastStep p q m X k ω ^ 2 ∂P ≤
      2 * (∫ ω, X k ω ^ 2 ∂P) +
        2 * ∫ ω, ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2 ∂P := by
    calc ∫ ω, centeredLastStep p q m X k ω ^ 2 ∂P
        ≤ ∫ ω, (2 * X k ω ^ 2 +
            2 * ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2) ∂P :=
          integral_mono (h.memLp_centeredLastStep k 2).integrable_sq
            (((h.integrable_step_sq k).const_mul 2).add (hdrift_int.const_mul 2)) fun ω ↦ by
              rw [centeredLastStep_def]
              nlinarith [sq_nonneg (X k ω + (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q)))]
      _ = 2 * (∫ ω, X k ω ^ 2 ∂P) +
            2 * ∫ ω, ((p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ^ 2 ∂P := by
          rw [integral_add ((h.integrable_step_sq k).const_mul 2) (hdrift_int.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hstep := h.integral_step_sq_le_of_initLastMem hm hmk
  calc ∫ ω, centeredLastStep p q m X k ω ^ 2 ∂P
      ≤ 2 * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) +
          2 * ((p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) := by linarith
    _ = 4 * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by ring

/-! ## Main `L²` Remainder Bound, Exact Mean Remainder, and Perturbation Bound -/

private lemma partialSum_sub_linear_eq_sum_centered {n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    partialSum X n ω -
        (1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))) * partialSum X m ω =
      ∑ k ∈ Finset.Ico m n, centeredLastStep p q m X k ω := by
  have hsplit : partialSum X m ω + ∑ k ∈ Finset.Ico m n, X k ω = partialSum X n ω := by
    rw [partialSum_def, partialSum_def]
    exact Finset.sum_range_add_sum_Ico (f := fun k ↦ X k ω) hmn
  simp only [centeredLastStep_def, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hmn]
  rw [← hsplit]; ring

private lemma integral_centered_step_mul_le [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {i j : ℕ} (hmi : m ≤ i) (hij : i ≤ j) :
    ∫ ω, centeredLastStep p q m X i ω * centeredLastStep p q m X j ω ∂P ≤
      (1 / 2 : ℝ) ^ (j - i) * (4 * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) := by
  rw [h.integral_centered_step_mul_of_initLastMem hm hmi hij]
  have hsq0 : 0 ≤ ∫ ω, centeredLastStep p q m X i ω ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc ((p - q) / ((m : ℝ) + 1)) ^ (j - i) * ∫ ω, centeredLastStep p q m X i ω ^ 2 ∂P
      ≤ |((p - q) / ((m : ℝ) + 1)) ^ (j - i)| * ∫ ω, centeredLastStep p q m X i ω ^ 2 ∂P :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hsq0
    _ = |(p - q) / ((m : ℝ) + 1)| ^ (j - i) * ∫ ω, centeredLastStep p q m X i ω ^ 2 ∂P := by
        rw [abs_pow]
    _ ≤ (1 / 2 : ℝ) ^ (j - i) * (4 * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) := by
        gcongr
        · exact h.abs_rho_le_half hm
        · exact h.integral_centered_step_sq_le_of_initLastMem hm hmi

/-- Main `L²` remainder bound for `partialSum X n` under `initLastMem m` relative to the Markov
steady-state linear predictor in `partialSum X m`. -/
lemma integral_partialSum_sub_linear_sq_le_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (partialSum X n ω -
        (1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))) *
          partialSum X m ω) ^ 2 ∂P ≤
      12 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
  let B : ℝ := 4 * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)
  have hB0 : 0 ≤ B := by
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hE0 : 0 ≤ ∫ ω, nonZeroCount X m ω ∂P :=
      integral_nonneg fun ω ↦ nonZeroCount_nonneg X m ω
    have hs0 : 0 ≤ p + q := h.sum_pq_nonneg
    dsimp only [B]; positivity
  have hcov : ∀ i ∈ Finset.Ico m n, ∀ j ∈ Finset.Ico m n,
      ∫ ω, centeredLastStep p q m X i ω * centeredLastStep p q m X j ω ∂P ≤
        (1 / 2 : ℝ) ^ ((i - j) + (j - i)) * B := by
    intro i hi j hj
    rcases le_total i j with hij | hji
    · rw [show (i - j) + (j - i) = j - i by omega]
      exact h.integral_centered_step_mul_le hm (Finset.mem_Ico.mp hi).1 hij
    · have hcomm : (fun ω ↦ centeredLastStep p q m X i ω * centeredLastStep p q m X j ω) =
          (fun ω ↦ centeredLastStep p q m X j ω * centeredLastStep p q m X i ω) := by ext ω; ring
      rw [hcomm, show (i - j) + (j - i) = i - j by omega]
      exact h.integral_centered_step_mul_le hm (Finset.mem_Ico.mp hj).1 hji
  have hexp :
      (fun ω ↦ (partialSum X n ω -
        (1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))) *
          partialSum X m ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.Ico m n, ∑ j ∈ Finset.Ico m n,
        centeredLastStep p q m X i ω * centeredLastStep p q m X j ω := by
    ext ω; rw [partialSum_sub_linear_eq_sum_centered hmn ω, sq, Finset.sum_mul_sum]
  have hint_outer : ∀ i ∈ Finset.Ico m n,
      Integrable (fun ω ↦ ∑ j ∈ Finset.Ico m n,
        centeredLastStep p q m X i ω * centeredLastStep p q m X j ω) P := fun i _ ↦
    integrable_finsetSum (Finset.Ico m n) fun j _ ↦
      (h.memLp_centeredLastStep i 2).integrable_mul (h.memLp_centeredLastStep j 2)
  rw [hexp, integral_finsetSum (Finset.Ico m n) hint_outer]
  calc ∑ i ∈ Finset.Ico m n,
        ∫ ω, (∑ j ∈ Finset.Ico m n,
          centeredLastStep p q m X i ω * centeredLastStep p q m X j ω) ∂P
      = ∑ i ∈ Finset.Ico m n, ∑ j ∈ Finset.Ico m n,
          ∫ ω, centeredLastStep p q m X i ω * centeredLastStep p q m X j ω ∂P :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum (Finset.Ico m n) fun j _ ↦
          (h.memLp_centeredLastStep i 2).integrable_mul (h.memLp_centeredLastStep j 2)
    _ ≤ ∑ i ∈ Finset.Ico m n, ∑ j ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) * B :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hcov i hi j hj
    _ = ∑ i ∈ Finset.Ico m n, (∑ j ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ ((i - j) + (j - i))) * B :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _i ∈ Finset.Ico m n, 3 * B := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right
          (sum_half_pow_symm_le_three (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le) hB0
    _ = 12 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]; dsimp only [B]; ring

/-- Exact expectation of each centered step `k ≥ m` under `initLastMem m`. -/
lemma integral_centered_step_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {k : ℕ} (hmk : m ≤ k) :
    ∫ ω, centeredLastStep p q m X k ω ∂P =
      ((p - q) / ((m : ℝ) + 1)) ^ (k - m) *
        ((p - q) * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
        ∫ ω, partialSum X m ω ∂P := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (m : ℝ) + 1 - (p - q) ≠ 0 := (h.denom_pos hm).ne'
  have hbase : ∫ ω, centeredLastStep p q m X m ω ∂P =
      ((p - q) * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
        ∫ ω, partialSum X m ω ∂P := by
    have hXm : ∫ ω, X m ω ∂P = (p - q) * (∫ ω, partialSum X m ω ∂P) / (m : ℝ) := by
      rw [← integral_condExp (ℱ.le m), integral_congr_ae (h.condExp_step_of_initLastMem_eq hm),
        integral_div, integral_const_mul]
    change ∫ ω, (X m ω - (p - q) * partialSum X m ω / ((m : ℝ) + 1 - (p - q))) ∂P = _
    rw [integral_sub (h.integrable_step m) ((h.memLp_drift 1).integrable le_rfl), hXm,
      integral_div, integral_const_mul]
    field_simp [hm0, hden]; ring
  rw [← integral_condExp (ℱ.le (m + 1)),
    integral_congr_ae (h.condExp_centered_step_iter_of_initLastMem hm le_rfl hmk),
    integral_const_mul, hbase]; ring

/-- Mean remainder bound for `partialSum X n` under `initLastMem m`. -/
lemma abs_integral_partialSum_sub_linear_le_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    |∫ ω, partialSum X n ω ∂P -
        (1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))) *
          ∫ ω, partialSum X m ω ∂P| ≤
      (2 * |p - q| * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
        |∫ ω, partialSum X m ω ∂P| := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (m : ℝ) + 1 - (p - q) := h.denom_pos hm
  have h1a : 0 ≤ 1 - (p - q) := h.one_sub_pq_nonneg
  let α : ℝ := 1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))
  have hmean : ∫ ω, partialSum X n ω ∂P - α * ∫ ω, partialSum X m ω ∂P =
      (∑ k ∈ Finset.Ico m n, ((p - q) / ((m : ℝ) + 1)) ^ (k - m)) *
        (((p - q) * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
          ∫ ω, partialSum X m ω ∂P) := by
    calc ∫ ω, partialSum X n ω ∂P - α * ∫ ω, partialSum X m ω ∂P
        = ∫ ω, (partialSum X n ω - α * partialSum X m ω) ∂P := by
          rw [integral_sub (h.integrable_partialSum n)
            ((h.integrable_partialSum m).const_mul α), integral_const_mul]
      _ = ∫ ω, (∑ k ∈ Finset.Ico m n, centeredLastStep p q m X k ω) ∂P := by
          congr 1; ext ω; exact partialSum_sub_linear_eq_sum_centered hmn ω
      _ = ∑ k ∈ Finset.Ico m n, ∫ ω, centeredLastStep p q m X k ω ∂P :=
          integral_finsetSum (Finset.Ico m n) fun k _ ↦ h.integrable_centeredLastStep k
      _ = ∑ k ∈ Finset.Ico m n, ((p - q) / ((m : ℝ) + 1)) ^ (k - m) *
            (((p - q) * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
              ∫ ω, partialSum X m ω ∂P) := Finset.sum_congr rfl fun k hk ↦ by
            rw [h.integral_centered_step_of_initLastMem hm (Finset.mem_Ico.mp hk).1, mul_assoc]
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsum_le : |∑ k ∈ Finset.Ico m n, ((p - q) / ((m : ℝ) + 1)) ^ (k - m)| ≤ 2 := by
    calc |∑ k ∈ Finset.Ico m n, ((p - q) / ((m : ℝ) + 1)) ^ (k - m)|
        ≤ ∑ k ∈ Finset.Ico m n, |((p - q) / ((m : ℝ) + 1)) ^ (k - m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Ico m n, |(p - q) / ((m : ℝ) + 1)| ^ (k - m) :=
          Finset.sum_congr rfl fun _ _ ↦ abs_pow _ _
      _ ≤ ∑ k ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ (k - m) := Finset.sum_le_sum fun _ _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (h.abs_rho_le_half hm) _
      _ = ∑ d ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ d := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel_left]
      _ ≤ 2 := geom_sum_half_le_two (n - m)
  change |∫ ω, partialSum X n ω ∂P - α * ∫ ω, partialSum X m ω ∂P| ≤ _
  rw [hmean, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg h1a,
    abs_of_pos (mul_pos hm0 hden)]
  have hfac0 : 0 ≤ |p - q| * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q))) *
      |∫ ω, partialSum X m ω ∂P| := by positivity
  calc |∑ k ∈ Finset.Ico m n, ((p - q) / ((m : ℝ) + 1)) ^ (k - m)| *
        (|p - q| * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q))) *
          |∫ ω, partialSum X m ω ∂P|)
      ≤ 2 * (|p - q| * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q))) *
          |∫ ω, partialSum X m ω ∂P|) := mul_le_mul_of_nonneg_right hsum_le hfac0
    _ = (2 * |p - q| * (1 - (p - q)) / ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) *
          |∫ ω, partialSum X m ω ∂P| := by ring

/-- `L²` remainder bound comparing `partialSum X n` under `initLastMem m` to the `initMem m`
linear predictor `((n * (p - q) + m * (1 - (p - q))) / m) * partialSum X m`. -/
lemma integral_partialSum_sub_initMem_linear_sq_le_of_initLastMem [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (partialSum X n ω -
        (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) *
          partialSum X m ω) ^ 2 ∂P ≤
      24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) +
        2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
          ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (m : ℝ) + 1 - (p - q) ≠ 0 := (h.denom_pos hm).ne'
  let α₁ : ℝ := 1 + ((n : ℝ) - (m : ℝ)) * (p - q) / ((m : ℝ) + 1 - (p - q))
  let α₂ : ℝ := ((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)
  let δ : ℝ := ((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
    ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))
  have hcoeff : α₁ - α₂ = -δ := by dsimp only [α₁, α₂, δ]; field_simp [hm0, hden]; ring
  have h1_int : Integrable (fun ω ↦ (partialSum X n ω - α₁ * partialSum X m ω) ^ 2) P :=
    ((h.memLp_partialSum n 2).sub ((h.memLp_partialSum m 2).const_mul α₁)).integrable_sq
  have h2_int : Integrable (fun ω ↦ (partialSum X n ω - α₂ * partialSum X m ω) ^ 2) P :=
    ((h.memLp_partialSum n 2).sub ((h.memLp_partialSum m 2).const_mul α₂)).integrable_sq
  have hm_sq_int : Integrable (fun ω ↦ partialSum X m ω ^ 2) P :=
    (h.memLp_partialSum m 2).integrable_sq
  have hle : ∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P ≤
      2 * (∫ ω, (partialSum X n ω - α₁ * partialSum X m ω) ^ 2 ∂P) +
        2 * δ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by
    calc ∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (partialSum X n ω - α₁ * partialSum X m ω) ^ 2 +
            (2 * δ ^ 2) * partialSum X m ω ^ 2) ∂P :=
          integral_mono h2_int ((h1_int.const_mul 2).add (hm_sq_int.const_mul (2 * δ ^ 2)))
            fun ω ↦ by
              have hsplit : partialSum X n ω - α₂ * partialSum X m ω =
                  (partialSum X n ω - α₁ * partialSum X m ω) + (-δ * partialSum X m ω) := by
                calc partialSum X n ω - α₂ * partialSum X m ω
                    = (partialSum X n ω - α₁ * partialSum X m ω) +
                        (α₁ - α₂) * partialSum X m ω := by ring
                  _ = (partialSum X n ω - α₁ * partialSum X m ω) + (-δ * partialSum X m ω) := by
                      rw [hcoeff]
              rw [hsplit]
              nlinarith [sq_nonneg
                ((partialSum X n ω - α₁ * partialSum X m ω) - (-δ * partialSum X m ω))]
      _ = 2 * (∫ ω, (partialSum X n ω - α₁ * partialSum X m ω) ^ 2 ∂P) +
            2 * δ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by
          rw [integral_add (h1_int.const_mul 2) (hm_sq_int.const_mul (2 * δ ^ 2)),
            integral_const_mul, integral_const_mul]
  have hmain := h.integral_partialSum_sub_linear_sq_le_of_initLastMem hm hmn
  dsimp only [α₁, α₂, δ] at hle ⊢
  calc ∫ ω, (partialSum X n ω -
          (((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)) * partialSum X m ω) ^ 2 ∂P
      ≤ 2 * (12 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) +
          2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by linarith
    _ = 24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) +
          2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by ring

end IsDelayedERWWithMemory

end Papers.arxiv_2110_13497
