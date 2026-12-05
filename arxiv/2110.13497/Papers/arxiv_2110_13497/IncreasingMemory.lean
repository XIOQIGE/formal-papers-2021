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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_13497.ClassicalCLT
public import Papers.arxiv_2110_13497.MartingaleLimits

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Ordinary ERW with Gradually Increasing Memory (Section 3)

This module formalizes Section 3 (Proposition 3.1, Remark 3.1, Theorem 3.1, and Remark 3.2) of
Allan Gut and Ulrich Stadtmüller, "The Elephant random walk with gradually increasing memory", for
a triangular array of ordinary elephant random walks with initial-segment memory `initMem (m n)`
where `m n → ∞` and `m n / n → 0`.

Main contents:
* **Proposition 3.1**: exact mean formulas, mean limits, `O(m / n)` variance relations, and
  variance limits in all three regimes: `proposition_3_1_a` (`0 < p < 3 / 4`),
  `proposition_3_1_b` (`p = 3 / 4`, including multiplicative `1 + O(m / n)`), and
  `proposition_3_1_c` (`3 / 4 < p < 1`, including asymptotic equivalence `~[atTop]`).
* **Remark 3.1**: `remark_3_1` proves `E[S_n] = 0` and `Var[S_n] = n` when `p = 1 / 2` for any
  valid memory profile `mem` and any `n : ℕ`.
* **Theorem 3.1**: convergence in distribution across all three regimes: `theorem_3_1_a`
  (`0 < p < 3 / 4`, including the degenerate case `p = 1 / 2`), `theorem_3_1_b` (`p = 3 / 4`), and
  `theorem_3_1_c` (`3 / 4 < p < 1`, converging to `(2 * p - 1) * L`).
* **Remark 3.2**: `remark_3_2_clt` proves `S_n / √n →_d N(0, 1)` when `p = 1 / 2` for any
  triangular array of valid memory profiles via the martingale difference array CLT, and
  `remark_3_2_prob_zero` proves `S_n * √(m n) / n → 0` in probability when `m n / n → 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Moment, Big-O, and Distributional Transfer Helpers -/

section Helpers

/-- Exact rescaled mean identity for an ordinary ERW with initial memory `initMem m`. -/
private lemma integral_partialSum_mul_div_of_initMem_erw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p a : ℝ} {m n : ℕ} (h : IsERWWithMemory p (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, partialSum X n ω * a / (n : ℝ) ∂P =
      ((2 * p - 1) + 2 * (1 - p) * ((m : ℝ) / (n : ℝ))) *
        ((a / (m : ℝ)) * ∫ ω, partialSum X m ω ∂P) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_div, integral_mul_const, h.integral_partialSum_of_initMem hm hmn]
  field_simp [hm0, hn0]; ring

/-- Exact rescaled variance identity for an ordinary ERW with initial memory `initMem m`. -/
private lemma variance_partialSum_mul_div_of_initMem_erw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p a : ℝ} {m n : ℕ} (h : IsERWWithMemory p (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      ((2 * p - 1) + 2 * (1 - p) * ((m : ℝ) / (n : ℝ))) ^ 2 *
        ((a / (m : ℝ)) ^ 2 * Var[partialSum X m; P]) +
      (a ^ 2 / (n : ℝ)) * (1 - (m : ℝ) / (n : ℝ)) *
        (1 - (2 * p - 1) ^ 2 * ((∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_scale : Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      Var[partialSum X n; P] * (a / (n : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ partialSum X n ω * a / (n : ℝ)) =
        fun ω ↦ partialSum X n ω * (a / (n : ℝ)) := by ext ω; ring
    rw [heq, variance_mul_const]
  have hN : ∫ ω, nonZeroCount X m ω ∂P = (m : ℝ) := by
    rw [integral_congr_ae (h.ae_nonZeroCount_eq m), integral_const]; simp
  rw [hvar_scale, h.variance_partialSum_of_initMem hm hmn, hN]
  field_simp [hm0, hn0]; ring

/-- Elementary bound `E[S_m^2] / m^2 ≤ 1` for any delayed (or ordinary) ERW at `1 ≤ m`. -/
private lemma integral_partialSum_sq_div_sq_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p q r : ℝ} {mem : ℕ → Finset ℕ}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2 ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hall : ∀ᵐ ω ∂P, ∀ k < m, |X k ω| ≤ 1 := by
    have hball : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |X k ω| ≤ 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
    filter_upwards [hball] with ω hω k hk
    exact hω k (Finset.mem_range.mpr hk)
  have hae_le : (fun ω ↦ partialSum X m ω ^ 2) ≤ᵐ[P] fun _ ↦ (m : ℝ) ^ 2 := by
    filter_upwards [hall] with ω hω
    have habs : |partialSum X m ω| ≤ (m : ℝ) := abs_partialSum_le X m ω hω
    rw [← sq_abs]
    nlinarith [abs_nonneg (partialSum X m ω)]
  have hint_le : ∫ ω, partialSum X m ω ^ 2 ∂P ≤ (m : ℝ) ^ 2 := by
    calc ∫ ω, partialSum X m ω ^ 2 ∂P
        ≤ ∫ _ω, (m : ℝ) ^ 2 ∂P :=
          integral_mono_ae (h.memLp_partialSum m 2).integrable_sq (integrable_const _) hae_le
      _ = (m : ℝ) ^ 2 := by simp
  exact (div_le_one (sq_pos_of_pos hm_pos)).mpr hint_le

/-- Algebraic identity `√(m / log m) / m = (√(m * log m))⁻¹` for `1 ≤ m`. -/
private lemma sqrt_div_log_div_eq_inv_sqrt_mul_log {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) / (m : ℝ) =
      (Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))⁻¹ := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le]
    have hs1 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hs2 : Real.sqrt (Real.log (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    rw [div_eq_iff hm_pos.ne', inv_mul_eq_div, div_eq_div_iff hs2 (mul_ne_zero hs1 hs2)]
    calc Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (m : ℝ)))
        = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by ring
      _ = (m : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by rw [Real.mul_self_sqrt hm_pos.le]

/-- Any ERW with initial-segment memory `initMem m` satisfies `1 ≤ m`. -/
private lemma one_le_of_isERWWithMemory_initMem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p : ℝ} {m : ℕ}
    (h : IsERWWithMemory p (initMem m) ℱ X P) : 1 ≤ m := by
  have hne := h.mem_nonempty 1 le_rfl
  rw [initMem_def] at hne
  obtain ⟨j, hj⟩ := hne
  rw [Finset.mem_range] at hj
  omega

/-- Unified `O(m / n)` variance bound and limit transfer for an ordinary ERW with `initMem (m n)`.
-/
private lemma variance_sub_isBigO_and_tendsto_of_initMem_erw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {p V D : ℝ} {m : ℕ → ℕ} {a b d : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n) (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n))
    (h₀ : IsERWWithMemory p fullMem ℱ₀ X₀ P₀)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b n)⁻¹)
    (hd_eq : ∀ᶠ n in atTop, a n ^ 2 / (n : ℝ) = ((m n : ℝ) / (n : ℝ)) * d n)
    (hd_bdd : ∀ᶠ n in atTop, |d n| ≤ D)
    (hvar0 : Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀])
      atTop (𝓝 V)) :
    ((fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ); P n] -
        (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n])
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 * V)) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hvar_bdd : ∀ᶠ n in atTop, Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀] ≤ |V| + 1 := by
    filter_upwards [hvar0.eventually (Metric.ball_mem_nhds V zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub (Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀]) V,
      le_abs_self (Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀])]
  have hratio_le1 : ∀ᶠ n in atTop, (m n : ℝ) / (n : ℝ) ≤ 1 := by
    filter_upwards [hm_pos, hm_le] with n hmp hml
    exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hml)
  let C : ℝ := (4 * |1 - p| * |2 * p - 1| + 4 * (1 - p) ^ 2) * (|V| + 1) + |D|
  have hO : (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ); P n] -
      (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n])
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hm_pos, hm_le, hX, hab, hd_eq, hd_bdd, hvar_bdd, hratio_le1]
      with n hmp hml hXn habn hdn hdb hvb hr1
    set r : ℝ := (m n : ℝ) / (n : ℝ)
    have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hvar_div : Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n] =
        (a n / (m n : ℝ)) ^ 2 * Var[partialSum (X n) (m n); P n] := by
      rw [habn, mul_comm]
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((b n)⁻¹) (partialSum (X n) (m n)) (P n)
    have hvar_eq0 : Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n] =
        Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀] :=
      ((identDistrib_partialSum_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)).comp
        (measurable_id.div_const (b n))).variance_eq
    have hdiff : Var[fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ); P n] -
        (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n] =
        r * ((4 * (1 - p) * (2 * p - 1) + 4 * (1 - p) ^ 2 * r) *
              Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀] +
            d n * (1 - r) * (1 - (2 * p - 1) ^ 2 *
              ((∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2))) := by
      rw [variance_partialSum_mul_div_of_initMem_erw hXn hmp hml, hvar_div, hdn, ← hvar_eq0,
        hvar_div]
      ring
    have hsq_nn : 0 ≤ (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2 :=
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hsq_le1 : (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2 ≤ 1 :=
      integral_partialSum_sq_div_sq_le_one hXn hmp
    have h2p_le1 : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith
    have hfac_abs : |1 - (2 * p - 1) ^ 2 *
        ((∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h1r_abs : |1 - r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc1 : |4 * (1 - p) * (2 * p - 1) + 4 * (1 - p) ^ 2 * r| ≤
        4 * |1 - p| * |2 * p - 1| + 4 * (1 - p) ^ 2 := by
      calc |4 * (1 - p) * (2 * p - 1) + 4 * (1 - p) ^ 2 * r|
          ≤ |4 * (1 - p) * (2 * p - 1)| + |4 * (1 - p) ^ 2 * r| := abs_add_le _ _
        _ = 4 * |1 - p| * |2 * p - 1| + 4 * (1 - p) ^ 2 * r := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (1 - p) ^ 2), abs_of_nonneg hr_nn]
        _ ≤ 4 * |1 - p| * |2 * p - 1| + 4 * (1 - p) ^ 2 := by nlinarith [sq_nonneg (1 - p)]
    have hterm1 : |(4 * (1 - p) * (2 * p - 1) + 4 * (1 - p) ^ 2 * r) *
        Var[fun ω ↦ partialSum X₀ (m n) ω / b n; P₀]| ≤
        (4 * |1 - p| * |2 * p - 1| + 4 * (1 - p) ^ 2) * (|V| + 1) := by
      rw [abs_mul, abs_of_nonneg (variance_nonneg _ _)]
      exact mul_le_mul hc1 hvb (variance_nonneg _ _) (by positivity)
    have hterm2 : |d n * (1 - r) *
        (1 - (2 * p - 1) ^ 2 * ((∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2))| ≤
        |D| := by
      rw [abs_mul, abs_mul]
      have h12 : |d n| * |1 - r| ≤ |D| :=
        (mul_le_mul (hdb.trans (le_abs_self D)) h1r_abs (abs_nonneg _) (abs_nonneg _)).trans_eq
          (mul_one _)
      exact (mul_le_mul h12 hfac_abs (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) hr_nn
  have hbase : Tendsto (fun n : ℕ ↦
      (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / b n; P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 * V)) := by
    refine (hvar0.const_mul ((2 * p - 1) ^ 2)).congr' ?_
    filter_upwards [hX] with n hXn
    congr 1
    exact ((identDistrib_partialSum_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)).comp
      (measurable_id.div_const (b n))).variance_eq.symm
  have hlim := (hO.trans_tendsto hm_ratio).add hbase
  rw [zero_add] at hlim
  exact ⟨hO, hlim.congr fun n ↦ sub_add_cancel _ _⟩

/-- Second-moment Chebyshev / Markov tail bound: `P.real {ω | ε ≤ |Y ω|} ≤ E[Y^2] / ε^2`. -/
private lemma probReal_abs_ge_le_integral_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {ε : ℝ}
    (hY_meas : Measurable Y) (hY_lp : MemLp Y 2 P) (hε : 0 < ε) :
    P.real {ω | ε ≤ |Y ω|} ≤ (∫ ω, Y ω ^ 2 ∂P) / ε ^ 2 := by
  let s : Set Ω := {ω | ε ≤ |Y ω|}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hY_meas)
  have hmul : ε ^ 2 * P.real s ≤ ∫ ω, Y ω ^ 2 ∂P := by
    calc ε ^ 2 * P.real s = ∫ _ω in s, ε ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in s, Y ω ^ 2 ∂P := setIntegral_mono_on
            (integrableOn_const (hs := measure_ne_top P s)) hY_lp.integrable_sq.integrableOn hs
            fun ω hω ↦ by rw [← sq_abs (Y ω)]; nlinarith [abs_nonneg (Y ω), show ε ≤ |Y ω| from hω]
      _ ≤ ∫ ω, Y ω ^ 2 ∂P :=
            setIntegral_le_integral hY_lp.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

/-- Congruence along a filter for convergence in distribution. -/
private lemma tendstoInDistribution_congr_eventually_inc
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (heq : ∀ᶠ i in l, Y i =ᵐ[P i] X i) :
    TendstoInDistribution Y l Z P P' where
  forall_aemeasurable := hY
  aemeasurable_limit := hXZ.aemeasurable_limit
  tendsto := hXZ.tendsto.congr' <| heq.mono fun _ hi ↦
    Subtype.ext (Measure.map_congr hi.symm)

/-- Unified distributional transfer for Theorem 3.1: reduces `S_n * a n / n` for an ordinary ERW
with initial memory `initMem (m n)` to `c n * (S_{m n} / b n)` on a full-memory ERW via the exact
conditional-variance `L²` remainder bound. -/
private lemma tendstoInDistribution_of_initMem_erw_transfer
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {p : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (ha_sq_div : Tendsto (fun n : ℕ ↦ a n ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hab : ∀ n, a n / (m n : ℝ) = (b n)⁻¹)
    (hX : ∀ n, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n))
    (h₀ : IsERWWithMemory p fullMem ℱ₀ X₀ P₀)
    (hZ : TendstoInDistribution
      (fun n ω₀ ↦ ((2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ))) *
        (partialSum X₀ (m n) ω₀ / b n))
      atTop Z (fun _ ↦ P₀) P') :
    TendstoInDistribution (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) atTop Z P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ one_le_of_isERWWithMemory_initMem (hX n)
  let c : ℕ → ℝ := fun n ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ c n * (partialSum (X n) (m n) ω / b n)
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) - A n ω
  have hdecomp : (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) =
      fun n ω ↦ A n ω + W n ω := by
    funext n ω; dsimp only [A, W]; ring
  have hA_id : ∀ n, IdentDistrib (A n) (fun ω₀ ↦ c n * (partialSum X₀ (m n) ω₀ / b n))
      (P n) P₀ := fun n ↦
    (identDistrib_partialSum_of_eq_mem (hX n) h₀ (fun k _ hk ↦ initMem_of_le hk.le)).comp
      ((measurable_id.div_const (b n)).const_mul (c n))
  have hA_dist : TendstoInDistribution A atTop Z P P' :=
    ⟨fun n ↦ (hA_id n).aemeasurable_fst, hZ.aemeasurable_limit,
      hZ.tendsto.congr fun n ↦ Subtype.ext (hA_id n).map_eq.symm⟩
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ by
    have hSm : Measurable (partialSum (X n) (m n)) :=
      ((hX n).stronglyMeasurable_partialSum (m n)).mono ((ℱ n).le (m n)) |>.measurable
    have hSn : Measurable (partialSum (X n) n) :=
      ((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n) |>.measurable
    exact ((hSn.mul_const (a n)).div_const (n : ℝ)).sub ((hSm.div_const (b n)).const_mul (c n))
  have hW_lp : ∀ n, MemLp (W n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_partialSum n 2).mul_const _).mul_const _
    have h2 : MemLp (A n) 2 (P n) := by
      have hdiv : MemLp (fun ω ↦ partialSum (X n) (m n) ω / b n) 2 (P n) := by
        simpa only [div_eq_mul_inv] using ((hX n).memLp_partialSum (m n) 2).mul_const _
      exact hdiv.const_mul (c n)
    exact h1.sub h2
  have hW_L2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      ha_sq_div
    filter_upwards [hm_le] with n hml
    have hmp : 1 ≤ m n := hm_pos n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_eq : (fun ω ↦ W n ω ^ 2) = fun ω ↦
        (a n / (n : ℝ)) ^ 2 *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - (1 - p)) + (m n : ℝ) * (1 - (p - (1 - p)))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) ^ 2 := by
      ext ω
      have hlin : W n ω = (a n / (n : ℝ)) *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - (1 - p)) + (m n : ℝ) * (1 - (p - (1 - p)))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) := by
        dsimp only [W, A, c]
        have hstep : (a n / (n : ℝ)) *
            (((n : ℝ) * (p - (1 - p)) + (m n : ℝ) * (1 - (p - (1 - p)))) / (m n : ℝ)) =
            ((2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ))) * (b n)⁻¹ := by
          rw [← hab n]
          field_simp [hm_pos'.ne', hn_pos'.ne']; ring
        calc partialSum (X n) n ω * a n / (n : ℝ) -
              ((2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ))) *
                (partialSum (X n) (m n) ω / b n)
            = (a n / (n : ℝ)) * partialSum (X n) n ω -
              (((2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ))) * (b n)⁻¹) *
                partialSum (X n) (m n) ω := by ring
          _ = (a n / (n : ℝ)) * partialSum (X n) n ω -
              ((a n / (n : ℝ)) *
                (((n : ℝ) * (p - (1 - p)) + (m n : ℝ) * (1 - (p - (1 - p)))) / (m n : ℝ))) *
                partialSum (X n) (m n) ω := by rw [← hstep]
          _ = _ := by ring
      rw [hlin, mul_pow]
    have hN : ∫ ω, nonZeroCount (X n) (m n) ω ∂P n = (m n : ℝ) := by
      rw [integral_congr_ae ((hX n).ae_nonZeroCount_eq (m n)), integral_const]; simp
    rw [hW_eq, integral_const_mul,
      (hX n).integral_sub_condExp_partialSum_sq_of_initMem hmp hml, hN]
    have hfac1 : (p + (1 - p)) * (m n : ℝ) / (m n : ℝ) -
        (p - (1 - p)) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2 ≤ 1 := by
      have h1 : (p + (1 - p)) * (m n : ℝ) / (m n : ℝ) = 1 := by field_simp [hm_pos'.ne']; ring
      have hnn : 0 ≤ (p - (1 - p)) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) /
          (m n : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
      linarith
    have hnm_nn : 0 ≤ (n : ℝ) - (m n : ℝ) := by
      have : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hml
      linarith
    have hnm_le : (n : ℝ) - (m n : ℝ) ≤ (n : ℝ) := by linarith [hm_pos']
    calc (a n / (n : ℝ)) ^ 2 * (((n : ℝ) - (m n : ℝ)) *
          ((p + (1 - p)) * (m n : ℝ) / (m n : ℝ) -
            (p - (1 - p)) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2))
        ≤ (a n / (n : ℝ)) ^ 2 * (((n : ℝ) - (m n : ℝ)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac1 hnm_nn) (sq_nonneg _)
      _ ≤ (a n / (n : ℝ)) ^ 2 * (n : ℝ) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hnm_le (sq_nonneg _)
      _ = a n ^ 2 / (n : ℝ) := by field_simp [hn_pos'.ne']
  rw [hdecomp]
  refine hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hW_meas n).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hW_L2.div_const (ε ^ 2))
  simpa [Real.norm_eq_abs] using probReal_abs_ge_le_integral_sq_div (hW_meas n) (hW_lp n) hε

end Helpers

/-! ## Section 2: Proposition 3.1 (Moment and Variance Asymptotics) -/

section Proposition31

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p : ℝ} {m : ℕ → ℕ}

/-- **Proposition 3.1(a)** (`0 < p < 3 / 4`): exact mean identity, mean limit `0`,
`O(m / n)` variance approximation, and variance limit `(2 * p - 1) ^ 2 / (3 - 4 * p)`. -/
theorem proposition_3_1_a
    (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n =
        (2 * p - 1) * (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) +
        2 * (1 - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    ((fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n] -
          (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ); P n])
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 / (3 - 4 * p))) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p hp0.le (by linarith)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop, Real.sqrt (m n : ℝ) / (m n : ℝ) = (Real.sqrt (m n : ℝ))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
    rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n =
        (2 * p - 1) * (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) +
        2 * (1 - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) := by
    filter_upwards [hm_pos, hm_le, hX, hab] with n hmp hml hXn habn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn hmp hml, integral_div, habn, inv_mul_eq_div]
    ring
  have hmean : Tendsto (fun n : ℕ ↦
      ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n) atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ)))
        atTop (𝓝 (2 * p - 1)) := by
      simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (2 * (1 - p))))
    have hmean0 := (tendsto_integral_partialSum_div_sqrt_erw_subcrit h₀ hp0 hp34).comp hm_top
    have hprod := hcoeff.mul hmean0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hid, hX] with n hni hXn
    rw [hni, integral_div,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]; ring
  have hvar0 : Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt (m n : ℝ); P₀])
      atTop (𝓝 (1 / (3 - 4 * p))) := by
    refine ((tendsto_variance_partialSum_div_erw_subcrit h₀ hp0 hp34).comp hm_top).congr' ?_
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv : Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt (m n : ℝ); P₀] =
        Var[partialSum X₀ (m n); P₀] * ((Real.sqrt (m n : ℝ))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((Real.sqrt (m n : ℝ))⁻¹) (partialSum X₀ (m n)) P₀
    dsimp only [Function.comp_apply]
    rw [hv, inv_pow, Real.sq_sqrt hm_pos'.le, div_eq_mul_inv]
  have hd_eq : ∀ᶠ n in atTop,
      Real.sqrt (m n : ℝ) ^ 2 / (n : ℝ) = ((m n : ℝ) / (n : ℝ)) * 1 := by
    filter_upwards with n
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_one]
  obtain ⟨hO, hvar⟩ := variance_sub_isBigO_and_tendsto_of_initMem_erw (D := 1)
    hp0.le (by linarith) hm_le hm_top hm_ratio hX h₀ hab hd_eq
    (Eventually.of_forall fun _ ↦ by norm_num) hvar0
  rw [mul_one_div] at hvar
  exact ⟨hid, hmean, hO, hvar⟩

/-- **Proposition 3.1(b)** (`p = 3 / 4`): exact mean identity, mean limit `0`, additive and
multiplicative `O(m / n)` variance approximations, and variance limit `1 / 4`. -/
theorem proposition_3_1_b
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory (3 / 4) (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n =
        (1 / 2) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) +
        (1 / 2) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦
        ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    ((fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n] -
        (1 / 4) * Var[fun ω ↦ partialSum (X n) (m n) ω /
          Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P n])
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    ((fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n] /
        ((1 / 4) * Var[fun ω ↦ partialSum (X n) (m n) ω /
          Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P n]) - 1)
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
      atTop (𝓝 (1 / 4)) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop,
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (m n : ℝ) =
        (Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹ :=
    hm_pos.mono fun _ hmp ↦ sqrt_div_log_div_eq_inv_sqrt_mul_log hmp
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n =
        (1 / 2) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) +
        (1 / 2) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) := by
    filter_upwards [hm_pos, hm_le, hX, hab] with n hmp hml hXn habn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn hmp hml, integral_div, habn, inv_mul_eq_div]
    ring
  have hmean : Tendsto (fun n : ℕ ↦
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2) * ((m n : ℝ) / (n : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 / 2 : ℝ)))
    have hmean0 := (tendsto_integral_partialSum_div_erw_crit h₀).comp hm_top
    have hprod := hcoeff.mul hmean0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hid, hX] with n hni hXn
    rw [hni, integral_div,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]; ring
  have hvar0 : Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ partialSum X₀ (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P₀])
      atTop (𝓝 1) := by
    refine ((tendsto_variance_partialSum_div_erw_crit h₀).comp hm_top).congr' ?_
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hv : Var[fun ω ↦ partialSum X₀ (m n) ω /
        Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P₀] =
        Var[partialSum X₀ (m n); P₀] * ((Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹)
          (partialSum X₀ (m n)) P₀
    dsimp only [Function.comp_apply]
    rw [hv, inv_pow, Real.sq_sqrt (mul_nonneg hm_pos'.le hlog_pos.le), div_eq_mul_inv]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hd_eq : ∀ᶠ n in atTop,
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) ^ 2 / (n : ℝ) =
        ((m n : ℝ) / (n : ℝ)) * (Real.log (m n : ℝ))⁻¹ := by
    filter_upwards [hm2] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    rw [Real.sq_sqrt (div_nonneg hm_pos'.le hlog_pos.le)]
    ring
  have hd_bdd : ∀ᶠ n in atTop, |(Real.log (m n : ℝ))⁻¹| ≤ 1 := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hn
  obtain ⟨hO, hvar⟩ := variance_sub_isBigO_and_tendsto_of_initMem_erw (D := 1)
    (by norm_num) (by norm_num) hm_le hm_top hm_ratio hX h₀ hab hd_eq hd_bdd hvar0
  have hquarter : (2 * (3 / 4 : ℝ) - 1) ^ 2 = 1 / 4 := by norm_num
  rw [hquarter] at hO hvar
  rw [mul_one] at hvar
  have hO_mult : (fun n : ℕ ↦
      Var[fun ω ↦ partialSum (X n) n ω *
        Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n] /
      ((1 / 4) * Var[fun ω ↦ partialSum (X n) (m n) ω /
        Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P n]) - 1)
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
    obtain ⟨C, hC⟩ := hO.bound
    have hden_ge : ∀ᶠ n in atTop, (1 / 8 : ℝ) ≤
        (1 / 4) * Var[fun ω ↦ partialSum (X n) (m n) ω /
          Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P n] := by
      filter_upwards [hvar0.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hX]
        with n hn hXn
      have heq :=
        ((identDistrib_partialSum_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)).comp
          (measurable_id.div_const (Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ))))).variance_eq
      dsimp only [Function.comp_def, id_eq] at heq; rw [heq]; linarith
    refine IsBigO.of_bound (8 * C) ?_
    filter_upwards [hC, hden_ge] with n hCn hdn
    set vn : ℝ := Var[fun ω ↦ partialSum (X n) n ω *
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n]
    set vm : ℝ := (1 / 4) * Var[fun ω ↦ partialSum (X n) (m n) ω /
      Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)); P n]
    have hdn_pos : 0 < vm := by linarith
    rw [Real.norm_eq_abs] at hCn ⊢
    rw [div_sub_one hdn_pos.ne', abs_div, abs_of_pos hdn_pos, div_le_iff₀ hdn_pos]
    have hC_nn : 0 ≤ C * ‖(m n : ℝ) / (n : ℝ)‖ := (abs_nonneg _).trans hCn
    calc |vn - vm| ≤ C * ‖(m n : ℝ) / (n : ℝ)‖ := hCn
      _ = 8 * (C * ‖(m n : ℝ) / (n : ℝ)‖) * (1 / 8) := by ring
      _ ≤ 8 * (C * ‖(m n : ℝ) / (n : ℝ)‖) * vm := mul_le_mul_of_nonneg_left hdn (by linarith)
      _ = 8 * C * ‖(m n : ℝ) / (n : ℝ)‖ * vm := by ring
  exact ⟨hid, hmean, hO, hO_mult, hvar⟩

/-- **Proposition 3.1(c)** (`3 / 4 < p < 1`): exact mean identity, mean limit
`(2 * p - 1) * E[L]`, `O(m / n)` variance approximation, variance limit `(2 * p - 1) ^ 2 * Var[L]`,
and asymptotic equivalence `~[atTop]`. -/
theorem proposition_3_1_c
    (hp34 : 3 / 4 < p) (hp1 : p < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n =
        (2 * p - 1) * (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (2 * p - 1) ∂P n) +
        2 * (1 - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (2 * p - 1) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
      atTop (𝓝 ((2 * p - 1) * ((2 * p - 1) / Real.Gamma (2 * p)))) ∧
    ((fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n] -
          (2 * p - 1) ^ 2 * Var[fun ω ↦ partialSum (X n) (m n) ω / (m n : ℝ) ^ (2 * p - 1); P n])
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      atTop (𝓝 ((2 * p - 1) ^ 2 *
        (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
          (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2))) ∧
    ((fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      ~[atTop]
      (fun _ : ℕ ↦ (2 * p - 1) ^ 2 *
        (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
          (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2))) := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p (by linarith) hp1.le
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hab : ∀ᶠ n in atTop,
      (m n : ℝ) ^ (2 * (1 - p)) / (m n : ℝ) = ((m n : ℝ) ^ (2 * p - 1))⁻¹ := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
    congr 1; ring
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n =
        (2 * p - 1) * (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (2 * p - 1) ∂P n) +
        2 * (1 - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (2 * p - 1) ∂P n) := by
    filter_upwards [hm_pos, hm_le, hX, hab] with n hmp hml hXn habn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn hmp hml, integral_div, habn, inv_mul_eq_div]
    ring
  have hmean : Tendsto (fun n : ℕ ↦
      ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
      atTop (𝓝 ((2 * p - 1) * ((2 * p - 1) / Real.Gamma (2 * p)))) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ)))
        atTop (𝓝 (2 * p - 1)) := by
      simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (2 * (1 - p))))
    have hmean0 := (tendsto_integral_partialSum_div_erw_supercrit h₀ hp34).comp hm_top
    refine (hcoeff.mul hmean0).congr' ?_
    filter_upwards [hid, hX] with n hni hXn
    rw [hni, integral_div,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]
    rw [integral_div]; ring
  have hvar0 := (tendsto_variance_partialSum_div_erw_supercrit h₀ hp34).comp hm_top
  have hd_eq : ∀ᶠ n in atTop,
      ((m n : ℝ) ^ (2 * (1 - p))) ^ 2 / (n : ℝ) =
        ((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (3 - 4 * p) := by
    filter_upwards [hm_pos] with n hmp
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_mul_natCast hm_pos'.le, div_mul_eq_mul_div,
      mul_comm (m n : ℝ) ((m n : ℝ) ^ (3 - 4 * p)), ← Real.rpow_add_one hm_pos'.ne']
    congr 2; push_cast; ring
  have hd_bdd : ∀ᶠ n in atTop, |(m n : ℝ) ^ (3 - 4 * p)| ≤ 1 := by
    filter_upwards [hm_pos] with n hmp
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr hmp
    rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  obtain ⟨hO, hvar⟩ := variance_sub_isBigO_and_tendsto_of_initMem_erw (D := 1)
    (by linarith) hp1.le hm_le hm_top hm_ratio hX h₀ hab hd_eq hd_bdd hvar0
  have hlim_pos : 0 < (2 * p - 1) ^ 2 *
      (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2) :=
    mul_pos (sq_pos_of_pos (by linarith)) (erw_supercrit_limit_variance_pos hp34 hp1)
  have hequiv : (fun n : ℕ ↦
      Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      ~[atTop]
      (fun _ : ℕ ↦ (2 * p - 1) ^ 2 *
        (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
          (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2)) :=
    (isEquivalent_const_iff_tendsto hlim_pos.ne').mpr hvar
  exact ⟨hid, hmean, hO, hvar, hequiv⟩

end Proposition31

/-! ## Section 3: Remark 3.1 (Symmetric Case `p = 1 / 2`) -/

section Remark31

/-- **Remark 3.1**: when `p = 1 / 2`, an ordinary ERW with any valid memory profile `mem` has
zero mean and variance `n` at every step `n : ℕ`. -/
theorem remark_3_1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsERWWithMemory (1 / 2) mem ℱ X P) (n : ℕ) :
    ∫ ω, partialSum X n ω ∂P = 0 ∧ Var[partialSum X n; P] = (n : ℝ) := by
  have hce_zero : ∀ k, 1 ≤ k → P[X k | ℱ k] =ᵐ[P] 0 := fun k hk ↦ by
    filter_upwards [h.condExp_step k hk] with ω hω
    rw [hω]; norm_num
  have hint_step : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h.integral_zero]; norm_num
    · rw [← integral_condExp (ℱ.le k), integral_congr_ae (hce_zero k hk)]; simp
  have hmean : ∫ ω, partialSum X n ω ∂P = 0 := by
    simp_rw [partialSum_def]
    rw [integral_finsetSum _ fun k _ ↦ h.integrable_step k]
    simp [hint_step]
  have hsq : ∀ k, ∫ ω, partialSum X k ω ^ 2 ∂P = (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcross : ∫ ω, partialSum X k ω * X k ω ∂P = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hpull : P[partialSum X k * X k | ℱ k] =ᵐ[P] 0 := by
            filter_upwards [condExp_mul_of_stronglyMeasurable_left
              (h.stronglyMeasurable_partialSum k)
              ((h.memLp_partialSum k 2).integrable_mul (h.memLp_step k 2))
              (h.integrable_step k), hce_zero k hk] with ω h1 h2
            simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
            rw [h1, h2, mul_zero]
          change ∫ ω, (partialSum X k * X k) ω ∂P = 0
          rw [← integral_condExp (ℱ.le k), integral_congr_ae hpull]; simp
      have hXk2 : ∫ ω, X k ω ^ 2 ∂P = 1 := by
        rw [integral_congr_ae (h.ae_sq_eq_one k), integral_const]; simp
      have hexp : (fun ω ↦ partialSum X (k + 1) ω ^ 2) = fun ω ↦
          (partialSum X k ω ^ 2 + 2 * (partialSum X k ω * X k ω)) + X k ω ^ 2 := by
        ext ω; rw [partialSum_succ]; ring
      have hi1 : Integrable (fun ω ↦ partialSum X k ω ^ 2) P :=
        (h.memLp_partialSum k 2).integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * (partialSum X k ω * X k ω)) P :=
        ((h.memLp_partialSum k 2).integrable_mul (h.memLp_step k 2)).const_mul 2
      have hi12 : Integrable
          (fun ω ↦ partialSum X k ω ^ 2 + 2 * (partialSum X k ω * X k ω)) P := hi1.add hi2
      rw [hexp, integral_add hi12 (h.integrable_step_sq k), integral_add hi1 hi2,
        integral_const_mul, ih, hcross, hXk2, Nat.cast_succ]
      ring
  have hvar : Var[partialSum X n; P] = (n : ℝ) := by
    rw [variance_eq_sub (h.memLp_partialSum n 2)]
    simp only [Pi.pow_apply, hsq n, hmean, zero_pow two_ne_zero, sub_zero]
  exact ⟨hmean, hvar⟩

end Remark31

/-! ## Section 4: Theorem 3.1 (Limit Distributions in All Three Regimes) -/

section Theorem31

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p : ℝ} {m : ℕ → ℕ}

/-- **Theorem 3.1(a)** (`0 < p < 3 / 4`, including `p = 1 / 2`):
`S_n * √(m n) / n →_d N(0, (2 * p - 1) ^ 2 / (3 - 4 * p))`. -/
theorem theorem_3_1_a
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n))
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(2 * p - 1) ^ 2 / (3 - 4 * p),
        div_nonneg (sq_nonneg _) (by linarith)⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ)) atTop Z P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ one_le_of_isERWWithMemory_initMem (hX n)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p hp0.le (by linarith)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  let v₀ : ℝ≥0 := NNReal.mk (1 / (3 - 4 * p)) (div_nonneg zero_le_one (by linarith))
  have hclt0 := tendstoInDistribution_erw_subcrit_id h₀ hp0 hp34
  have hclt_m : TendstoInDistribution
      (fun n ω₀ ↦ partialSum X₀ (m n) ω₀ / Real.sqrt (m n : ℝ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₀) (gaussianReal 0 v₀) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (m n), hclt0.aemeasurable_limit, hclt0.tendsto.comp hm_top⟩
  have hc : Tendsto (fun n : ℕ ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * p - 1)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (2 * (1 - p))))
  have hv_eq : NNReal.mk ((2 * p - 1) ^ 2) (sq_nonneg _) * v₀ =
      ⟨(2 * p - 1) ^ 2 / (3 - 4 * p), div_nonneg (sq_nonneg _) (by linarith)⟩ := by
    apply Subtype.ext
    change (2 * p - 1) ^ 2 * (1 / (3 - 4 * p)) = (2 * p - 1) ^ 2 / (3 - 4 * p)
    ring
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hclt_m
    (HasLaw.id (μ := gaussianReal 0 v₀)) hc (hv_eq.symm ▸ hZ)
  refine tendstoInDistribution_of_initMem_erw_transfer hm_le ?_ ?_ hX h₀ hscaled
  · exact hm_ratio.congr fun n ↦ by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  · intro n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm_pos n; omega)
    have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
    rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]

/-- **Theorem 3.1(b)** (`p = 3 / 4`):
`S_n * √(m n / log (m n)) / n →_d N(0, 1 / 4)`. -/
theorem theorem_3_1_b
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory (3 / 4) (initMem (m n)) (ℱ n) (X n) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨1 / 4, by norm_num⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ))
      atTop Z P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ one_le_of_isERWWithMemory_initMem (hX n)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hclt0 := tendstoInDistribution_erw_crit_id h₀
  have hclt_m : TendstoInDistribution
      (fun n ω₀ ↦ partialSum X₀ (m n) ω₀ / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (m n), hclt0.aemeasurable_limit, hclt0.tendsto.comp hm_top⟩
  have hc : Tendsto (fun n : ℕ ↦
      (2 * (3 / 4 : ℝ) - 1) + 2 * (1 - 3 / 4) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_const_nhds (x := (2 * (3 / 4 : ℝ) - 1))).add
      (hm_ratio.const_mul (2 * (1 - (3 / 4 : ℝ))))
    simpa [show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num] using h1
  have hv_eq : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) =
      ⟨1 / 4, by norm_num⟩ := by
    apply Subtype.ext; change (1 / 2 : ℝ) ^ 2 * 1 = 1 / 4; norm_num
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hclt_m
    (HasLaw.id (μ := gaussianReal 0 1)) hc (hv_eq.symm ▸ hZ)
  have ha_sq_div : Tendsto (fun n : ℕ ↦
      Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    refine (hm_ratio.div_atTop hlog_top).congr' ?_
    filter_upwards [hm_top.eventually (eventually_ge_atTop 2)] with n hm2n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    rw [Real.sq_sqrt (div_nonneg hm_pos'.le hlog_pos.le)]; ring
  refine tendstoInDistribution_of_initMem_erw_transfer hm_le ha_sq_div
    (fun n ↦ sqrt_div_log_div_eq_inv_sqrt_mul_log (hm_pos n)) hX h₀ hscaled

/-- **Theorem 3.1(c)** (`3 / 4 < p < 1`): for any full-memory ERW `(X', P')` with superdiffusive
limit `L = superdiffusiveLimit p (1 - p) 0 ℱ' X' P'`,
`S_n * (m n) ^ (2 * (1 - p)) / n →_d (2 * p - 1) * L`. -/
theorem theorem_3_1_c
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → ℝ}
    (hp34 : 3 / 4 < p)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n))
    (h' : IsERWWithMemory p fullMem ℱ' X' P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ))
      atTop (fun ω' ↦ (2 * p - 1) * superdiffusiveLimit p (1 - p) 0 ℱ' X' P' ω') P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ one_le_of_isERWWithMemory_initMem (hX n)
  have hae : ∀ᵐ ω' ∂P', Tendsto (fun n : ℕ ↦ partialSum X' (m n) ω' / (m n : ℝ) ^ (2 * p - 1))
      atTop (𝓝 (superdiffusiveLimit p (1 - p) 0 ℱ' X' P' ω')) := by
    filter_upwards [ae_tendsto_superdiffusiveLimit h' (by linarith) (by norm_num)] with ω' hω'
    have hcomp := hω'.comp hm_top
    simpa only [Function.comp_def, show p - (1 - p) = 2 * p - 1 by ring] using hcomp
  have hdist0 : TendstoInDistribution
      (fun n ω' ↦ partialSum X' (m n) ω' / (m n : ℝ) ^ (2 * p - 1))
      atTop (superdiffusiveLimit p (1 - p) 0 ℱ' X' P') (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (((h'.stronglyMeasurable_partialSum (m n)).mono
        (ℱ'.le (m n))).aemeasurable).div_const _)
      (memLp_superdiffusiveLimit h' (by linarith) (by norm_num)).aestronglyMeasurable.aemeasurable
      hae
  have hc : Tendsto (fun n : ℕ ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * p - 1)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (2 * (1 - p))))
  have hscaled := tendstoInDistribution_mul_const_of_tendsto hdist0 hc
  have ha_sq_div : Tendsto (fun n : ℕ ↦ ((m n : ℝ) ^ (2 * (1 - p))) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
    have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 - 4 * p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 4 * p - 3)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hprod := hm_ratio.mul hpow_neg
    rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm_pos n; omega)
    rw [← Real.rpow_mul_natCast hm_pos'.le, div_mul_eq_mul_div,
      mul_comm (m n : ℝ) ((m n : ℝ) ^ (3 - 4 * p)), ← Real.rpow_add_one hm_pos'.ne']
    congr 2; push_cast; ring
  refine tendstoInDistribution_of_initMem_erw_transfer hm_le ha_sq_div ?_ hX h' hscaled
  intro n
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm_pos n; omega)
  rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
  congr 1; ring

end Theorem31

/-! ## Section 5: Remark 3.2 (CLT and Convergence in Probability at `p = 1 / 2`) -/

section Remark32

/-- **Remark 3.2 (CLT)**: when `p = 1 / 2`, `S_n / √n →_d N(0, 1)` for any triangular array of
ordinary ERWs with arbitrary valid memory profiles `mem n`. -/
theorem remark_3_2_clt
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {mem : ℕ → ℕ → Finset ℕ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hX : ∀ n, IsERWWithMemory (1 / 2) (mem n) (ℱ n) (X n) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ)) atTop Z P P' := by
  let ξ : (n : ℕ) → ℕ → Ω n → ℝ :=
    fun n j ω ↦ if j = 0 then 0 else X n j ω / Real.sqrt (n : ℝ)
  have hmda : IsMartingaleDiffArray ξ ℱ id P := isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
    by_cases hj : j = 0
    · subst hj
      simp only [ξ, ↓reduceIte]
      exact ⟨stronglyMeasurable_const, memLp_const 0, integrable_const 0,
        EventuallyEq.of_eq condExp_zero⟩
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have hξ_eq : ξ n j = fun ω ↦ X n j ω / Real.sqrt (n : ℝ) := by
        ext ω; simp [ξ, hj]
      rw [hξ_eq]
      refine ⟨by simpa only [div_eq_mul_inv] using ((hX n).adapted j).mul_const _,
        by simpa only [div_eq_mul_inv] using ((hX n).memLp_step j 2).mul_const _,
        ((hX n).integrable_step j).div_const _, ?_⟩
      have hce0 : (P n)[X n j | ℱ n j] =ᵐ[P n] 0 := by
        filter_upwards [(hX n).condExp_step j hj1] with ω hω
        rw [hω]; norm_num
      have hdiv_smul : (fun ω ↦ X n j ω / Real.sqrt (n : ℝ)) =
          ((Real.sqrt (n : ℝ))⁻¹) • X n j := by
        ext ω; simp [div_eq_mul_inv, mul_comm]
      rw [hdiv_smul]
      filter_upwards [condExp_smul ((Real.sqrt (n : ℝ))⁻¹) (X n j) (ℱ n j), hce0] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, mul_zero]
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp tendsto_natCast_atTop_atTop) ((max b 0) ^ 2)
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans
        ((Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg n)).mpr (hN n hn))⟩
  have hM_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    hsqrt_top.inv_tendsto_atTop
  have hbdd : ∀ n, ∀ j < id n, ∀ᵐ ω ∂P n, |ξ n j ω| ≤ (Real.sqrt (n : ℝ))⁻¹ := fun n j _ ↦ by
    by_cases hj : j = 0
    · subst hj
      exact Eventually.of_forall fun _ ↦ by simp [ξ, inv_nonneg.mpr (Real.sqrt_nonneg _)]
    · filter_upwards [(hX n).ae_abs_step_le_one j] with ω hω
      simp only [ξ, hj, ↓reduceIte, div_eq_mul_inv, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc |X n j ω| * (Real.sqrt (n : ℝ))⁻¹ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hω (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (n : ℝ))⁻¹ := one_mul _
  have hV_l1 : Tendsto
      (fun n ↦ ∫ ω, |rowPredictableQuadVar ξ ℱ id P n ω - ((1 : ℝ≥0) : ℝ)| ∂P n)
      atTop (𝓝 0) := by
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : (P n)[fun ω' ↦ ξ n 0 ω' ^ 2 | ℱ n 0] =ᵐ[P n] fun _ ↦ (0 : ℝ) := by
      have hz : (fun ω' ↦ ξ n 0 ω' ^ 2) = (0 : Ω n → ℝ) := by ext ω'; simp [ξ]
      rw [hz]; exact EventuallyEq.of_eq condExp_zero
    have hterm : ∀ j ∈ Finset.Ico 1 n,
        (P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j] =ᵐ[P n] fun _ ↦ ((n : ℝ))⁻¹ := fun j hj ↦ by
      have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      have hae_sq : (fun ω' ↦ ξ n j ω' ^ 2) =ᵐ[P n] fun _ ↦ ((n : ℝ))⁻¹ := by
        filter_upwards [(hX n).ae_sq_eq_one j] with ω' hω'
        simp only [ξ, hj0, ↓reduceIte, div_pow, hω', Real.sq_sqrt (Nat.cast_nonneg _), one_div]
      exact (condExp_congr_ae hae_sq).trans
        (EventuallyEq.of_eq (condExp_const ((ℱ n).le j) ((n : ℝ))⁻¹))
    have hall : ∀ᵐ ω ∂P n, ∀ j ∈ Finset.Ico 1 n,
        (P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j] ω = ((n : ℝ))⁻¹ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hterm
    have hae_abs : (fun ω ↦ |rowPredictableQuadVar ξ ℱ id P n ω - ((1 : ℝ≥0) : ℝ)|) =ᵐ[P n]
        fun _ ↦ ((n : ℝ))⁻¹ := by
      filter_upwards [h0, hall] with ω hω0 hω
      rw [rowPredictableQuadVar_def]
      dsimp only [id_eq]
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn,
        Nat.Ico_succ_singleton, Finset.sum_singleton, hω0, zero_add,
        Finset.sum_congr rfl hω, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_one, NNReal.coe_one]
      have hcalc : ((n : ℝ) - 1) * ((n : ℝ))⁻¹ - 1 = -((n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne']; ring
      rw [hcalc, abs_neg, abs_of_pos (inv_pos.mpr hn_pos)]
    rw [integral_congr_ae hae_abs, integral_const]; simp
  have hsum_clt := hmda.tendstoInDistribution_sum_of_tendsto_l1 hM_zero hbdd hV_l1 hZ
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ X n 0 ω / Real.sqrt (n : ℝ)
  have hW_aem : ∀ n, AEMeasurable (W n) (P n) := fun n ↦
    ((hX n).stronglyMeasurable_step 0).aemeasurable.div_const _
  have hW_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖W n ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hM_zero.eventually (gt_mem_nhds hε)] with n hn
    have hnull : P n {ω | ε ≤ ‖W n ω‖} = 0 := by
      rw [show {ω | ε ≤ ‖W n ω‖} = {ω | ¬ ‖W n ω‖ < ε} by ext; simp [not_lt]]
      refine ae_iff.mp ?_
      filter_upwards [(hX n).ae_abs_step_le_one 0] with ω hX0
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
      calc |X n 0 ω| * (Real.sqrt (n : ℝ))⁻¹ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hX0 (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (n : ℝ))⁻¹ := one_mul _
        _ < ε := hn
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  have hadd := hsum_clt.add_of_tendstoInMeasure_zero hW_aem hW_prob
  refine tendstoInDistribution_congr_eventually_inc hadd
    (fun n ↦ (((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n)).aemeasurable.div_const _)
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only [id_eq, W]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn,
    Nat.Ico_succ_singleton, Finset.sum_singleton]
  have h0 : ξ n 0 ω = 0 := by simp [ξ]
  have hrest : ∑ j ∈ Finset.Ico 1 n, ξ n j ω =
      (∑ j ∈ Finset.Ico 1 n, X n j ω) / Real.sqrt (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
    simp [ξ, hj0]
  rw [h0, zero_add, hrest, ← add_div, partialSum_def, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn, Nat.Ico_succ_singleton,
    Finset.sum_singleton, add_comm]

/-- **Remark 3.2 (convergence to `0` in probability)**: when `p = 1 / 2` and `m n / n → 0`,
`S_n * √(m n) / n → 0` in probability for any triangular array of valid memory profiles `mem n`. -/
theorem remark_3_2_prob_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {mem : ℕ → ℕ → Finset ℕ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ}
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory (1 / 2) (mem n) (ℱ n) (X n) (P n)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦
        (P n).real {ω | ε ≤ |partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ)|})
      atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hm_ratio.div_const (ε ^ 2))
  filter_upwards [eventually_ge_atTop 1, hX] with n hn hXn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y : Ω n → ℝ := fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ)
  have hY_meas : Measurable Y :=
    ((((hXn.stronglyMeasurable_partialSum n).mono ((ℱ n).le n)).measurable).mul_const _).div_const _
  have hY_lp : MemLp Y 2 (P n) := by
    simpa only [Y, div_eq_mul_inv] using
      ((hXn.memLp_partialSum n 2).mul_const _).mul_const _
  have hY_sq : ∫ ω, Y ω ^ 2 ∂P n = (m n : ℝ) / (n : ℝ) := by
    obtain ⟨hmean, hvar⟩ := remark_3_1 hXn n
    have hS_sq : ∫ ω, partialSum (X n) n ω ^ 2 ∂P n = (n : ℝ) := by
      rw [variance_eq_sub (hXn.memLp_partialSum n 2)] at hvar
      simp only [Pi.pow_apply, hmean, zero_pow two_ne_zero, sub_zero] at hvar
      exact hvar
    have heq : (fun ω ↦ Y ω ^ 2) =
        fun ω ↦ ((Real.sqrt (m n : ℝ) / (n : ℝ)) ^ 2) * partialSum (X n) n ω ^ 2 := by
      ext ω; dsimp only [Y]; ring
    rw [heq, integral_const_mul, hS_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [hn_pos.ne']
  exact (probReal_abs_ge_le_integral_sq_div hY_meas hY_lp hε).trans_eq (by rw [hY_sq])

end Remark32

end Papers.arxiv_2110_13497
