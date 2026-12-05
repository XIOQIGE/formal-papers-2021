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
public import Papers.arxiv_2110_13497.DelayedMomentsAndZeros
public import Papers.arxiv_2110_13497.ProportionalMemory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Papers.arxiv_2110_13497.LastStepCore

/-!
# Genuine-Carrier Counterexamples to Source-Paper Discrepancies

This module proves genuine-carrier disproofs (constructed via `exists_isDelayedERWWithMemory` and
`exists_isERWWithMemory` under all standing and local hypotheses of Allan Gut and Ulrich
Stadtmüller, "The Elephant random walk with gradually increasing memory") for every false literal
statement in Sections 4, 5, and 6:

* `disproof_proposition_4_1_a_var`, `disproof_proposition_4_1_b_var`,
  `disproof_proposition_4_1_c_var`: variance discrepancies in Proposition 4.1(a)–(c).
* `disproof_remark_4_1`: unrepaired `S_n / √n` variance claim in Remark 4.1 when `p = q`.
* `disproof_theorem_4_1_a`, `disproof_theorem_4_1_b`, `disproof_remark_4_2`: non-degenerate
  Gaussian–Dirac mixture limit claims in Theorem 4.1(a)–(b) and Remark 4.2 under unrepaired
  scalings.
* `disproof_proposition_4_2_second_moment_rate`: `O(m / n)` remainder claim in the second moment
  asymptotic of Proposition 4.2.
* `disproof_theorem_4_2_literal_Sn`: literal `S_n` (instead of `N_n^*`) statement of Theorem 4.2.
* `disproof_theorem_5_2_a`, `disproof_theorem_5_2_b`: last-step delayed ERW counterparts of
  Theorem 4.1(a)–(b) in Theorem 5.2.
* `disproof_proposition_6_1_c_mean`: zero-mean limit claim in Proposition 6.1(c) for supercritical
  proportional memory.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

section ArrayAndMemoryHelpers

private lemma exists_delayedERWArray (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) (mem : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ n k, 1 ≤ k → mem n k ⊆ Finset.range k)
    (hne : ∀ n k, 1 ≤ k → (mem n k).Nonempty) :
    ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (ℱ : ∀ n, Filtration ℕ (mΩ n))
      (X : ∀ n, ℕ → Ω n → ℝ),
      ∀ n, IsDelayedERWWithMemory p q r (mem n) (ℱ n) (X n) (P n) := by
  have h := fun n ↦ exists_isDelayedERWWithMemory p q r hp hq hr hpqr (mem n) (hsub n) (hne n)
  choose Ω mΩ P hP ℱ X hX using h
  exact ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩

private lemma exists_erwArray (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (mem : ℕ → ℕ → Finset ℕ)
    (hsub : ∀ n k, 1 ≤ k → mem n k ⊆ Finset.range k)
    (hne : ∀ n k, 1 ≤ k → (mem n k).Nonempty) :
    ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (ℱ : ∀ n, Filtration ℕ (mΩ n))
      (X : ∀ n, ℕ → Ω n → ℝ),
      ∀ n, IsERWWithMemory p (mem n) (ℱ n) (X n) (P n) := by
  have h := fun n ↦ exists_isERWWithMemory p hp0 hp1 (mem n) (hsub n) (hne n)
  choose Ω mΩ P hP ℱ X hX using h
  exact ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩

private lemma memLp_partialSum_mul_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) (a b : ℝ) :
    MemLp (fun ω ↦ partialSum X n ω * a / b) 2 P := by
  have h1 : MemLp (fun ω ↦ partialSum X n ω * (a / b)) 2 P := (h.memLp_partialSum n 2).mul_const _
  convert h1 using 1; ext ω; ring

private lemma memLp_partialSum_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (h : IsDelayedERWWithMemory p q r mem ℱ X P) (n : ℕ) (b : ℝ) :
    MemLp (fun ω ↦ partialSum X n ω / b) 2 P := by
  have h1 : MemLp (fun ω ↦ partialSum X n ω * b⁻¹) 2 P := (h.memLp_partialSum n 2).mul_const _
  convert h1 using 1; ext ω; ring

private def sqrtMem (n : ℕ) : ℕ := Nat.sqrt n + 1

private lemma sqrtMem_pos (n : ℕ) : 1 ≤ sqrtMem n := by dsimp only [sqrtMem]; omega

private lemma exists_sqrtMem_array (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) :
    ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (ℱ : ∀ n, Filtration ℕ (mΩ n))
      (X : ∀ n, ℕ → Ω n → ℝ),
      ∀ n, IsDelayedERWWithMemory p q r (initMem (sqrtMem n)) (ℱ n) (X n) (P n) :=
  exists_delayedERWArray p q r hp hq hr hpqr (fun n ↦ initMem (sqrtMem n))
    (fun n k _ ↦ initMem_subset_range (sqrtMem n) k)
    (fun n _ hk ↦ initMem_nonempty (sqrtMem_pos n) hk)

private lemma exists_sqrtMem_last_array (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) :
    ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (ℱ : ∀ n, Filtration ℕ (mΩ n))
      (X : ∀ n, ℕ → Ω n → ℝ),
      ∀ n, IsDelayedERWWithMemory p q r (initLastMem (sqrtMem n)) (ℱ n) (X n) (P n) :=
  exists_delayedERWArray p q r hp hq hr hpqr (fun n ↦ initLastMem (sqrtMem n))
    (fun n _ hk ↦ initLastMem_subset_range (sqrtMem n) hk)
    (fun n _ hk ↦ initLastMem_nonempty (sqrtMem n) hk)

private lemma exists_fullMem_delayed (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
      IsDelayedERWWithMemory p q r fullMem ℱ X P :=
  exists_isDelayedERWWithMemory p q r hp hq hr hpqr fullMem
    (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)

private lemma eventually_sqrtMem_le : ∀ᶠ n in atTop, sqrtMem n ≤ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [sqrtMem]
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  by_contra hlt; push Not at hlt
  have hge : n ≤ Nat.sqrt n := by omega
  nlinarith [le_trans (Nat.mul_le_mul hge hge) hsq]

private lemma tendsto_sqrtMem_atTop : Tendsto sqrtMem atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun M ↦ ⟨M * M, fun n hn ↦ by dsimp only [sqrtMem]; have := Nat.le_sqrt.mpr hn; omega⟩

private lemma tendsto_sqrtMem_div_zero :
    Tendsto (fun n : ℕ ↦ (sqrtMem n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [add_div, one_div]; congr 1
    rw [eq_div_iff hn_pos.ne', inv_mul_eq_div, div_eq_iff hs_pos.ne', Real.mul_self_sqrt hn_pos.le]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
  dsimp only [sqrtMem]; push_cast
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private def fourthRootMem (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n) + 1

private lemma fourthRootMem_pos (n : ℕ) : 1 ≤ fourthRootMem n := by
  dsimp only [fourthRootMem]; omega

private lemma eventually_fourthRootMem_le : ∀ᶠ n in atTop, fourthRootMem n ≤ n := by
  filter_upwards [eventually_sqrtMem_le] with n hn
  dsimp only [fourthRootMem, sqrtMem] at hn ⊢
  have := Nat.sqrt_le_self (Nat.sqrt n); omega

private lemma tendsto_fourthRootMem_atTop : Tendsto fourthRootMem atTop atTop := by
  rw [tendsto_atTop_atTop]
  refine fun M ↦ ⟨(M * M) * (M * M), fun n hn ↦ ?_⟩
  dsimp only [fourthRootMem]
  have h2 : M ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  omega

private lemma tendsto_fourthRootMem_mul_sqrt_div_zero :
    Tendsto (fun n : ℕ ↦ ((fourthRootMem n : ℝ) / (n : ℝ)) * Real.sqrt (fourthRootMem n : ℝ))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 8 : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ (3 / 2 : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (fourthRootMem n : ℝ) := Nat.cast_pos.mpr (fourthRootMem_pos n)
  have h4 : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
    have hnat : Nat.sqrt (Nat.sqrt n) ^ 4 ≤ n := by
      have h1 := Nat.sqrt_le (Nat.sqrt n)
      calc Nat.sqrt (Nat.sqrt n) ^ 4
          = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
              (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
        _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
        _ ≤ n := Nat.sqrt_le n
    exact_mod_cast hnat
  have hle_rpow : (Nat.sqrt (Nat.sqrt n) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow4
    simpa [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num] using hpow4
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hm_le : (fourthRootMem n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [fourthRootMem]; push_cast; linarith
  have hmul_eq : ((fourthRootMem n : ℝ) / (n : ℝ)) * Real.sqrt (fourthRootMem n : ℝ) =
      (fourthRootMem n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
    rw [div_mul_eq_mul_div, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]
    norm_num
  rw [hmul_eq]
  calc (fourthRootMem n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)
      ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hm_pos.le hm_le (by norm_num)) hn_pos.le
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']
        congr 2; norm_num

private lemma tendsto_fourthRootMem_div_zero :
    Tendsto (fun n : ℕ ↦ (fourthRootMem n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
    tendsto_fourthRootMem_mul_sqrt_div_zero
  filter_upwards with n
  have h1 : (1 : ℝ) ≤ Real.sqrt (fourthRootMem n : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num
    exact_mod_cast fourthRootMem_pos n
  nlinarith [div_nonneg (Nat.cast_nonneg (fourthRootMem n) : (0 : ℝ) ≤ _) (Nat.cast_nonneg n)]

private def halfMem (n : ℕ) : ℕ := n / 2 + 1

private lemma halfMem_pos (n : ℕ) : 1 ≤ halfMem n := by dsimp only [halfMem]; omega

private lemma eventually_halfMem_le : ∀ᶠ n in atTop, halfMem n ≤ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn; dsimp only [halfMem]; omega

private lemma tendsto_halfMem_div :
    Tendsto (fun n : ℕ ↦ (halfMem n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hupper : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn_pos]; dsimp only [halfMem]
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]; dsimp only [halfMem]
    have hcast : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    push_cast
    linarith [show ((1 / 2 : ℝ) + ((n : ℝ))⁻¹) * (n : ℝ) = (1 / 2 : ℝ) * (n : ℝ) + 1 by
      rw [add_mul, inv_mul_cancel₀ hn_pos.ne']]

end ArrayAndMemoryHelpers

section CharFunAndL2Helpers

private lemma tendsto_integral_sq_zero_of_mean_var_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, MemLp (Y n) 2 (P n))
    (hmean : Tendsto (fun n ↦ ∫ ω, Y n ω ∂P n) atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ Var[Y n; P n]) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂P n) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ Var[Y n; P n] + (∫ ω, Y n ω ∂P n) ^ 2) atTop (𝓝 0) := by
    simpa using hvar.add (hmean.pow 2)
  refine hsum.congr fun n ↦ ?_
  have hv := variance_eq_sub (hY n)
  dsimp only [Pi.pow_apply] at hv; linarith

private lemma tendsto_integral_abs_zero_of_tendsto_integral_sq_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, MemLp (Y n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, |Y n ω| ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (by simpa using hL2.div_const (2 * ε))) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 : 0 ≤ ∫ ω, |Y n ω| ∂P n := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_abs : Integrable (fun ω ↦ |Y n ω|) (P n) := ((hY n).integrable one_le_two).abs
  have hint_sq : Integrable (fun ω ↦ Y n ω ^ 2) (P n) := (hY n).integrable_sq
  have hbound : ∫ ω, |Y n ω| ∂P n ≤ ε / 2 + (∫ ω, Y n ω ^ 2 ∂P n) / (2 * ε) := by
    calc ∫ ω, |Y n ω| ∂P n
        ≤ ∫ ω, (ε / 2 + Y n ω ^ 2 / (2 * ε)) ∂P n := by
          refine integral_mono hint_abs ((integrable_const _).add (hint_sq.div_const _)) fun ω ↦ ?_
          have h1 : 2 * ε * |Y n ω| ≤ ε ^ 2 + Y n ω ^ 2 := by
            have := sq_nonneg (|Y n ω| - ε); rw [sub_sq, sq_abs] at this; linarith
          have h2 : |Y n ω| ≤ (ε ^ 2 + Y n ω ^ 2) / (2 * ε) :=
            (le_div_iff₀' (by linarith)).mpr h1
          have h3 : (ε ^ 2 + Y n ω ^ 2) / (2 * ε) = ε / 2 + Y n ω ^ 2 / (2 * ε) := by
            field_simp [hε.ne']
          linarith
      _ = ε / 2 + (∫ ω, Y n ω ^ 2 ∂P n) / (2 * ε) := by
          rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const, integral_div]
          simp
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (by linarith))] at hNn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith

private lemma tendsto_charFun_one_of_tendsto_integral_sq_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, MemLp (Y n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂P n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (Y n)) t) atTop (𝓝 1) := by
  have habs := tendsto_integral_abs_zero_of_tendsto_integral_sq_zero hY hL2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using habs.const_mul |t|))
  have hmap : charFun ((P n).map (Y n)) t = ∫ ω, Complex.exp (↑t * ↑(Y n ω) * Complex.I) ∂P n := by
    rw [charFun_apply_real, integral_map (hY n).aestronglyMeasurable.aemeasurable]
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  have hint_exp : Integrable (fun ω ↦ Complex.exp (↑t * ↑(Y n ω) * Complex.I)) (P n) := by
    refine Integrable.of_bound
      ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).comp_aestronglyMeasurable (hY n).aestronglyMeasurable) 1 ?_
    filter_upwards with ω
    have heq : (↑t * ↑(Y n ω) * Complex.I : ℂ) = ↑(t * Y n ω) * Complex.I := by push_cast; rfl
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hsub : charFun ((P n).map (Y n)) t - 1 =
      ∫ ω, (Complex.exp (Complex.I * ↑(t * Y n ω)) - 1) ∂P n := by
    calc charFun ((P n).map (Y n)) t - 1
        = (∫ ω, Complex.exp (↑t * ↑(Y n ω) * Complex.I) ∂P n) - (∫ _ω, (1 : ℂ) ∂P n) := by
          rw [hmap]; simp
      _ = ∫ ω, (Complex.exp (↑t * ↑(Y n ω) * Complex.I) - 1) ∂P n :=
          (integral_sub hint_exp (integrable_const _)).symm
      _ = ∫ ω, (Complex.exp (Complex.I * ↑(t * Y n ω)) - 1) ∂P n := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [show (↑t * ↑(Y n ω) * Complex.I : ℂ) = Complex.I * ↑(t * Y n ω) by push_cast; ring]
  rw [hsub]
  calc ‖∫ ω, (Complex.exp (Complex.I * ↑(t * Y n ω)) - 1) ∂P n‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * ↑(t * Y n ω)) - 1‖ ∂P n :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |t| * |Y n ω| ∂P n := by
        refine integral_mono ?_ ((((hY n).integrable one_le_two).abs).const_mul |t|) fun ω ↦ ?_
        · refine ((Integrable.of_bound ?_ 1 ?_).sub (integrable_const _)).norm
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
              |>.comp_aestronglyMeasurable (hY n).aestronglyMeasurable)
          · filter_upwards with ω
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        · simpa [Real.norm_eq_abs, abs_mul] using
            Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Y n ω)
    _ = |t| * ∫ ω, |Y n ω| ∂P n := integral_const_mul _ _

private lemma charFun_gaussian_dirac_mixture_ne_one {a b : ℝ} {v : ℝ≥0}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (hv : 0 < (v : ℝ)) :
    charFun (ENNReal.ofReal a • gaussianReal 0 v + ENNReal.ofReal b • Measure.dirac (0 : ℝ)) 1 ≠
      1 := by
  have hint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) ν := fun ν _ ↦ by
    refine Integrable.of_bound
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    have heq : ((1 : ℝ) * ↑x * Complex.I : ℂ) = ↑((1 : ℝ) * x) * Complex.I := by push_cast; rfl
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal a • gaussianReal 0 v) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  have hcf : charFun
      (ENNReal.ofReal a • gaussianReal 0 v + ENNReal.ofReal b • Measure.dirac (0 : ℝ)) 1 =
      (a : ℂ) * Complex.exp (-(v : ℂ) / 2) + (b : ℂ) := by
    rw [charFun_apply_real, integral_add_measure (hint _) (hint _),
      integral_smul_measure, integral_smul_measure]
    have hg : ∫ x : ℝ, Complex.exp ((1 : ℝ) * x * Complex.I) ∂gaussianReal 0 v =
        Complex.exp (-(v : ℂ) / 2) := by
      rw [← charFun_apply_real, charFun_gaussianReal]; simp [neg_div]
    have hd : ∫ x : ℝ, Complex.exp ((1 : ℝ) * x * Complex.I) ∂Measure.dirac (0 : ℝ) = 1 := by
      rw [← charFun_apply_real, charFun_dirac]; simp
    rw [hg, hd, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb]
    simp [Complex.real_smul]
  intro heq; rw [hcf] at heq
  have hre := congrArg Complex.re heq
  have hexp_re : (Complex.exp (-(v : ℂ) / 2)).re = Real.exp (-(v : ℝ) / 2) := by
    have : -(v : ℂ) / 2 = ↑(-(v : ℝ) / 2) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hexp_re, Complex.one_re] at hre
  have hlt : Real.exp (-(v : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith

private lemma not_tendstoInDistribution_gaussian_dirac_mixture
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, MemLp (Y n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, Y n ω ^ 2 ∂P n) atTop (𝓝 0))
    {a b : ℝ} {v : ℝ≥0} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (hv : 0 < (v : ℝ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (ENNReal.ofReal a • gaussianReal 0 v + ENNReal.ofReal b • Measure.dirac (0 : ℝ)) P') :
    ¬ TendstoInDistribution Y atTop Z P P' := by
  intro hdist
  have hcf_Z := ((tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ (hY n).aestronglyMeasurable.aemeasurable) hZ.aemeasurable).mp hdist) 1
  have heq : charFun (P'.map Z) 1 = 1 :=
    tendsto_nhds_unique hcf_Z (tendsto_charFun_one_of_tendsto_integral_sq_zero hY hL2 1)
  rw [hZ.map_eq] at heq
  exact charFun_gaussian_dirac_mixture_ne_one ha hb hab hv heq

private lemma variance_prop_4_1_b_unrepaired_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : ∀ n, Filtration ℕ (mΩ n)} {X : ∀ n, ℕ → Ω n → ℝ} {m : ℕ → ℕ}
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop,
      IsDelayedERWWithMemory (5 / 8) (1 / 8) (1 / 4) (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
      atTop (𝓝 0) := by
  have hsup := proposition_4_1_c_var_repaired (p := 5 / 8) (q := 1 / 8) (r := 1 / 4)
    (by norm_num) (by norm_num) hm_pos hm_le hm_top hm_ratio hX
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  refine (hsup.div_atTop hlog_top).congr' ?_
  filter_upwards [hm_top.eventually (eventually_ge_atTop 2)] with n hm2
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
  have hrpow : (m n : ℝ) ^ (1 + (1 / 8 : ℝ) - 5 / 8) = Real.sqrt (m n : ℝ) := by
    rw [show (1 + (1 / 8 : ℝ) - 5 / 8 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hfn1 : (fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + (1 / 8 : ℝ) - 5 / 8) / (n : ℝ)) =
      fun ω ↦ partialSum (X n) n ω * (Real.sqrt (m n : ℝ) / (n : ℝ)) := by
    ext ω; rw [hrpow]; ring
  have hfn2 : (fun ω ↦ partialSum (X n) n ω *
        Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ)) =
      fun ω ↦ partialSum (X n) n ω *
        (Real.sqrt (m n : ℝ) / (Real.sqrt (Real.log (m n : ℝ)) * (n : ℝ))) := by
    ext ω; rw [Real.sqrt_div hm_pos'.le]; ring
  rw [hfn1, hfn2, variance_mul_const, variance_mul_const, div_pow, div_pow, mul_pow,
    Real.sq_sqrt hlog_pos.le]
  field_simp [hlog_pos.ne']

private lemma integral_partialSum_mul_div_sq_le_of_initLastMem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m n : ℕ}
    (h : IsDelayedERWWithMemory p q r (initLastMem m) ℱ X P)
    (hpq0 : 0 ≤ p - q) (hpq1 : p - q ≤ 1) (hm : 1 ≤ m) (hmn : m ≤ n) (a : ℝ) :
    ∫ ω, (partialSum X n ω * a / (n : ℝ)) ^ 2 ∂P ≤
      48 * (p + q) * (a ^ 2 / (n : ℝ)) +
        4 * (p - q) ^ 2 * (1 - (p - q)) ^ 2 * (a ^ 2 / (m : ℝ) ^ 2) +
        2 * (a / (m : ℝ)) ^ 2 * (∫ ω, partialSum X m ω ^ 2 ∂P) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  let α₂ : ℝ := ((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) / (m : ℝ)
  have hint_n : Integrable (fun ω ↦ partialSum X n ω ^ 2) P :=
    (h.memLp_partialSum n 2).integrable_sq
  have hint_m : Integrable (fun ω ↦ partialSum X m ω ^ 2) P :=
    (h.memLp_partialSum m 2).integrable_sq
  have hint_diff : Integrable (fun ω ↦ (partialSum X n ω - α₂ * partialSum X m ω) ^ 2) P :=
    ((h.memLp_partialSum n 2).sub ((h.memLp_partialSum m 2).const_mul α₂)).integrable_sq
  have hall : ∀ᵐ ω ∂P, ∀ k < m, |X k ω| ≤ 1 := by
    have hball : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |X k ω| ≤ 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
    exact hball.mono fun ω hω k hk ↦ hω k (Finset.mem_range.mpr hk)
  have hsplit : ∫ ω, partialSum X n ω ^ 2 ∂P ≤
      2 * (∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P) +
        2 * α₂ ^ 2 * (∫ ω, partialSum X m ω ^ 2 ∂P) := by
    calc ∫ ω, partialSum X n ω ^ 2 ∂P
        ≤ ∫ ω, (2 * (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 +
            (2 * α₂ ^ 2) * partialSum X m ω ^ 2) ∂P :=
          integral_mono hint_n ((hint_diff.const_mul 2).add (hint_m.const_mul (2 * α₂ ^ 2)))
            fun ω ↦ by nlinarith [sq_nonneg (partialSum X n ω - 2 * (α₂ * partialSum X m ω))]
      _ = 2 * (∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P) +
            2 * α₂ ^ 2 * (∫ ω, partialSum X m ω ^ 2 ∂P) := by
          rw [integral_add (hint_diff.const_mul 2) (hint_m.const_mul (2 * α₂ ^ 2)),
            integral_const_mul, integral_const_mul]
  have hN_le : ∫ ω, nonZeroCount X m ω ∂P ≤ (m : ℝ) := by
    calc ∫ ω, nonZeroCount X m ω ∂P
        ≤ ∫ _ω, (m : ℝ) ∂P := integral_mono_ae ((h.memLp_nonZeroCount m 2).integrable one_le_two)
            (integrable_const _) (hall.mono fun ω hω ↦ nonZeroCount_le X m ω hω)
      _ = (m : ℝ) := by simp
  have hSm_le : ∫ ω, partialSum X m ω ^ 2 ∂P ≤ (m : ℝ) ^ 2 := by
    calc ∫ ω, partialSum X m ω ^ 2 ∂P
        ≤ ∫ _ω, (m : ℝ) ^ 2 ∂P := integral_mono_ae hint_m (integrable_const _)
            (hall.mono fun ω hω ↦ by
              dsimp only
              have habs := abs_partialSum_le X m ω hω
              have hsq : partialSum X m ω ^ 2 = |partialSum X m ω| ^ 2 := (sq_abs _).symm
              rw [hsq]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
      _ = (m : ℝ) ^ 2 := by simp
  have hcore : ∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P ≤
      24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) +
        2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
          ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P :=
    h.integral_partialSum_sub_initMem_linear_sq_le_of_initLastMem hm hmn
  have hscale : ∫ ω, (partialSum X n ω * a / (n : ℝ)) ^ 2 ∂P =
      (a / (n : ℝ)) ^ 2 * ∫ ω, partialSum X n ω ^ 2 ∂P := by
    have heq : (fun ω ↦ (partialSum X n ω * a / (n : ℝ)) ^ 2) =
        fun ω ↦ (a / (n : ℝ)) ^ 2 * partialSum X n ω ^ 2 := by ext ω; ring
    rw [heq, integral_const_mul]
  rw [hscale]
  have hA : (a / (n : ℝ)) ^ 2 *
      (2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ))) ≤
      48 * (p + q) * (a ^ 2 / (n : ℝ)) := by
    have h1 : (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hN_le
    have h2 : ((n : ℝ) - (m : ℝ)) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    have h1_nn : 0 ≤ (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) :=
      div_nonneg (integral_nonneg fun ω ↦ nonZeroCount_nonneg X m ω) hm_pos.le
    have h2_nn : 0 ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hmn_r) hn_pos.le
    have hpq_nn : 0 ≤ p + q := by linarith [h.hp, h.hq]
    have hrew : (a / (n : ℝ)) ^ 2 *
        (2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ))) =
        (48 * (p + q) * (a ^ 2 / (n : ℝ))) *
          ((((n : ℝ) - (m : ℝ)) / (n : ℝ)) * ((∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ))) := by
      field_simp [hn_pos.ne', hm_pos.ne']; ring
    rw [hrew]
    have hprod_le : (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * ((∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) ≤
        1 := by simpa using mul_le_mul h2 h1 h1_nn zero_le_one
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (mul_one _)
  have hB : (a / (n : ℝ)) ^ 2 *
      (2 * (2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
        ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P)) ≤
      4 * (p - q) ^ 2 * (1 - (p - q)) ^ 2 * (a ^ 2 / (m : ℝ) ^ 2) := by
    have hden_ge : (m : ℝ) ≤ (m : ℝ) + 1 - (p - q) := by linarith
    have hden_pos : 0 < (m : ℝ) + 1 - (p - q) := lt_of_lt_of_le hm_pos hden_ge
    have hfrac_sq : (((n : ℝ) - (m : ℝ)) / (n : ℝ)) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hmn_r) hn_pos.le)
        ((div_le_one hn_pos).mpr (by linarith : (n : ℝ) - (m : ℝ) ≤ (n : ℝ))) 2
    have hden_sq : ((m : ℝ) / ((m : ℝ) + 1 - (p - q))) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (div_nonneg hm_pos.le hden_pos.le)
        ((div_le_one hden_pos).mpr hden_ge) 2
    have hSm_div : (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hm_pos)).mpr hSm_le
    have hSm_nn : 0 ≤ (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2 :=
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hrew : (a / (n : ℝ)) ^ 2 *
        (2 * (2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
          ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P)) =
        (4 * (p - q) ^ 2 * (1 - (p - q)) ^ 2 * (a ^ 2 / (m : ℝ) ^ 2)) *
          (((((n : ℝ) - (m : ℝ)) / (n : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) + 1 - (p - q))) ^ 2) *
            ((∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2)) := by
      field_simp [hn_pos.ne', hm_pos.ne', hden_pos.ne']; ring
    rw [hrew]
    have h12 : (((n : ℝ) - (m : ℝ)) / (n : ℝ)) ^ 2 *
        ((m : ℝ) / ((m : ℝ) + 1 - (p - q))) ^ 2 ≤ 1 := by
      simpa using mul_le_mul hfrac_sq hden_sq (sq_nonneg _) zero_le_one
    have h123 : ((((n : ℝ) - (m : ℝ)) / (n : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) + 1 - (p - q))) ^ 2) *
        ((∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2) ≤ 1 := by
      simpa using mul_le_mul h12 hSm_div hSm_nn zero_le_one
    exact (mul_le_mul_of_nonneg_left h123 (by positivity)).trans_eq (mul_one _)
  have hC : (a / (n : ℝ)) ^ 2 * (2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) ≤
      2 * (a / (m : ℝ)) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by
    have hα_le : α₂ / (n : ℝ) ≤ 1 / (m : ℝ) := by
      dsimp only [α₂]
      rw [div_div, div_le_div_iff₀ (mul_pos hm_pos hn_pos) hm_pos]
      have hnum : (n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q)) ≤ (n : ℝ) := by
        have hdiff_nn : 0 ≤ ((n : ℝ) - (m : ℝ)) * (1 - (p - q)) :=
          mul_nonneg (sub_nonneg.mpr hmn_r) (sub_nonneg.mpr hpq1)
        linarith only [hdiff_nn]
      calc ((n : ℝ) * (p - q) + (m : ℝ) * (1 - (p - q))) * (m : ℝ)
          ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hnum hm_pos.le
        _ = 1 * ((m : ℝ) * (n : ℝ)) := by ring
    have hsq_le : (α₂ / (n : ℝ)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [α₂]; positivity) hα_le 2
    have hrew1 : (a / (n : ℝ)) ^ 2 * (2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) =
        2 * a ^ 2 * (α₂ / (n : ℝ)) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by ring
    have hrew2 : 2 * (a / (m : ℝ)) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P =
        2 * a ^ 2 * (1 / (m : ℝ)) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 : ∫ ω, partialSum X n ω ^ 2 ∂P ≤
      2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) +
      2 * (2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
        ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) +
      2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := by
    calc ∫ ω, partialSum X n ω ^ 2 ∂P
        ≤ 2 * (∫ ω, (partialSum X n ω - α₂ * partialSum X m ω) ^ 2 ∂P) +
            2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P := hsplit
      _ ≤ 2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) +
            2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
              ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) +
            2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P :=
          add_le_add (mul_le_mul_of_nonneg_left hcore zero_le_two) le_rfl
      _ = _ := by ring
  calc (a / (n : ℝ)) ^ 2 * ∫ ω, partialSum X n ω ^ 2 ∂P
      ≤ (a / (n : ℝ)) ^ 2 *
          (2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) +
          2 * (2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) +
          2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (a / (n : ℝ)) ^ 2 *
          (2 * (24 * ((n : ℝ) - (m : ℝ)) * (p + q) * (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ))) +
        (a / (n : ℝ)) ^ 2 *
          (2 * (2 * (((n : ℝ) - (m : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m : ℝ) * ((m : ℝ) + 1 - (p - q)))) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P)) +
        (a / (n : ℝ)) ^ 2 * (2 * α₂ ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P) := by ring
    _ ≤ 48 * (p + q) * (a ^ 2 / (n : ℝ)) +
          4 * (p - q) ^ 2 * (1 - (p - q)) ^ 2 * (a ^ 2 / (m : ℝ) ^ 2) +
          2 * (a / (m : ℝ)) ^ 2 * ∫ ω, partialSum X m ω ^ 2 ∂P :=
        add_le_add (add_le_add hA hB) hC

end CharFunAndL2Helpers

/-! ## Disproofs of Section 4, 5, and 6 Discrepancies -/

/-- **Counterexample to Proposition 4.1(a) (variance)**: for `(p, q, r) = (1 / 2, 1 / 4, 1 / 4)`
(`p - q = 1 / 4 < 1 / 2`) and `m n = ⌊√n⌋ + 1`, the variance `Var[S_n √(m n) / n]` converges to
`0` rather than `(p ^ 2 - q ^ 2) ^ 2 / (1 - 2 * (p - q)) = 9 / 128`. -/
theorem disproof_proposition_4_1_a_var :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q < 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
        atTop (𝓝 ((p ^ 2 - q ^ 2) ^ 2 / (1 - 2 * (p - q)))) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (1 / 2) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 1 / 4, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, fun hfalse ↦ ?_⟩
  have hzero := proposition_4_1_a_var_unrepaired_zero (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have heq := tendsto_nhds_unique hzero hfalse
  norm_num at heq

/-- **Counterexample to Proposition 4.1(b) (variance)**: for `(p, q, r) = (5 / 8, 1 / 8, 1 / 4)`
(`p - q = 1 / 2`) and `m n = ⌊√n⌋ + 1`, the variance `Var[S_n √(m n / log (m n)) / n]` converges
to `0` rather than `(1 / 4) * (p + q) ^ 2 = 9 / 64`. -/
theorem disproof_proposition_4_1_b_var :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q = 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          Var[fun ω ↦ partialSum (X n) n ω *
            Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
        atTop (𝓝 ((1 / 4) * (p + q) ^ 2)) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (5 / 8) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨5 / 8, 1 / 8, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, fun hfalse ↦ ?_⟩
  have hzero := variance_prop_4_1_b_unrepaired_zero
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have heq := tendsto_nhds_unique hzero hfalse
  norm_num at heq

/-- **Counterexample to Proposition 4.1(c) (variance formula)**: for
`(p, q, r) = (3 / 4, 1 / 8, 1 / 8)` (`p - q = 5 / 8 > 1 / 2`) and `m n = ⌊√n⌋ + 1`, the limiting
variance contains `(p + q) / ((p - 3 * q) * Γ(2 * (p - q)))` rather than
`(p + q) ^ 2 / ((2 * (p - q) - 1) * Γ(2 * (p - q)))`. -/
theorem disproof_proposition_4_1_c_var :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ 1 / 2 < p - q ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ); P n])
        atTop (𝓝 ((p - q) ^ 2 *
          ((p + q) ^ 2 / ((2 * (p - q) - 1) * Real.Gamma (2 * (p - q))) -
            (p - q) ^ 2 / Real.Gamma (1 + (p - q)) ^ 2))) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (3 / 4) (1 / 8) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨3 / 4, 1 / 8, 1 / 8, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, fun hfalse ↦ ?_⟩
  have htrue := proposition_4_1_c_var_repaired (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have heq := tendsto_nhds_unique htrue hfalse
  have hG : 0 < Real.Gamma (2 * ((3 / 4 : ℝ) - 1 / 8)) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 : ((3 / 4 : ℝ) + 1 / 8) /
      (((3 / 4 : ℝ) - 3 * (1 / 8)) * Real.Gamma (2 * ((3 / 4 : ℝ) - 1 / 8))) =
      ((3 / 4 : ℝ) + 1 / 8) ^ 2 /
      ((2 * ((3 / 4 : ℝ) - 1 / 8) - 1) * Real.Gamma (2 * ((3 / 4 : ℝ) - 1 / 8))) := by
    have hcancel := mul_left_cancel₀ (by norm_num : ((3 / 4 : ℝ) - 1 / 8) ^ 2 ≠ 0) heq
    linarith
  have hGne : Real.Gamma (2 * ((3 / 4 : ℝ) - 1 / 8)) ≠ 0 := hG.ne'
  field_simp [hGne] at h1
  norm_num at h1

/-- **Counterexample to Remark 4.1**: for `(p, q, r) = (1 / 4, 1 / 4, 1 / 2)` (`p = q`,
`0 < r < 1`) and `m n = ⌊√n⌋ + 1`, `Var[S_n / √n] → 0`, refuting `Var[S_n / √n] → 1`. -/
theorem disproof_remark_4_1 :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p = q ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n])
        atTop (𝓝 1) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 4, 1 / 4, 1 / 2, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, fun hfalse ↦ ?_⟩
  have hzero := remark_4_1_unrepaired_zero rfl (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have heq := tendsto_nhds_unique hzero hfalse
  norm_num at heq

/-- **Counterexample to Theorem 4.1(a)**: for `(p, q, r) = (1 / 2, 1 / 4, 1 / 4)` (`p - q < 1 / 2`)
and `m n = ⌊√n⌋ + 1`, `S_n √(m n) / n` converges to `0` in `L²` and hence cannot converge in
distribution to `(p + q) N(0, (p - q)^2 (p + q) / (1 - 2(p - q))) + r δ_0`. -/
theorem disproof_theorem_4_1_a.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q < 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ),
        HasLaw Z
          (ENNReal.ofReal (p + q) •
              gaussianReal 0 (Real.toNNReal ((p - q) ^ 2 * (p + q) / (1 - 2 * (p - q)))) +
            ENNReal.ofReal r • Measure.dirac (0 : ℝ)) P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ))
            atTop Z P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (1 / 2) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 1 / 4, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω * Real.sqrt (sqrtMem n : ℝ) / (n : ℝ))
      2 (P n) := fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
  have hmean := (proposition_4_1_a_mean (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)).2
  have hvar := proposition_4_1_a_var_unrepaired_zero (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have hL2 := tendsto_integral_sq_zero_of_mean_var_zero hY hmean hvar
  intro Ω' _ P' _ Z hZ
  refine not_tendstoInDistribution_gaussian_dirac_mixture hY hL2
    (by norm_num) (by norm_num) (by norm_num) ?_ hZ
  rw [Real.coe_toNNReal _ (by norm_num)]; norm_num

/-- **Counterexample to Theorem 4.1(b)**: for `(p, q, r) = (5 / 8, 1 / 8, 1 / 4)` (`p - q = 1 / 2`)
and `m n = ⌊√n⌋ + 1`, `S_n √(m n / log (m n)) / n` converges to `0` in `L²` and hence cannot
converge in distribution to `(p + q) N(0, (p + q) / 4) + r δ_0`. -/
theorem disproof_theorem_4_1_b.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q = 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ),
        HasLaw Z
          (ENNReal.ofReal (p + q) • gaussianReal 0 (Real.toNNReal ((1 / 4) * (p + q))) +
            ENNReal.ofReal r • Measure.dirac (0 : ℝ)) P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω *
              Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ))
            atTop Z P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (5 / 8) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨5 / 8, 1 / 8, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω *
      Real.sqrt ((sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ)) / (n : ℝ)) 2 (P n) :=
    fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
  have hmean := (proposition_4_1_b_mean (by norm_num)
    eventually_sqrtMem_le tendsto_sqrtMem_atTop tendsto_sqrtMem_div_zero
    (Eventually.of_forall hX)).2
  have hvar := variance_prop_4_1_b_unrepaired_zero
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have hL2 := tendsto_integral_sq_zero_of_mean_var_zero hY hmean hvar
  intro Ω' _ P' _ Z hZ
  refine not_tendstoInDistribution_gaussian_dirac_mixture hY hL2
    (by norm_num) (by norm_num) (by norm_num) ?_ hZ
  rw [Real.coe_toNNReal _ (by norm_num)]; norm_num

/-- **Counterexample to Remark 4.2**: for `(p, q, r) = (1 / 4, 1 / 4, 1 / 2)` (`p = q`,
`0 < r < 1`) and `m n = ⌊√n⌋ + 1`, `S_n / √n` converges to `0` in `L²` and hence cannot converge
in distribution to `2p N(0, 1) + (1 - 2p) δ_0`. -/
theorem disproof_remark_4_2.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p = q ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ),
        HasLaw Z
          (ENNReal.ofReal (2 * p) • gaussianReal 0 1 +
            ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℝ)) P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ))
            atTop Z P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 4, 1 / 4, 1 / 2, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_delayed (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ)) 2 (P n) :=
    fun n ↦ memLp_partialSum_div (hX n) n _
  have hmean : Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω / Real.sqrt (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sqrtMem_le] with n hml
    rw [integral_div, (hX n).integral_partialSum_of_initMem (sqrtMem_pos n) hml,
      integral_partialSum_eq_of_eq_mem (hX n) h₀ (fun k _ hk ↦ initMem_of_le hk.le),
      integral_partialSum_fullMem h₀ (by norm_num) (sqrtMem_pos n)]
    simp
  have hvar := remark_4_1_unrepaired_zero rfl (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have hL2 := tendsto_integral_sq_zero_of_mean_var_zero hY hmean hvar
  intro Ω' _ P' _ Z hZ
  exact not_tendstoInDistribution_gaussian_dirac_mixture hY hL2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hZ

/-- **Counterexample to Proposition 4.2 (second-moment remainder rate)**: for
`(p, q, r) = (1 / 4, 1 / 4, 1 / 2)` and `m n = ⌊n^(1/4)⌋ + 1`, the remainder
`E[(N_n^* m_n^(1/2) / n)^2] - (1 - r)^2 / Γ(2(1 - r))` is of exact order `m_n^(-1/2) ≫ m_n / n`,
refuting the claimed `O(m_n / n)` error rate. -/
theorem disproof_proposition_4_2_second_moment_rate :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ ((fun n : ℕ ↦
          (∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n) -
          (1 - r) ^ 2 * (1 / Real.Gamma (2 * (1 - r))))
        =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_delayedERWArray (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n ↦ initMem (fourthRootMem n))
    (fun n k _ ↦ initMem_subset_range (fourthRootMem n) k)
    (fun n k hk ↦ initMem_nonempty (fourthRootMem_pos n) hk)
  refine ⟨1 / 4, 1 / 4, 1 / 2, fourthRootMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fourthRootMem_pos, eventually_fourthRootMem_le, tendsto_fourthRootMem_atTop,
    tendsto_fourthRootMem_div_zero, hX, fun hO ↦ ?_⟩
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_delayed (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrel := (proposition_4_2_second_moment (by norm_num) (by norm_num)
    (Eventually.of_forall fourthRootMem_pos) eventually_fourthRootMem_le
    tendsto_fourthRootMem_atTop tendsto_fourthRootMem_div_zero (Eventually.of_forall hX)).1
  have hdiff := hO.sub hrel
  let g : ℕ → ℝ := fun n ↦
    ((1 - (1 / 2 : ℝ)) ^ 2 *
      (∫ ω, (nonZeroCount (X n) (fourthRootMem n) ω /
        (fourthRootMem n : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 ∂P n) -
     (1 - (1 / 2 : ℝ)) ^ 2 * (1 / Real.Gamma (2 * (1 - (1 / 2 : ℝ))))) *
      Real.sqrt (fourthRootMem n : ℝ)
  have hlim_zero : Tendsto g atTop (𝓝 0) := by
    have hmul : g =O[atTop]
        (fun n : ℕ ↦ ((fourthRootMem n : ℝ) / (n : ℝ)) * Real.sqrt (fourthRootMem n : ℝ)) := by
      have hsub_eq : (fun n : ℕ ↦
          ((∫ ω, (nonZeroCount (X n) n ω * (fourthRootMem n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) ^ 2
              ∂P n) - (1 - (1 / 2 : ℝ)) ^ 2 * (1 / Real.Gamma (2 * (1 - (1 / 2 : ℝ))))) -
          ((∫ ω, (nonZeroCount (X n) n ω * (fourthRootMem n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) ^ 2
              ∂P n) - (1 - (1 / 2 : ℝ)) ^ 2 *
            (∫ ω, (nonZeroCount (X n) (fourthRootMem n) ω /
              (fourthRootMem n : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 ∂P n))) =
          fun n : ℕ ↦ (1 - (1 / 2 : ℝ)) ^ 2 *
              (∫ ω, (nonZeroCount (X n) (fourthRootMem n) ω /
                (fourthRootMem n : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 ∂P n) -
            (1 - (1 / 2 : ℝ)) ^ 2 * (1 / Real.Gamma (2 * (1 - (1 / 2 : ℝ)))) := by
        funext n; ring
      rw [hsub_eq] at hdiff
      exact hdiff.mul (isBigO_refl _ atTop)
    exact hmul.trans_tendsto tendsto_fourthRootMem_mul_sqrt_div_zero
  have hgamma := (tendsto_gamma_add_div_gamma_add_mul_rpow (1 / 2) 1).comp
    tendsto_fourthRootMem_atTop
  have hlim_neg : Tendsto g atTop (𝓝 (-(1 / 4 : ℝ) / Real.Gamma (1 / 2))) := by
    have hmul' := hgamma.const_mul (-(1 / 4 : ℝ) / Real.Gamma (1 / 2))
    rw [mul_one] at hmul'
    refine hmul'.congr' ?_
    filter_upwards with n
    dsimp only [g, Function.comp_apply]
    have hm_pos : (0 : ℝ) < (fourthRootMem n : ℝ) := Nat.cast_pos.mpr (fourthRootMem_pos n)
    have hsq : ∫ ω, (nonZeroCount (X n) (fourthRootMem n) ω /
          (fourthRootMem n : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 ∂P n =
        (∫ ω, nonZeroCount X₀ (fourthRootMem n) ω ^ 2 ∂P₀) / (fourthRootMem n : ℝ) := by
      have hdiv : ∀ ω, (nonZeroCount (X n) (fourthRootMem n) ω /
            (fourthRootMem n : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 =
          nonZeroCount (X n) (fourthRootMem n) ω ^ 2 / (fourthRootMem n : ℝ) := fun ω ↦ by
        rw [div_pow, show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt hm_pos.le]
      simp_rw [hdiv, integral_div]
      rw [integral_nonZeroCount_sq_eq_of_eq_mem (hX n) h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    rw [hsq, integral_nonZeroCount_sq_fullMem_half h₀ (fourthRootMem_pos n)]
    have hG1 : Real.Gamma (2 * (1 - (1 / 2 : ℝ))) = 1 := by
      rw [show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num, Real.Gamma_one]
    have hsqrt_inv : (fourthRootMem n : ℝ) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt (fourthRootMem n : ℝ))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
        ← Real.sqrt_eq_rpow]
    have hsne : Real.sqrt (fourthRootMem n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGm1 : Real.Gamma ((fourthRootMem n : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hG1, hsqrt_inv]; field_simp [hsne, hGhalf, hGm1]; ring
  have heq := tendsto_nhds_unique hlim_zero hlim_neg
  have hneg : -(1 / 4 : ℝ) / Real.Gamma (1 / 2) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
  linarith

/-- **Counterexample to the literal statement of Theorem 4.2**: for
`(p, q, r) = (1 / 4, 1 / 4, 1 / 2)` and `m n = ⌊√n⌋ + 1`, the partial-sum scaling
`S_n * m_n ^ r / n` converges to `0` in `L²` (hence in distribution to `δ_0`), whereas
`Y / Γ(1 - r)` has strictly positive expectation `(1 - r) / Γ(1 - r) > 0`. -/
theorem disproof_theorem_4_2_literal_Sn.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P']
        (ℱ' : Filtration ℕ mΩ') (X' : ℕ → Ω' → ℝ),
        IsDelayedERWWithMemory p q r fullMem ℱ' X' P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ r / (n : ℝ))
            atTop
            (fun ω' ↦ nonZeroLimit r ℱ' X' P' ω' / Real.Gamma (1 - r))
            P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_array (1 / 4) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 4, 1 / 4, 1 / 2, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω * (sqrtMem n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ))
      2 (P n) := fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
  have hmean := (proposition_4_1_a_mean (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)).2
  have hvar := proposition_4_1_a_var_unrepaired_zero (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall sqrtMem_pos) eventually_sqrtMem_le tendsto_sqrtMem_atTop
    tendsto_sqrtMem_div_zero (Eventually.of_forall hX)
  have hL2 : Tendsto (fun n ↦ ∫ ω,
      (partialSum (X n) n ω * (sqrtMem n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) ^ 2 ∂P n) atTop (𝓝 0) := by
    have hY' : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω * Real.sqrt (sqrtMem n : ℝ) / (n : ℝ))
        2 (P n) := fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
    refine (tendsto_integral_sq_zero_of_mean_var_zero hY' hmean hvar).congr fun n ↦ ?_
    simp_rw [Real.sqrt_eq_rpow]
  have hmap0 : (Measure.dirac (0 : ℝ)).map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac (0 : ℝ) := by
    rw [Measure.map_const]; simp
  have hdist0 : TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (sqrtMem n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ))
      atTop (fun _ : ℝ ↦ (0 : ℝ)) P (Measure.dirac (0 : ℝ)) := by
    refine (tendstoInDistribution_iff_tendsto_charFun
      (fun n ↦ (hY n).aestronglyMeasurable.aemeasurable) measurable_const.aemeasurable).mpr
      fun t ↦ ?_
    rw [hmap0, charFun_dirac]
    simpa using tendsto_charFun_one_of_tendsto_integral_sq_zero hY hL2 t
  intro Ω' mΩ' P' _ ℱ' X' h' hdist
  have hmap_eq := tendstoInDistribution_unique _ hdist hdist0
  rw [hmap0] at hmap_eq
  have hint_zero : ∫ ω', nonZeroLimit (1 / 2) ℱ' X' P' ω' / Real.Gamma (1 - 1 / 2) ∂P' = 0 := by
    have hae : AEMeasurable (fun ω' ↦ nonZeroLimit (1 / 2) ℱ' X' P' ω' / Real.Gamma (1 - 1 / 2))
        P' := ((memLp_nonZeroLimit h' (by norm_num)).aestronglyMeasurable.aemeasurable).div_const _
    have h1 := integral_map hae (f := (id : ℝ → ℝ)) aestronglyMeasurable_id
    dsimp only [id_eq] at h1
    rw [← h1, hmap_eq, integral_dirac]
  have hint_pos : 0 < ∫ ω', nonZeroLimit (1 / 2) ℱ' X' P' ω' / Real.Gamma (1 - 1 / 2) ∂P' := by
    rw [integral_div, integral_nonZeroLimit h' (by norm_num)]
    exact div_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
  linarith

/-- **Counterexample to Theorem 5.2(a)**: for `(p, q, r) = (1 / 2, 1 / 4, 1 / 4)` (`p - q < 1 / 2`)
and `initLastMem (m n)` with `m n = ⌊√n⌋ + 1`, `S_n √(m n) / n` converges to `0` in `L²` and hence
cannot converge in distribution to `(p + q) N(0, (p - q)^2 (p + q) / (1 - 2(p - q))) + r δ_0`. -/
theorem disproof_theorem_5_2_a.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q < 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ),
        HasLaw Z
          (ENNReal.ofReal (p + q) •
              gaussianReal 0 (Real.toNNReal ((p - q) ^ 2 * (p + q) / (1 - 2 * (p - q)))) +
            ENNReal.ofReal r • Measure.dirac (0 : ℝ)) P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ))
            atTop Z P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_last_array (1 / 2) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 1 / 4, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_delayed (1 / 2) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω * Real.sqrt (sqrtMem n : ℝ) / (n : ℝ))
      2 (P n) := fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
  have hL2 : Tendsto (fun n ↦ ∫ ω,
      (partialSum (X n) n ω * Real.sqrt (sqrtMem n : ℝ) / (n : ℝ)) ^ 2 ∂P n) atTop (𝓝 0) := by
    have hinv_m : Tendsto (fun n : ℕ ↦ ((sqrtMem n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_sqrtMem_atTop)
    have hsub := (tendsto_integral_partialSum_sq_div_rpow_subcrit h₀
      (by norm_num) (by norm_num) (by norm_num)).comp tendsto_sqrtMem_atTop
    have hpow : Tendsto (fun n : ℕ ↦ (sqrtMem n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp tendsto_sqrtMem_atTop)
    have hterm3 : Tendsto (fun n : ℕ ↦
        2 * ((∫ ω, partialSum X₀ (sqrtMem n) ω ^ 2 ∂P₀) / (sqrtMem n : ℝ))) atTop (𝓝 0) := by
      have hprod := (hsub.mul hpow).const_mul 2
      rw [mul_zero, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards with n
      dsimp only [Function.comp_apply]
      have hm_pos : (0 : ℝ) < (sqrtMem n : ℝ) := Nat.cast_pos.mpr (sqrtMem_pos n)
      have hrp : (sqrtMem n : ℝ) ^ (1 - (1 / 4 : ℝ)) * (sqrtMem n : ℝ) ^ (1 / 4 : ℝ) =
          (sqrtMem n : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv, div_div, hrp]
    have hupper := (tendsto_sqrtMem_div_zero.const_mul (48 * ((1 / 2 : ℝ) + 1 / 4))).add
      (hinv_m.const_mul (4 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * (1 - ((1 / 2 : ℝ) - 1 / 4)) ^ 2))
      |>.add hterm3
    rw [mul_zero, mul_zero, add_zero, add_zero] at hupper
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hupper
    filter_upwards [eventually_sqrtMem_le] with n hml
    have hm_pos : (0 : ℝ) < (sqrtMem n : ℝ) := Nat.cast_pos.mpr (sqrtMem_pos n)
    have hbd := integral_partialSum_mul_div_sq_le_of_initLastMem (hX n)
      (by norm_num) (by norm_num) (sqrtMem_pos n) hml (Real.sqrt (sqrtMem n : ℝ))
    have hsq : Real.sqrt (sqrtMem n : ℝ) ^ 2 = (sqrtMem n : ℝ) := Real.sq_sqrt hm_pos.le
    have heq_sq := integral_partialSum_sq_eq_of_eq_mem (hX n) h₀
      (fun k _ hk ↦ initLastMem_of_le hk.le)
    rw [heq_sq, hsq, div_pow, hsq] at hbd
    have hdiv_sq : (sqrtMem n : ℝ) / (sqrtMem n : ℝ) ^ 2 = ((sqrtMem n : ℝ))⁻¹ := by
      field_simp [hm_pos.ne']
    rw [hdiv_sq] at hbd
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbd
  intro Ω' _ P' _ Z hZ
  refine not_tendstoInDistribution_gaussian_dirac_mixture hY hL2
    (by norm_num) (by norm_num) (by norm_num) ?_ hZ
  rw [Real.coe_toNNReal _ (by norm_num)]; norm_num

/-- **Counterexample to Theorem 5.2(b)**: for `(p, q, r) = (5 / 8, 1 / 8, 1 / 4)` (`p - q = 1 / 2`)
and `initLastMem (m n)` with `m n = ⌊√n⌋ + 1`, `S_n √(m n / log (m n)) / n` converges to `0` in
`L²` and hence cannot converge in distribution to `(p + q) N(0, (p + q) / 4) + r δ_0`. -/
theorem disproof_theorem_5_2_b.{u} :
    ∃ (p q r : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1 ∧ p + q + r = 1 ∧ p - q = 1 / 2 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n)) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ),
        HasLaw Z
          (ENNReal.ofReal (p + q) • gaussianReal 0 (Real.toNNReal ((1 / 4) * (p + q))) +
            ENNReal.ofReal r • Measure.dirac (0 : ℝ)) P' →
        ¬ TendstoInDistribution
            (fun n ω ↦ partialSum (X n) n ω *
              Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ))
            atTop Z P P' := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_sqrtMem_last_array (5 / 8) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨5 / 8, 1 / 8, 1 / 4, sqrtMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, sqrtMem_pos, eventually_sqrtMem_le, tendsto_sqrtMem_atTop,
    tendsto_sqrtMem_div_zero, hX, ?_⟩
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_delayed (5 / 8) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY : ∀ n, MemLp (fun ω ↦ partialSum (X n) n ω *
      Real.sqrt ((sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ)) / (n : ℝ)) 2 (P n) :=
    fun n ↦ memLp_partialSum_mul_div (hX n) n _ _
  have hL2 : Tendsto (fun n ↦ ∫ ω, (partialSum (X n) n ω *
      Real.sqrt ((sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ)) / (n : ℝ)) ^ 2 ∂P n) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (sqrtMem n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_sqrtMem_atTop)
    have hinv_m : Tendsto (fun n : ℕ ↦ ((sqrtMem n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_sqrtMem_atTop)
    have hsup := (tendsto_integral_partialSum_sq_div_supercrit h₀
      (by norm_num) (by norm_num)).comp tendsto_sqrtMem_atTop
    have hsup' : Tendsto (fun n : ℕ ↦
        (∫ ω, partialSum X₀ (sqrtMem n) ω ^ 2 ∂P₀) / (sqrtMem n : ℝ)) atTop
        (𝓝 (((5 / 8 : ℝ) + 1 / 8) /
          (((5 / 8 : ℝ) - 3 * (1 / 8)) * Real.Gamma (2 * ((5 / 8 : ℝ) - 1 / 8))))) := by
      refine hsup.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show (2 * ((5 / 8 : ℝ) - 1 / 8) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hupper := ((tendsto_sqrtMem_div_zero.div_atTop hlog_top).const_mul
        (48 * ((5 / 8 : ℝ) + 1 / 8))).add
      ((hinv_m.div_atTop hlog_top).const_mul
        (4 * ((5 / 8 : ℝ) - 1 / 8) ^ 2 * (1 - ((5 / 8 : ℝ) - 1 / 8)) ^ 2))
      |>.add ((hsup'.div_atTop hlog_top).const_mul 2)
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hupper
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hupper
    filter_upwards [eventually_sqrtMem_le, tendsto_sqrtMem_atTop.eventually (eventually_ge_atTop 2)]
      with n hml hm2
    have hm_pos : (0 : ℝ) < (sqrtMem n : ℝ) := Nat.cast_pos.mpr (sqrtMem_pos n)
    have hlog_pos : 0 < Real.log (sqrtMem n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < sqrtMem n))
    have hbd := integral_partialSum_mul_div_sq_le_of_initLastMem (hX n)
      (by norm_num) (by norm_num) (sqrtMem_pos n) hml
      (Real.sqrt ((sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ)))
    have hsq : Real.sqrt ((sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ)) ^ 2 =
        (sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ) :=
      Real.sq_sqrt (div_nonneg hm_pos.le hlog_pos.le)
    have heq_sq := integral_partialSum_sq_eq_of_eq_mem (hX n) h₀
      (fun k _ hk ↦ initLastMem_of_le hk.le)
    rw [heq_sq, hsq, div_pow, hsq] at hbd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := sqrtMem_pos n; omega)
    have h1 : (sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ) / (n : ℝ) =
        ((sqrtMem n : ℝ) / (n : ℝ)) / Real.log (sqrtMem n : ℝ) := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    have h2 : (sqrtMem n : ℝ) / Real.log (sqrtMem n : ℝ) / (sqrtMem n : ℝ) ^ 2 =
        ((sqrtMem n : ℝ))⁻¹ / Real.log (sqrtMem n : ℝ) := by
      field_simp [hm_pos.ne', hlog_pos.ne']
    have h3 : 2 * (((sqrtMem n : ℝ))⁻¹ / Real.log (sqrtMem n : ℝ)) *
        ∫ ω, partialSum X₀ (sqrtMem n) ω ^ 2 ∂P₀ =
        2 * (((∫ ω, partialSum X₀ (sqrtMem n) ω ^ 2 ∂P₀) / (sqrtMem n : ℝ)) /
          Real.log (sqrtMem n : ℝ)) := by
      field_simp [hm_pos.ne', hlog_pos.ne']
    rw [h1, h2, h3] at hbd
    exact hbd
  intro Ω' _ P' _ Z hZ
  refine not_tendstoInDistribution_gaussian_dirac_mixture hY hL2
    (by norm_num) (by norm_num) (by norm_num) ?_ hZ
  rw [Real.coe_toNNReal _ (by norm_num)]; norm_num

/-- **Counterexample to Proposition 6.1(c) (mean)**: for `p = 7 / 8 ∈ (3 / 4, 1)` and
`m n = ⌊n / 2⌋ + 1` (`m n / n → 1 / 2 ∈ (0, 1]`), `E[S_n * (m n) ^ (2 * (1 - p)) / n]` converges
to a strictly positive limit, refuting the claimed limit `0`. -/
theorem disproof_proposition_6_1_c_mean :
    ∃ (p α : ℝ) (m : ℕ → ℕ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ℱ : ∀ n, Filtration ℕ (mΩ n)) (X : ∀ n, ℕ → Ω n → ℝ),
      3 / 4 < p ∧ p < 1 ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ n, 1 ≤ m n) ∧ (∀ᶠ n in atTop, m n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α) ∧
      (∀ n, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
        atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, X, hX⟩ := exists_erwArray (7 / 8) (by norm_num) (by norm_num)
    (fun n ↦ initMem (halfMem n))
    (fun n k _ ↦ initMem_subset_range (halfMem n) k)
    (fun n k hk ↦ initMem_nonempty (halfMem_pos n) hk)
  refine ⟨7 / 8, 1 / 2, halfMem, Ω, mΩ, P, hP, ℱ, X,
    by norm_num, by norm_num, by norm_num, by norm_num,
    halfMem_pos, eventually_halfMem_le, tendsto_halfMem_div, hX, fun hzero ↦ ?_⟩
  have h6 := proposition_6_1_c (p := 7 / 8) (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall halfMem_pos) eventually_halfMem_le tendsto_halfMem_div
    (Eventually.of_forall hX)
  have heq := tendsto_nhds_unique h6.1 hzero
  linarith [h6.2.1]

end Papers.arxiv_2110_13497
