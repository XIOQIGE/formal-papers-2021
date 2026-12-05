module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Empirical Mean Estimators and Hoeffding Concentration

This module formalizes the empirical mean reward estimator, measure-theoretic one-sided and
two-sided Hoeffding concentration bounds for independent $[0, 1]$-valued observations, repaired
epoch-$\ell$ sample-budget specializations, and the multi-user estimation failure union bound from
Section IV of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access
using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».empiricalMeanReward` and
  `Papers.«arxiv-2101.04388».empiricalMeanReward_mem_Icc`: empirical mean estimator
  $\hat{\mu}_S(\omega) = \frac{1}{S}\sum_{s=0}^{S-1} X_s(\omega)$ and $[0, 1]$-range preservation.
* `Papers.«arxiv-2101.04388».measureReal_empiricalMeanReward_sub_ge_le`,
  `Papers.«arxiv-2101.04388».measureReal_sub_empiricalMeanReward_ge_le`,
  `Papers.«arxiv-2101.04388».measureReal_abs_empiricalMeanReward_sub_ge_le`,
  `Papers.«arxiv-2101.04388».measureReal_abs_empiricalMeanReward_sub_gt_le`, and
  `Papers.«arxiv-2101.04388».one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le`:
  one-sided and two-sided Hoeffding tail and concentration bounds.
* `Papers.«arxiv-2101.04388».lemma1_one_sided_epoch_bound`,
  `Papers.«arxiv-2101.04388».lemma1_two_sided_cumulative_epoch_tail_bound`,
  `Papers.«arxiv-2101.04388».lemma1_two_sided_cumulative_epoch_bound`,
  `Papers.«arxiv-2101.04388».lemma1_two_sided_shifted_epoch_tail_bound`,
  `Papers.«arxiv-2101.04388».lemma1_two_sided_shifted_epoch_bound`, and
  `Papers.«arxiv-2101.04388».lemma1_single_epoch_bound`: repaired epoch-$\ell$ concentration bounds.
* `Papers.«arxiv-2101.04388».measureReal_exists_est_error_gt_le`,
  `Papers.«arxiv-2101.04388».measureReal_exists_est_error_gt_le_exp_neg_epoch`, and
  `Papers.«arxiv-2101.04388».measureReal_exists_est_error_gt_le_two_mul_exp_neg_epoch`: finite union
  bounds over $(j, m, n) \in \mathrm{Fin}\,K \times \mathrm{Fin}\,M \times \mathrm{Fin}\,N$.

## Source correspondence

* Section IV (`ref.tex`, `\label{sto:mu}`, lines 156–163 and 181–182): `empiricalMeanReward`,
  `empiricalMeanReward_mem_Icc`, `measureReal_empiricalMeanReward_sub_ge_le`,
  `measureReal_sub_empiricalMeanReward_ge_le`, `measureReal_abs_empiricalMeanReward_sub_ge_le`,
  `measureReal_abs_empiricalMeanReward_sub_gt_le`,
  `one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le`,
  `lemma1_one_sided_epoch_bound`, `lemma1_two_sided_cumulative_epoch_bound`,
  `lemma1_two_sided_shifted_epoch_bound`, `lemma1_single_epoch_bound`,
  `measureReal_exists_est_error_gt_le`, `measureReal_exists_est_error_gt_le_exp_neg_epoch`,
  `measureReal_exists_est_error_gt_le_two_mul_exp_neg_epoch`.

## Formalization notes

* In Section IV (`ref.tex`, `\label{sto:mu}`, lines 158–161) of `arXiv:2101.04388v1`, Lemma 1
  states $\mathbb{P}(|\hat{\mu}^j(m, n) - \mu(m, n)| \le \Delta) \ge 1 - e^{-\ell}$ for a single
  epoch of $T_0 = \frac{1}{2\Delta^2}$ samples. For $S = T_0$ independent $[0, 1]$-valued samples,
  Hoeffding's inequality gives $1 - 2 e^{-1}$ (`lemma1_single_epoch_bound`), whereas cumulative
  $S \ge \ell T_0$ samples give one-sided tail $e^{-\ell}$ (`lemma1_one_sided_epoch_bound`) and
  two-sided concentration $1 - 2 e^{-\ell}$ (`lemma1_two_sided_cumulative_epoch_bound`), and
  $S \ge (\ell + \log 2) T_0$ samples give $1 - e^{-\ell}$ (`lemma1_two_sided_shifted_epoch_bound`).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Empirical Mean Estimator and Deviation Identities -/

/-- The empirical mean reward $\hat{\mu}_S(\omega) = \frac{1}{S}\sum_{s=0}^{S-1} X_s(\omega)$
computed from $S$ reward observations $X_0, \dots, X_{S-1}$. -/
noncomputable def empiricalMeanReward {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ) (ω : Ω) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s ∈ Finset.range S, X s ω

lemma empiricalMeanReward_def {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ) (ω : Ω) :
    empiricalMeanReward X S ω = (S : ℝ)⁻¹ * ∑ s ∈ Finset.range S, X s ω := by rfl

@[simp]
lemma empiricalMeanReward_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalMeanReward X 0 ω = 0 := by simp [empiricalMeanReward_def]

/-- If every observation $X_s(\omega)$ with $s < S$ lies in $[0, 1]$, then the empirical mean
reward $\hat{\mu}_S(\omega)$ lies in $[0, 1]$ for every $S \in \mathbb{N}$. -/
theorem empiricalMeanReward_mem_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (S : ℕ) {ω : Ω}
    (hX : ∀ s < S, X s ω ∈ Set.Icc (0 : ℝ) 1) :
    empiricalMeanReward X S ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases S.eq_zero_or_pos with rfl | hS
  · simp
  · have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hNonneg : 0 ≤ ∑ s ∈ Finset.range S, X s ω :=
      Finset.sum_nonneg (fun s hs ↦ (hX s (Finset.mem_range.mp hs)).1)
    have hUpper : ∑ s ∈ Finset.range S, X s ω ≤ (S : ℝ) := by
      calc ∑ s ∈ Finset.range S, X s ω ≤ ∑ _s ∈ Finset.range S, (1 : ℝ) :=
            Finset.sum_le_sum (fun s hs ↦ (hX s (Finset.mem_range.mp hs)).2)
        _ = (S : ℝ) := by simp
    rw [empiricalMeanReward_def]
    refine ⟨mul_nonneg (inv_nonneg.mpr hS_pos.le) hNonneg, ?_⟩
    have hMul := mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hS_pos.le)
    rwa [inv_mul_cancel₀ hS_pos.ne'] at hMul

/-- For $S > 0$, scaling the centered empirical mean $S (\hat{\mu}_S(\omega) - \mu)$ recovers the
sum of centered observations $\sum_{s=0}^{S-1} (X_s(\omega) - \mu)$. -/
lemma mul_empiricalMeanReward_sub_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) {S : ℕ} (hS : 0 < S)
    (μ : ℝ) (ω : Ω) :
    (S : ℝ) * (empiricalMeanReward X S ω - μ) = ∑ s ∈ Finset.range S, (X s ω - μ) := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [empiricalMeanReward_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hS_ne, one_mul]

/-- For $S > 0$, scaling the negated centered empirical mean $S (\mu - \hat{\mu}_S(\omega))$
recovers $\sum_{s=0}^{S-1} -(X_s(\omega) - \mu)$. -/
lemma mul_sub_empiricalMeanReward_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) {S : ℕ} (hS : 0 < S)
    (μ : ℝ) (ω : Ω) :
    (S : ℝ) * (μ - empiricalMeanReward X S ω) = ∑ s ∈ Finset.range S, -(X s ω - μ) := by
  rw [Finset.sum_neg_distrib, ← mul_empiricalMeanReward_sub_eq_sum X hS μ ω]; ring

/-- For $S > 0$, an upper deviation $\Delta \le \hat{\mu}_S(\omega) - \mu$ is equivalent to
$S \Delta \le \sum_{s=0}^{S-1} (X_s(\omega) - \mu)$. -/
lemma le_empiricalMeanReward_sub_iff {Ω : Type*} (X : ℕ → Ω → ℝ) {S : ℕ} (hS : 0 < S)
    (μ Δ : ℝ) (ω : Ω) :
    Δ ≤ empiricalMeanReward X S ω - μ ↔ (S : ℝ) * Δ ≤ ∑ s ∈ Finset.range S, (X s ω - μ) := by
  rw [← mul_empiricalMeanReward_sub_eq_sum X hS μ ω, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hS)]

/-- For $S > 0$, a lower deviation $\Delta \le \mu - \hat{\mu}_S(\omega)$ is equivalent to
$S \Delta \le \sum_{s=0}^{S-1} -(X_s(\omega) - \mu)$. -/
lemma le_sub_empiricalMeanReward_iff {Ω : Type*} (X : ℕ → Ω → ℝ) {S : ℕ} (hS : 0 < S)
    (μ Δ : ℝ) (ω : Ω) :
    Δ ≤ μ - empiricalMeanReward X S ω ↔ (S : ℝ) * Δ ≤ ∑ s ∈ Finset.range S, -(X s ω - μ) := by
  rw [← mul_sub_empiricalMeanReward_eq_sum X hS μ ω, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hS)]

/-! ### Measure-Theoretic One-Sided and Two-Sided Hoeffding Bounds -/

private lemma hasSubgaussianMGF_sub_mean_of_mem_Icc_zero_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {μ : ℝ} (hMeas : AEMeasurable Y P)
    (hBdd : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) (hMean : ∫ ω, Y ω ∂P = μ) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ Y ω - μ) (1 / 4 : ℝ≥0) P := by
  have hSub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hMeas hBdd
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by ext; push_cast; norm_num
  rwa [hMean, hc] at hSub

private lemma hoeffding_exponent_simplify {S : ℕ} (hS : 0 < S) (Δ : ℝ) :
    -((S : ℝ) * Δ) ^ 2 / (2 * (S : ℝ) * ((1 / 4 : ℝ≥0) : ℝ)) = -2 * (S : ℝ) * Δ ^ 2 := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  push_cast; field_simp [hS_ne]; ring

/-- **One-sided upper Hoeffding tail bound** for the empirical mean reward $\hat{\mu}_S$: for
$S > 0$ mutually independent $[0, 1]$-valued random variables $X_0, \dots, X_{S-1}$ with common
expectation $\mu$ and $\Delta \ge 0$,
$$\mathbb{P}(\hat{\mu}_S - \mu \ge \Delta) \le \exp(-2 S \Delta^2).$$ -/
theorem measureReal_empiricalMeanReward_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ ≤ empiricalMeanReward X S ω - μ} ≤ Real.exp (-2 * (S : ℝ) * Δ ^ 2) := by
  have hSet : {ω | Δ ≤ empiricalMeanReward X S ω - μ} =
      {ω | (S : ℝ) * Δ ≤ ∑ s ∈ Finset.range S, (X s ω - μ)} := by
    ext ω; exact le_empiricalMeanReward_sub_iff X hS μ Δ ω
  rw [hSet]
  have hIndep' : ProbabilityTheory.iIndepFun (fun s ω ↦ X s ω - μ) P :=
    hIndep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_sub_const μ)
  have hSub : ∀ s < S, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X s ω - μ) (1 / 4 : ℝ≥0) P :=
    fun s hs ↦ hasSubgaussianMGF_sub_mean_of_mem_Icc_zero_one (hMeas s hs) (hBdd s hs) (hMean s hs)
  have hHoeff :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      hIndep' hSub (mul_nonneg (Nat.cast_nonneg S) hΔ)
  rwa [hoeffding_exponent_simplify hS Δ] at hHoeff

/-- **One-sided lower Hoeffding tail bound** for the empirical mean reward $\hat{\mu}_S$: for
$S > 0$ mutually independent $[0, 1]$-valued random variables $X_0, \dots, X_{S-1}$ with common
expectation $\mu$ and $\Delta \ge 0$,
$$\mathbb{P}(\mu - \hat{\mu}_S \ge \Delta) \le \exp(-2 S \Delta^2).$$ -/
theorem measureReal_sub_empiricalMeanReward_ge_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ ≤ μ - empiricalMeanReward X S ω} ≤ Real.exp (-2 * (S : ℝ) * Δ ^ 2) := by
  have hSet : {ω | Δ ≤ μ - empiricalMeanReward X S ω} =
      {ω | (S : ℝ) * Δ ≤ ∑ s ∈ Finset.range S, -(X s ω - μ)} := by
    ext ω; exact le_sub_empiricalMeanReward_iff X hS μ Δ ω
  rw [hSet]
  have hIndep' : ProbabilityTheory.iIndepFun (fun s ω ↦ -(X s ω - μ)) P :=
    hIndep.comp (fun _ x ↦ -(x - μ)) (fun _ ↦ (measurable_sub_const μ).neg)
  have hSub :
      ∀ s < S, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ -(X s ω - μ)) (1 / 4 : ℝ≥0) P :=
    fun s hs ↦
      (hasSubgaussianMGF_sub_mean_of_mem_Icc_zero_one (hMeas s hs) (hBdd s hs) (hMean s hs)).neg
  have hHoeff :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      hIndep' hSub (mul_nonneg (Nat.cast_nonneg S) hΔ)
  rwa [hoeffding_exponent_simplify hS Δ] at hHoeff

/-- **Two-sided weak Hoeffding deviation bound** for the empirical mean reward $\hat{\mu}_S$:
$$\mathbb{P}(|\hat{\mu}_S - \mu| \ge \Delta) \le 2 \exp(-2 S \Delta^2).$$ -/
theorem measureReal_abs_empiricalMeanReward_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ ≤ |empiricalMeanReward X S ω - μ|} ≤
      2 * Real.exp (-2 * (S : ℝ) * Δ ^ 2) := by
  have hSub : {ω | Δ ≤ |empiricalMeanReward X S ω - μ|} ⊆
      {ω | Δ ≤ empiricalMeanReward X S ω - μ} ∪ {ω | Δ ≤ μ - empiricalMeanReward X S ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hUpper := measureReal_empiricalMeanReward_sub_ge_le P hS hΔ hIndep hMeas hBdd hMean
  have hLower := measureReal_sub_empiricalMeanReward_ge_le P hS hΔ hIndep hMeas hBdd hMean
  calc
    P.real {ω | Δ ≤ |empiricalMeanReward X S ω - μ|}
        ≤ P.real ({ω | Δ ≤ empiricalMeanReward X S ω - μ} ∪
            {ω | Δ ≤ μ - empiricalMeanReward X S ω}) := measureReal_mono hSub
    _ ≤ P.real {ω | Δ ≤ empiricalMeanReward X S ω - μ} +
          P.real {ω | Δ ≤ μ - empiricalMeanReward X S ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (S : ℝ) * Δ ^ 2) + Real.exp (-2 * (S : ℝ) * Δ ^ 2) :=
          add_le_add hUpper hLower
    _ = 2 * Real.exp (-2 * (S : ℝ) * Δ ^ 2) := by ring

/-- **Two-sided strict Hoeffding deviation bound** for the empirical mean reward $\hat{\mu}_S$:
$$\mathbb{P}(|\hat{\mu}_S - \mu| > \Delta) \le 2 \exp(-2 S \Delta^2).$$ -/
theorem measureReal_abs_empiricalMeanReward_sub_gt_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ < |empiricalMeanReward X S ω - μ|} ≤
      2 * Real.exp (-2 * (S : ℝ) * Δ ^ 2) := by
  have hSub : {ω | Δ < |empiricalMeanReward X S ω - μ|} ⊆
      {ω | Δ ≤ |empiricalMeanReward X S ω - μ|} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω
  exact (measureReal_mono hSub).trans
    (measureReal_abs_empiricalMeanReward_sub_ge_le P hS hΔ hIndep hMeas hBdd hMean)

/-- **Two-sided Hoeffding concentration bound** for the empirical mean reward $\hat{\mu}_S$:
$$\mathbb{P}(|\hat{\mu}_S - \mu| \le \Delta) \ge 1 - 2 \exp(-2 S \Delta^2).$$ -/
theorem one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 ≤ Δ)
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    1 - 2 * Real.exp (-2 * (S : ℝ) * Δ ^ 2) ≤
      P.real {ω | |empiricalMeanReward X S ω - μ| ≤ Δ} := by
  have hTail := measureReal_abs_empiricalMeanReward_sub_gt_le P hS hΔ hIndep hMeas hBdd hMean
  have hSdiff : Set.univ \ {ω | Δ < |empiricalMeanReward X S ω - μ|} =
      {ω | |empiricalMeanReward X S ω - μ| ≤ Δ} := by ext ω; simp [not_lt]
  have hCompl := le_measureReal_sdiff (μ := P) (s₁ := Set.univ)
    (s₂ := {ω | Δ < |empiricalMeanReward X S ω - μ|})
  rw [hSdiff, probReal_univ] at hCompl
  linarith

/-! ### Epoch-Indexed Sample-Budget Specializations -/

private lemma exp_neg_two_mul_sq_le_of_estimationSampleSize_le
    {S : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ) (hS_ge : α * estimationSampleSize Δ ≤ (S : ℝ)) :
    Real.exp (-2 * (S : ℝ) * Δ ^ 2) ≤ Real.exp (-α) := by
  rw [estimationSampleSize_def] at hS_ge
  have h2Δ : 0 < 2 * Δ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hS_ge (le_of_lt h2Δ)
  have hEq : α * (1 / (2 * Δ ^ 2)) * (2 * Δ ^ 2) = α := by field_simp [ne_of_gt h2Δ]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma two_mul_exp_neg_add_log_two (ℓ : ℕ) :
    2 * Real.exp (-((ℓ : ℝ) + Real.log 2)) = Real.exp (-(ℓ : ℝ)) := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- **One-sided epoch-$\ell$ Hoeffding bound**: when $S \ge \ell T_0 = \frac{\ell}{2\Delta^2}$
with $\Delta > 0$ and $S > 0$, both one-sided estimation error tails are at most $e^{-\ell}$. -/
theorem lemma1_one_sided_epoch_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S ℓ : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : (ℓ : ℝ) * estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ ≤ empiricalMeanReward X S ω - μ} ≤ Real.exp (-(ℓ : ℝ)) ∧
      P.real {ω | Δ ≤ μ - empiricalMeanReward X S ω} ≤ Real.exp (-(ℓ : ℝ)) := by
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples
  exact
    ⟨(measureReal_empiricalMeanReward_sub_ge_le P hS hΔ.le hIndep hMeas hBdd hMean).trans hExp,
      (measureReal_sub_empiricalMeanReward_ge_le P hS hΔ.le hIndep hMeas hBdd hMean).trans hExp⟩

/-- **Two-sided cumulative-epoch tail bound**: when $S \ge \ell T_0 = \frac{\ell}{2\Delta^2}$
samples are collected ($\Delta > 0$, $S > 0$), $\mathbb{P}(|\hat{\mu}_S - \mu| > \Delta) \le
2 e^{-\ell}$. -/
theorem lemma1_two_sided_cumulative_epoch_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S ℓ : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : (ℓ : ℝ) * estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ < |empiricalMeanReward X S ω - μ|} ≤ 2 * Real.exp (-(ℓ : ℝ)) := by
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples
  have hTail := measureReal_abs_empiricalMeanReward_sub_gt_le P hS hΔ.le hIndep hMeas hBdd hMean
  linarith

/-- **Two-sided cumulative-epoch Hoeffding bound**: when $S \ge \ell T_0 = \frac{\ell}{2\Delta^2}$
samples are aggregated ($\Delta > 0$, $S > 0$), $|\hat{\mu}_S - \mu| \le \Delta$ holds with
probability at least $1 - 2 e^{-\ell}$. -/
theorem lemma1_two_sided_cumulative_epoch_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S ℓ : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : (ℓ : ℝ) * estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    1 - 2 * Real.exp (-(ℓ : ℝ)) ≤
      P.real {ω | |empiricalMeanReward X S ω - μ| ≤ Δ} := by
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples
  have hBase := one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le
    P hS hΔ.le hIndep hMeas hBdd hMean
  linarith

/-- **Two-sided shifted-budget epoch tail bound**: when
$S \ge (\ell + \log 2) T_0 = \frac{\ell + \log 2}{2\Delta^2}$ samples are collected ($\Delta > 0$,
$S > 0$), $\mathbb{P}(|\hat{\mu}_S - \mu| > \Delta) \le e^{-\ell}$. -/
theorem lemma1_two_sided_shifted_epoch_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S ℓ : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : ((ℓ : ℝ) + Real.log 2) * estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    P.real {ω | Δ < |empiricalMeanReward X S ω - μ|} ≤ Real.exp (-(ℓ : ℝ)) := by
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples
  have hTail := measureReal_abs_empiricalMeanReward_sub_gt_le P hS hΔ.le hIndep hMeas hBdd hMean
  have hLog := two_mul_exp_neg_add_log_two ℓ
  linarith

/-- **Two-sided shifted-budget epoch Hoeffding bound**: when
$S \ge (\ell + \log 2) T_0 = \frac{\ell + \log 2}{2\Delta^2}$ samples are collected ($\Delta > 0$,
$S > 0$), $|\hat{\mu}_S - \mu| \le \Delta$ holds with probability at least $1 - e^{-\ell}$. -/
theorem lemma1_two_sided_shifted_epoch_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S ℓ : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : ((ℓ : ℝ) + Real.log 2) * estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    1 - Real.exp (-(ℓ : ℝ)) ≤
      P.real {ω | |empiricalMeanReward X S ω - μ| ≤ Δ} := by
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples
  have hBase := one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le
    P hS hΔ.le hIndep hMeas hBdd hMean
  have hLog := two_mul_exp_neg_add_log_two ℓ
  linarith

/-- **Single-epoch Hoeffding bound**: when a single epoch collects $S \ge T_0 = \frac{1}{2\Delta^2}$
samples ($\Delta > 0$, $S > 0$), $|\hat{\mu}_S - \mu| \le \Delta$ holds with probability at least
$1 - 2 e^{-1}$. -/
theorem lemma1_single_epoch_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {S : ℕ} {μ Δ : ℝ} (hS : 0 < S) (hΔ : 0 < Δ)
    (hSamples : estimationSampleSize Δ ≤ (S : ℝ))
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ s < S, AEMeasurable (X s) P)
    (hBdd : ∀ s < S, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ s < S, ∫ ω, X s ω ∂P = μ) :
    1 - 2 * Real.exp (-1) ≤
      P.real {ω | |empiricalMeanReward X S ω - μ| ≤ Δ} := by
  have hSamples' : (1 : ℝ) * estimationSampleSize Δ ≤ (S : ℝ) := by linarith
  have hExp := exp_neg_two_mul_sq_le_of_estimationSampleSize_le hΔ hSamples'
  have hBase :=
    one_sub_two_mul_exp_le_measureReal_abs_empiricalMeanReward_sub_le
      P hS hΔ.le hIndep hMeas hBdd hMean
  linarith

/-! ### Multi-User Union Bound over Users, Channels, and Occupancies -/

/-- **Multi-user estimation failure union bound**: if for each user $j \in \mathrm{Fin}\,K$,
channel $m \in \mathrm{Fin}\,M$, and occupancy index $n \in \mathrm{Fin}\,N$ (occupancy level
$n + 1 \in \{1, \dots, N\}$), $\mathbb{P}(|\hat{\mu}^j(m, n + 1) - \mu(m, n + 1)| > \Delta) \le p$,
then $\mathbb{P}(\exists j, m, n,\; |\hat{\mu}^j(m, n + 1) - \mu(m, n + 1)| > \Delta) \le
K M N p$. -/
theorem measureReal_exists_est_error_gt_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M N : ℕ} (μ : Fin M → ℕ → ℝ) (μHat : Fin K → Fin M → Fin N → Ω → ℝ) (Δ p : ℝ)
    (hBound : ∀ (j : Fin K) (m : Fin M) (n : Fin N),
      P.real {ω | Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤ p) :
    P.real {ω | ∃ j : Fin K, ∃ m : Fin M, ∃ n : Fin N,
      Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤ (K : ℝ) * (M : ℝ) * (N : ℝ) * p := by
  let E : Fin K × Fin M × Fin N → Set Ω :=
    fun idx ↦ {ω | Δ < |μHat idx.1 idx.2.1 idx.2.2 ω - μ idx.2.1 (idx.2.2.1 + 1)|}
  have hEq : {ω | ∃ j : Fin K, ∃ m : Fin M, ∃ n : Fin N,
      Δ < |μHat j m n ω - μ m (n.1 + 1)|} = ⋃ idx : Fin K × Fin M × Fin N, E idx := by
    ext ω; simp [E, Prod.exists]
  rw [hEq]
  calc
    P.real (⋃ idx : Fin K × Fin M × Fin N, E idx)
        ≤ ∑ idx : Fin K × Fin M × Fin N, P.real (E idx) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _idx : Fin K × Fin M × Fin N, p :=
          Finset.sum_le_sum (fun idx _ ↦ hBound idx.1 idx.2.1 idx.2.2)
    _ = (K : ℝ) * (M : ℝ) * (N : ℝ) * p := by simp [mul_assoc]

/-- Specialization of `measureReal_exists_est_error_gt_le` to per-arm tail bound $p = e^{-\ell}$
at epoch $\ell$, yielding the failure probability bound $K M N e^{-\ell}$. -/
theorem measureReal_exists_est_error_gt_le_exp_neg_epoch
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M N : ℕ} (μ : Fin M → ℕ → ℝ) (μHat : Fin K → Fin M → Fin N → Ω → ℝ) (Δ : ℝ) (ℓ : ℕ)
    (hBound : ∀ (j : Fin K) (m : Fin M) (n : Fin N),
      P.real {ω | Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤ Real.exp (-(ℓ : ℝ))) :
    P.real {ω | ∃ j : Fin K, ∃ m : Fin M, ∃ n : Fin N,
      Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤
      (K : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(ℓ : ℝ)) :=
  measureReal_exists_est_error_gt_le P μ μHat Δ (Real.exp (-(ℓ : ℝ))) hBound

/-- Specialization of `measureReal_exists_est_error_gt_le` to the two-sided Hoeffding tail bound
$p = 2 e^{-\ell}$ at epoch $\ell$, yielding $2 K M N e^{-\ell}$. -/
theorem measureReal_exists_est_error_gt_le_two_mul_exp_neg_epoch
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M N : ℕ} (μ : Fin M → ℕ → ℝ) (μHat : Fin K → Fin M → Fin N → Ω → ℝ) (Δ : ℝ) (ℓ : ℕ)
    (hBound : ∀ (j : Fin K) (m : Fin M) (n : Fin N),
      P.real {ω | Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤ 2 * Real.exp (-(ℓ : ℝ))) :
    P.real {ω | ∃ j : Fin K, ∃ m : Fin M, ∃ n : Fin N,
      Δ < |μHat j m n ω - μ m (n.1 + 1)|} ≤
      2 * (K : ℝ) * (M : ℝ) * (N : ℝ) * Real.exp (-(ℓ : ℝ)) := by
  have h := measureReal_exists_est_error_gt_le P μ μHat Δ (2 * Real.exp (-(ℓ : ℝ))) hBound
  linarith

end Papers.arxiv_2101_04388
