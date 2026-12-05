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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_04388.DynamicRegret
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.RegretNonnegativity
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Dynamic Regret Non-Negativity, Asymptotic Order, and Sub-Linearity (Section V)

This module proves expected dynamic system regret non-negativity
(`0 ≤ dynamicStochasticIntervalRegret` and `0 ≤ dynamicStochasticExpectedRegret`) for
`dynamicPolicyReward`, asymptotic order $O(T^{1/2}\log T + \kappa_T T^{1/2})$ both for the bound
functions and directly for `dynamicStochasticExpectedRegret`, and end-to-end sub-linearity
$\lim_{T \to \infty} \frac{1}{T}\mathbb{E}[R(T)] = 0$ when $\kappa_T \le C_\kappa T^\zeta$ with
$\zeta < 1 / 2$, from Section V of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli,
*Dynamic Spectrum Access using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».dynamicStochasticIntervalRegret_dynamicPolicyReward_nonneg` and
  `Papers.«arxiv-2101.04388».dynamicStochasticExpectedRegret_dynamicPolicyReward_nonneg`:
  non-negativity of expected dynamic regret for `dynamicPolicyReward`.
* `Papers.«arxiv-2101.04388».dynamicRegretBoundWithTau_isBigO`,
  `Papers.«arxiv-2101.04388».dynamicRegretBoundTwoSidedLog2_isBigO`, and
  `Papers.«arxiv-2101.04388».dynamicPolicy_stochasticExpectedRegret_isBigO`:
  $O(T^{1/2}\log T + \kappa_T T^{1/2})$ asymptotic order for the bound functions and directly for
  `dynamicStochasticExpectedRegret` of `dynamicPolicyReward`.
* `Papers.«arxiv-2101.04388».tendsto_dynamicRegretBoundWithTau_div_atTop_zero`,
  `Papers.«arxiv-2101.04388».tendsto_dynamicRegretBoundTwoSidedLog2_div_atTop_zero`, and
  `Papers.«arxiv-2101.04388».tendsto_dynamicPolicy_regret_div_atTop_zero`:
  end-to-end sub-linear expected dynamic regret for $\kappa_T \le C_\kappa T^\zeta$ ($\zeta < 1/2$).

## Source correspondence

* Section V (`ref.tex`, `\label{sec:dynm}`, lines 193, 219, and 247).
-/

public section

namespace Papers.arxiv_2101_04388

open Filter MeasureTheory
open scoped Topology

/-! ### Non-Negativity of Dynamic Expected System Regret -/

/-- **Dynamic interval expected regret non-negativity**
$0 \le \mathrm{dynamicStochasticIntervalRegret}$ for `dynamicPolicyReward` over any finite slot set
$S \subseteq \mathbb{N}$. -/
theorem dynamicStochasticIntervalRegret_dynamicPolicyReward_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (τNat S0 Tx : ℕ) (S : Finset ℕ)
    (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t ∈ S, ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    0 ≤ dynamicStochasticIntervalRegret P μ K_seq kStar_seq S
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) := by
  rw [dynamicStochasticIntervalRegret_def]
  refine Finset.sum_nonneg (fun t ht ↦ sub_nonneg.mpr ?_)
  have hEq : (∑ j : Fin (K_seq t),
      ∫ ω, dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P) =
    ∑ j : Fin (K_seq t),
      ∫ ω, decentralizedPolicyReward (restrictUserRewards (hK_seq t) Y)
        (superEpochOffsetNat τNat (completedSuperEpochs τNat t)) N S0 Tx
        (hK_seq t) hM hS0 t j ω ∂P := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    exact integral_congr_ae (Eventually.of_forall (fun ω ↦
      dynamicPolicyReward_def Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω))
  rw [hEq]
  exact sum_integral_decentralizedPolicyReward_le_systemReward P
    (superEpochOffsetNat τNat (completedSuperEpochs τNat t)) S0 Tx
    (hK_seq t) hM hS0 hμ (hkStar_seq t)
    (restrictUserRewards (hK_seq t) Y)
    (restrictUserRewards_iIndepFun (hK_seq t) Y hIndep)
    (fun s j m n ↦ by
      rw [show restrictUserRewards (hK_seq t) Y s j m n = Y s (Fin.castLE (hK_seq t) j) m n by
        ext ω; exact restrictUserRewards_def _ _ _ _ _ _ _]
      exact hMeas s (Fin.castLE (hK_seq t) j) m n)
    (fun s j m n ω ↦ by
      rw [restrictUserRewards_def]; exact hBdd s (Fin.castLE (hK_seq t) j) m n ω)
    (superEpochOffsetNat_completedSuperEpochs_le τNat t)
    (fun j m n hn ↦ by
      simp_rw [restrictUserRewards_def]; exact hMean t ht (Fin.castLE (hK_seq t) j) m n hn)

/-- **Dynamic expected system regret non-negativity**
$0 \le \mathrm{dynamicStochasticExpectedRegret}$ for `dynamicPolicyReward` over any horizon
$T \in \mathbb{N}$. -/
theorem dynamicStochasticExpectedRegret_dynamicPolicyReward_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (τNat S0 Tx T : ℕ)
    (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < T, ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    0 ≤ dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) := by
  rw [dynamicStochasticExpectedRegret_def]
  exact dynamicStochasticIntervalRegret_dynamicPolicyReward_nonneg P τNat S0 Tx (Finset.range T)
    hM hS0 hμ hK_seq hkStar_seq Y hIndep hMeas hBdd
    (fun t ht ↦ hMean t (Finset.mem_range.mp ht))

/-! ### Asymptotic Order $O(T^{1/2}\log T + \kappa_T T^{1/2})$ and Sub-Linearity ($\zeta < 1/2$) -/

private lemma isBigO_dynamicTemplate (A B D : ℝ) {κ : ℝ → ℝ} (hκ : ∀ᶠ T in atTop, 0 ≤ κ T) :
    (fun T : ℝ ↦
      Real.sqrt (2 * T) * A + (Real.sqrt (2 * T) + 1) * Real.log (2 * T) * B +
        κ T * Real.sqrt (2 * T) * D) =O[atTop]
      (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ)) := by
  set C1 : ℝ := Real.sqrt 2 * |A| + 2 * (Real.sqrt 2 + 1) * |B|
  set C2 : ℝ := Real.sqrt 2 * |D|
  refine Asymptotics.IsBigO.of_bound (C1 + C2) ?_
  filter_upwards [hκ, eventually_ge_atTop (Real.exp 1)] with T hκT hT
  have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h1T : (1 : ℝ) ≤ T := (show (1 : ℝ) ≤ 2 by norm_num).trans (h2e.le.trans hT)
  have hT_pos : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hT
  have hlog2_lt : Real.log 2 < 1 := by simpa using Real.log_lt_log (by norm_num) h2e
  have hsqrt_nonneg : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  have h1_le_sqrt : 1 ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow T]; exact Real.one_le_sqrt.mpr h1T
  have hsqrt2T : Real.sqrt (2 * T) = Real.sqrt 2 * T ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow T]
  have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hT_pos.ne']; linarith
  have hlog2T_nonneg : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hBase1 : 0 ≤ T ^ (1 / 2 : ℝ) * Real.log T := by positivity
  have hBase2 : 0 ≤ κ T * T ^ (1 / 2 : ℝ) := mul_nonneg hκT hsqrt_nonneg
  have hNormEq : ‖T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ)‖ =
      T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hBase1 hBase2)]
  have hT1 : |Real.sqrt (2 * T) * A| ≤ Real.sqrt 2 * |A| * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt2T]
    calc Real.sqrt 2 * T ^ (1 / 2 : ℝ) * |A|
        = (Real.sqrt 2 * |A| * T ^ (1 / 2 : ℝ)) * 1 := by ring
      _ ≤ (Real.sqrt 2 * |A| * T ^ (1 / 2 : ℝ)) * Real.log T :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = Real.sqrt 2 * |A| * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring
  have hT2 : |(Real.sqrt (2 * T) + 1) * Real.log (2 * T) * B| ≤
      2 * (Real.sqrt 2 + 1) * |B| * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (2 * T) + 1),
      abs_of_nonneg hlog2T_nonneg, hsqrt2T]
    have hSumLe : Real.sqrt 2 * T ^ (1 / 2 : ℝ) + 1 ≤ (Real.sqrt 2 + 1) * T ^ (1 / 2 : ℝ) := by
      nlinarith
    have hProdLe : (Real.sqrt 2 * T ^ (1 / 2 : ℝ) + 1) * Real.log (2 * T) ≤
        ((Real.sqrt 2 + 1) * T ^ (1 / 2 : ℝ)) * (2 * Real.log T) :=
      mul_le_mul hSumLe hlog2T hlog2T_nonneg (by positivity)
    calc (Real.sqrt 2 * T ^ (1 / 2 : ℝ) + 1) * Real.log (2 * T) * |B|
        ≤ ((Real.sqrt 2 + 1) * T ^ (1 / 2 : ℝ)) * (2 * Real.log T) * |B| :=
          mul_le_mul_of_nonneg_right hProdLe (abs_nonneg B)
      _ = 2 * (Real.sqrt 2 + 1) * |B| * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring
  have hT3 : |κ T * Real.sqrt (2 * T) * D| ≤ C2 * (κ T * T ^ (1 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hκT, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt2T]
    dsimp only [C2]; ring_nf; rfl
  rw [Real.norm_eq_abs, hNormEq]
  calc |Real.sqrt (2 * T) * A + (Real.sqrt (2 * T) + 1) * Real.log (2 * T) * B +
          κ T * Real.sqrt (2 * T) * D|
      ≤ |Real.sqrt (2 * T) * A| + |(Real.sqrt (2 * T) + 1) * Real.log (2 * T) * B| +
          |κ T * Real.sqrt (2 * T) * D| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C1 * (T ^ (1 / 2 : ℝ) * Real.log T) + C2 * (κ T * T ^ (1 / 2 : ℝ)) := by
          dsimp only [C1]; linarith [hT1, hT2, hT3]
    _ ≤ (C1 + C2) * (T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ)) := by
          have h1 : 0 ≤ C1 := by dsimp only [C1]; positivity
          have h2 : 0 ≤ C2 := by dsimp only [C2]; positivity
          nlinarith

/-- **Asymptotic order** $O(T^{1/2}\log T + \kappa_T T^{1/2})$ of `dynamicRegretBoundWithTau`
(`ref.tex`, lines 219 and 247). -/
theorem dynamicRegretBoundWithTau_isBigO (M N : ℕ) (τ Δ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ᶠ T in atTop, 0 ≤ κ T) :
    (fun T : ℝ ↦ dynamicRegretBoundWithTau M N τ Δ T (κ T)) =O[atTop]
      (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ)) := by
  have hEq : (fun T : ℝ ↦ dynamicRegretBoundWithTau M N τ Δ T (κ T)) = fun T : ℝ ↦
      Real.sqrt (2 * T) * (((M : ℝ) * (N : ℝ)) ^ 3 * dynamicConstC τ Δ) +
        (Real.sqrt (2 * T) + 1) * Real.log (2 * T) *
          (((M : ℝ) * (N : ℝ)) ^ 3 / (4 * Δ ^ 2)) +
        κ T * Real.sqrt (2 * T) * ((M : ℝ) * (N : ℝ) * τ) := by
    ext T; rw [dynamicRegretBoundWithTau_def, dynamicStationaryBound_def]; ring
  rw [hEq]
  exact isBigO_dynamicTemplate _ _ _ hκ

/-- **Asymptotic order** $O(T^{1/2}\log T + \kappa_T T^{1/2})$ of `dynamicRegretBoundTwoSidedLog2`
(`ref.tex`, lines 219 and 247). -/
theorem dynamicRegretBoundTwoSidedLog2_isBigO (M N : ℕ) (τ S0 : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ᶠ T in atTop, 0 ≤ κ T) :
    (fun T : ℝ ↦ dynamicRegretBoundTwoSidedLog2 M N τ S0 T (κ T)) =O[atTop]
      (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T + κ T * T ^ (1 / 2 : ℝ)) := by
  have hEq : (fun T : ℝ ↦ dynamicRegretBoundTwoSidedLog2 M N τ S0 T (κ T)) = fun T : ℝ ↦
      Real.sqrt (2 * T) *
          (((M : ℝ) * (N : ℝ)) ^ 3 * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2))) +
        (Real.sqrt (2 * T) + 1) * Real.log (2 * T) *
          (((M : ℝ) * (N : ℝ)) ^ 3 * S0 / (2 * Real.log 2)) +
        κ T * Real.sqrt (2 * T) * ((M : ℝ) * (N : ℝ) * τ) := by
    ext T; simp only [dynamicRegretBoundTwoSidedLog2_def, Real.logb]; ring
  rw [hEq]
  exact isBigO_dynamicTemplate _ _ _ hκ

/-- **End-to-end asymptotic order** $O(T^{1/2}\log T + \kappa_T T^{1/2})$ directly for the expected
dynamic regret `dynamicStochasticExpectedRegret` of `dynamicPolicyReward` over integer horizons
$T \to \infty$ (`ref.tex`, lines 219 and 247). -/
theorem dynamicPolicy_stochasticExpectedRegret_isBigO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (S0 Tx τNat : ℕ)
    (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    {Er : ℕ → Finset ℕ} (hEr : ∀ r, Er r ⊆ Finset.Icc 1 r)
    {κ : ℕ → ℝ}
    (hκ : ∀ᶠ T in atTop, ((Er (completedSuperEpochs τNat T)).card : ℝ) ≤ κ T)
    {K_sup : ℕ → ℕ}
    (hK_stat : ∀ r, ∀ i ∈ (Finset.Icc 1 r) \ Er r,
      ∀ t ∈ superEpochSlotsSet τNat i, K_seq t = K_sup i)
    {kStar_sup : ℕ → Fin M → ℕ} {J2_sup : ℕ → ℝ}
    (hkStar_sup : ∀ i, 1 ≤ K_sup i → IsOptimalConfig (K_sup i) μ (kStar_sup i))
    (hUnique : ∀ i, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsOptimalConfig (K_sup i) μ k → k = kStar_sup i)
    (hJ : ∀ i, 1 ≤ K_sup i → J2_sup i < systemReward μ (kStar_sup i))
    (hGap : ∀ i, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsFeasibleConfig (K_sup i) k → ¬IsOptimalConfig (K_sup i) μ k →
        systemReward μ k ≤ J2_sup i)
    (hSample : ∀ i, 1 ≤ K_sup i →
      estimationSampleSize (rewardGapDelta M N (systemReward μ (kStar_sup i)) (J2_sup i)) ≤
        (S0 : ℝ))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ (t : ℕ) (j : Fin (M * N)) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    (fun T : ℕ ↦ dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0)) =O[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ) +
        κ T * (T : ℝ) ^ (1 / 2 : ℝ)) := by
  have hκ0 : ∀ᶠ T in atTop, 0 ≤ κ T := hκ.mono (fun _ h ↦ (Nat.cast_nonneg _).trans h)
  set MN3 : ℝ := ((M : ℝ) * (N : ℝ)) ^ 3
  set C2 : ℝ := (S0 : ℝ) * Real.logb 2 (τNat : ℝ) + 4 / (Real.exp 1 - 2)
  set A : ℝ := MN3 * C2 + (M : ℝ) * (N : ℝ) * (τNat : ℝ)
  set B : ℝ := MN3 * (S0 : ℝ) / (2 * Real.log 2)
  set D : ℝ := (M : ℝ) * (N : ℝ) * (τNat : ℝ)
  set C1 : ℝ := Real.sqrt 2 * |A| + 2 * (Real.sqrt 2 + 1) * |B| + |(M : ℝ) * (N : ℝ) * (τNat : ℝ)|
  set C_chg : ℝ := Real.sqrt 2 * |D|
  refine Asymptotics.IsBigO.of_bound (C1 + C_chg) ?_
  filter_upwards [hκ0, hκ, eventually_ge_atTop (max τNat 3)] with T hκT0 hκT hT_max
  have hT_ge_τ : τNat ≤ T := (le_max_left τNat 3).trans hT_max
  have hT_ge3 : 3 ≤ T := (le_max_right τNat 3).trans hT_max
  have hT_ge_e : Real.exp 1 ≤ (T : ℝ) := by
    have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    exact he3.le.trans (by exact_mod_cast hT_ge3)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1T : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hlog1 : 1 ≤ Real.log (T : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hT_ge_e
  have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hlog2_lt : Real.log 2 < 1 := by simpa using Real.log_lt_log (by norm_num) h2e
  have hlog2T : Real.log (2 * (T : ℝ)) ≤ 2 * Real.log (T : ℝ) := by
    rw [Real.log_mul (by norm_num) hT_pos.ne']; linarith
  have hlog2T_nonneg : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt_nonneg : 0 ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have h1_le_sqrt : 1 ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow (T : ℝ)]; exact Real.one_le_sqrt.mpr h1T
  have hsqrt2T : Real.sqrt (2 * (T : ℝ)) = Real.sqrt 2 * (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (T : ℝ)]
  have hNonneg : 0 ≤ dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) :=
    dynamicStochasticExpectedRegret_dynamicPolicyReward_nonneg P τNat S0 Tx T hM hS0
      hμ hK_seq hkStar_seq Y hIndep hMeas hBdd (fun t _ ↦ hMean t)
  let r := completedSuperEpochs τNat T
  have hUpper : dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
    dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) (κ T) +
      (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) :=
    theorem2_dynamicStochasticExpectedRegret_any_horizon P S0 Tx τNat r T
      (one_le_completedSuperEpochs hτ hT_ge_τ) hτ hM hN hS0
      (superEpochOffsetNat_completedSuperEpochs_le τNat T)
      (lt_superEpochOffsetNat_completedSuperEpochs_succ hτ T).le
      hμ hK_seq hkStar_seq (hEr r) hκT (hK_stat r)
      (fun i _ hi ↦ hkStar_sup i hi) (fun i _ hi ↦ hUnique i hi) (fun i _ hi ↦ hJ i hi)
      (fun i _ hi ↦ hGap i hi) (fun i _ hi ↦ hSample i hi)
      Y hIndep hMeas hBdd (fun t _ ↦ hMean t)
  have hDecomp : dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) (κ T) +
      (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) =
    Real.sqrt (2 * (T : ℝ)) * A + (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) * B +
      (M : ℝ) * (N : ℝ) * (τNat : ℝ) + κ T * Real.sqrt (2 * (T : ℝ)) * D := by
    rw [dynamicRegretBoundTwoSidedLog2_def,
      show Real.logb 2 (2 * (T : ℝ)) = Real.log (2 * (T : ℝ)) / Real.log 2 from rfl]
    dsimp [A, B, D, MN3, C2]; ring
  have hT1 : Real.sqrt (2 * (T : ℝ)) * A ≤
      Real.sqrt 2 * |A| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) := by
    have hleA : A ≤ |A| := le_abs_self A
    calc Real.sqrt (2 * (T : ℝ)) * A
        ≤ Real.sqrt (2 * (T : ℝ)) * |A| := mul_le_mul_of_nonneg_left hleA (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * |A| * (T : ℝ) ^ (1 / 2 : ℝ)) * 1 := by rw [hsqrt2T]; ring
      _ ≤ (Real.sqrt 2 * |A| * (T : ℝ) ^ (1 / 2 : ℝ)) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = Real.sqrt 2 * |A| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) := by ring
  have hT2 : (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) * B ≤
      2 * (Real.sqrt 2 + 1) * |B| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) := by
    have hleB : B ≤ |B| := le_abs_self B
    have hSumLe : Real.sqrt 2 * (T : ℝ) ^ (1 / 2 : ℝ) + 1 ≤
        (Real.sqrt 2 + 1) * (T : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
    have hProdLe : (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) ≤
        ((Real.sqrt 2 + 1) * (T : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log (T : ℝ)) := by
      rw [hsqrt2T]
      exact mul_le_mul hSumLe hlog2T hlog2T_nonneg (by positivity)
    calc (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) * B
        ≤ (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) * |B| :=
          mul_le_mul_of_nonneg_left hleB (by positivity)
      _ ≤ ((Real.sqrt 2 + 1) * (T : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log (T : ℝ)) * |B| :=
          mul_le_mul_of_nonneg_right hProdLe (abs_nonneg B)
      _ = 2 * (Real.sqrt 2 + 1) * |B| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) := by ring
  have hT3 : (M : ℝ) * (N : ℝ) * (τNat : ℝ) ≤
      |(M : ℝ) * (N : ℝ) * (τNat : ℝ)| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) := by
    have h1_prod : 1 ≤ (T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ) := by nlinarith
    calc (M : ℝ) * (N : ℝ) * (τNat : ℝ)
        ≤ |(M : ℝ) * (N : ℝ) * (τNat : ℝ)| * 1 := by
          rw [mul_one]; exact le_abs_self _
      _ ≤ |(M : ℝ) * (N : ℝ) * (τNat : ℝ)| * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_prod (abs_nonneg _)
  have hT4 : κ T * Real.sqrt (2 * (T : ℝ)) * D ≤
      C_chg * (κ T * (T : ℝ) ^ (1 / 2 : ℝ)) := by
    have hleD : D ≤ |D| := le_abs_self D
    calc κ T * Real.sqrt (2 * (T : ℝ)) * D
        ≤ κ T * Real.sqrt (2 * (T : ℝ)) * |D| :=
          mul_le_mul_of_nonneg_left hleD (mul_nonneg hκT0 (Real.sqrt_nonneg _))
      _ = C_chg * (κ T * (T : ℝ) ^ (1 / 2 : ℝ)) := by rw [hsqrt2T]; dsimp [C_chg]; ring
  have hBaseNonneg : 0 ≤ (T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ) +
      κ T * (T : ℝ) ^ (1 / 2 : ℝ) :=
    add_nonneg (by positivity) (mul_nonneg hκT0 hsqrt_nonneg)
  rw [Real.norm_of_nonneg hNonneg, Real.norm_of_nonneg hBaseNonneg]
  have hC1_0 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hCchg_0 : 0 ≤ C_chg := by dsimp [C_chg]; positivity
  have hBase1_0 : 0 ≤ (T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ) := by positivity
  have hBase2_0 : 0 ≤ κ T * (T : ℝ) ^ (1 / 2 : ℝ) := mul_nonneg hκT0 hsqrt_nonneg
  calc dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
          (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0)
      ≤ Real.sqrt (2 * (T : ℝ)) * A +
          (Real.sqrt (2 * (T : ℝ)) + 1) * Real.log (2 * (T : ℝ)) * B +
          (M : ℝ) * (N : ℝ) * (τNat : ℝ) + κ T * Real.sqrt (2 * (T : ℝ)) * D := by
          linarith [hUpper, hDecomp]
    _ ≤ C1 * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ)) +
          C_chg * (κ T * (T : ℝ) ^ (1 / 2 : ℝ)) := by
          dsimp [C1]; linarith [hT1, hT2, hT3, hT4]
    _ ≤ (C1 + C_chg) *
          ((T : ℝ) ^ (1 / 2 : ℝ) * Real.log (T : ℝ) + κ T * (T : ℝ) ^ (1 / 2 : ℝ)) := by
          nlinarith

private lemma tendsto_sqrt_two_mul_div_atTop_zero :
    Tendsto (fun T : ℝ ↦ Real.sqrt (2 * T) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ Real.sqrt 2 * T ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt 2)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) + -1 by norm_num, Real.rpow_add hT, Real.rpow_neg_one,
    ← Real.sqrt_eq_rpow T, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma tendsto_sqrt_mul_log_two_mul_div_atTop_zero :
    Tendsto (fun T : ℝ ↦ Real.sqrt (2 * T) * Real.log (2 * T) / T) atTop (𝓝 0) := by
  have h_little := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h_comp :
      Tendsto (fun T : ℝ ↦ 2 * (Real.log (2 * T) / (2 * T) ^ (1 / 2 : ℝ))) atTop (𝓝 0) :=
    (by simpa using h_little.tendsto_div_nhds_zero.const_mul 2 :
      Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  refine h_comp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h2T : 0 < 2 * T := by linarith
  have hsq : Real.sqrt (2 * T) * Real.sqrt (2 * T) = 2 * T := Real.mul_self_sqrt h2T.le
  have hne : Real.sqrt (2 * T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2T)
  rw [← Real.sqrt_eq_rpow (2 * T)]
  calc 2 * (Real.log (2 * T) / Real.sqrt (2 * T))
      = (Real.sqrt (2 * T) * Real.sqrt (2 * T)) *
          (Real.log (2 * T) / Real.sqrt (2 * T)) / T := by rw [hsq]; field_simp [ne_of_gt hT]
    _ = Real.sqrt (2 * T) * Real.log (2 * T) / T := by field_simp [hne]

private lemma tendsto_log_two_mul_div_atTop_zero :
    Tendsto (fun T : ℝ ↦ Real.log (2 * T) / T) atTop (𝓝 0) := by
  have h_little := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
  have h_comp :
      Tendsto (fun T : ℝ ↦ 2 * (Real.log (2 * T) / (2 * T) ^ (1 : ℝ))) atTop (𝓝 0) :=
    (by simpa using h_little.tendsto_div_nhds_zero.const_mul 2 :
      Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 : ℝ))) atTop (𝓝 0)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  refine h_comp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.rpow_one]
  field_simp [ne_of_gt hT]

private lemma tendsto_rpow_mul_sqrt_two_mul_div_atTop_zero {ζ : ℝ} (hζ : ζ < 1 / 2) :
    Tendsto (fun T : ℝ ↦ T ^ ζ * Real.sqrt (2 * T) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ Real.sqrt 2 * T ^ (-(1 / 2 - ζ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - ζ by linarith)).const_mul (Real.sqrt 2)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow T,
    show -(1 / 2 - ζ) = ζ + 1 / 2 + -1 by ring, Real.rpow_add hT, Real.rpow_add hT,
    Real.rpow_neg_one, div_eq_mul_inv]
  ring

/-- Sub-linear dynamic regret for `dynamicRegretBoundWithTau` when $0 \le \kappa_T \le C_\kappa
T^\zeta$ with $\zeta < 1 / 2$ (`ref.tex`, lines 219 and 247). -/
theorem tendsto_dynamicRegretBoundWithTau_div_atTop_zero
    (M N : ℕ) {τ Δ Cκ ζ : ℝ} (hτ : 0 ≤ τ) (hζ : ζ < 1 / 2) {κ : ℝ → ℝ}
    (hκ0 : ∀ᶠ T in atTop, 0 ≤ κ T) (hκ : ∀ᶠ T in atTop, κ T ≤ Cκ * T ^ ζ) :
    Tendsto (fun T : ℝ ↦ dynamicRegretBoundWithTau M N τ Δ T (κ T) / T) atTop (𝓝 0) := by
  have hStat : Tendsto (fun T : ℝ ↦ dynamicStationaryBound M N τ Δ T / T) atTop (𝓝 0) := by
    have h1 := tendsto_sqrt_two_mul_div_atTop_zero.const_mul
      (((M : ℝ) * (N : ℝ)) ^ 3 * dynamicConstC τ Δ)
    have h2 := tendsto_sqrt_mul_log_two_mul_div_atTop_zero.const_mul
      (((M : ℝ) * (N : ℝ)) ^ 3 / (4 * Δ ^ 2))
    have h3 := tendsto_log_two_mul_div_atTop_zero.const_mul
      (((M : ℝ) * (N : ℝ)) ^ 3 / (4 * Δ ^ 2))
    have hComb : Tendsto (fun T : ℝ ↦
        ((M : ℝ) * (N : ℝ)) ^ 3 * dynamicConstC τ Δ * (Real.sqrt (2 * T) / T) +
          (((M : ℝ) * (N : ℝ)) ^ 3 / (4 * Δ ^ 2) * (Real.sqrt (2 * T) * Real.log (2 * T) / T) +
            ((M : ℝ) * (N : ℝ)) ^ 3 / (4 * Δ ^ 2) * (Real.log (2 * T) / T))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using h1.add (h2.add h3)
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [dynamicStationaryBound_def]; ring
  have hUpper : Tendsto
      (fun T : ℝ ↦ dynamicRegretBoundWithTau M N τ Δ T (Cκ * T ^ ζ) / T) atTop (𝓝 0) := by
    have hChg := (tendsto_rpow_mul_sqrt_two_mul_div_atTop_zero hζ).const_mul
      ((M : ℝ) * (N : ℝ) * Cκ * τ)
    have hComb : Tendsto (fun T : ℝ ↦
        dynamicStationaryBound M N τ Δ T / T +
          (M : ℝ) * (N : ℝ) * Cκ * τ * (T ^ ζ * Real.sqrt (2 * T) / T)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hStat.add hChg
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [dynamicRegretBoundWithTau_def]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hStat hUpper ?_ ?_
  · filter_upwards [hκ0, eventually_gt_atTop (0 : ℝ)] with T h0 hT
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [dynamicRegretBoundWithTau_def]
    have hNonneg : 0 ≤ (M : ℝ) * (N : ℝ) * κ T * Real.sqrt (2 * T) * τ := by positivity
    linarith
  · filter_upwards [hκ, eventually_gt_atTop (0 : ℝ)] with T hle hT
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [dynamicRegretBoundWithTau_def, dynamicRegretBoundWithTau_def]
    have hMul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (show 0 ≤ (M : ℝ) * (N : ℝ) by positivity))
      (mul_nonneg (Real.sqrt_nonneg (2 * T)) hτ)
    linarith

/-- Sub-linear dynamic regret for the end-to-end base-$2$ bound `dynamicRegretBoundTwoSidedLog2`
when $0 \le \kappa_T \le C_\kappa T^\zeta$ with $\zeta < 1 / 2$. -/
theorem tendsto_dynamicRegretBoundTwoSidedLog2_div_atTop_zero
    (M N : ℕ) {τ S0 Cκ ζ : ℝ} (hτ : 0 ≤ τ) (hζ : ζ < 1 / 2) {κ : ℝ → ℝ}
    (hκ0 : ∀ᶠ T in atTop, 0 ≤ κ T) (hκ : ∀ᶠ T in atTop, κ T ≤ Cκ * T ^ ζ) :
    Tendsto (fun T : ℝ ↦ dynamicRegretBoundTwoSidedLog2 M N τ S0 T (κ T) / T) atTop (𝓝 0) := by
  set MN3 : ℝ := ((M : ℝ) * (N : ℝ)) ^ 3
  set C2 : ℝ := S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)
  have hStat : Tendsto (fun T : ℝ ↦
      (MN3 * (Real.sqrt (2 * T) * C2 + (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2)) /
        T) atTop (𝓝 0) := by
    have h1 := tendsto_sqrt_two_mul_div_atTop_zero.const_mul (MN3 * C2)
    have h2 := tendsto_sqrt_mul_log_two_mul_div_atTop_zero.const_mul
      (MN3 * S0 / (2 * Real.log 2))
    have h3 := tendsto_log_two_mul_div_atTop_zero.const_mul (MN3 * S0 / (2 * Real.log 2))
    have hComb : Tendsto (fun T : ℝ ↦
        MN3 * C2 * (Real.sqrt (2 * T) / T) +
          (MN3 * S0 / (2 * Real.log 2) * (Real.sqrt (2 * T) * Real.log (2 * T) / T) +
            MN3 * S0 / (2 * Real.log 2) * (Real.log (2 * T) / T))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using h1.add (h2.add h3)
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [Real.logb]; ring
  have hUpper : Tendsto
      (fun T : ℝ ↦ dynamicRegretBoundTwoSidedLog2 M N τ S0 T (Cκ * T ^ ζ) / T) atTop (𝓝 0) := by
    have hChg := (tendsto_rpow_mul_sqrt_two_mul_div_atTop_zero hζ).const_mul
      ((M : ℝ) * (N : ℝ) * Cκ * τ)
    have hComb : Tendsto (fun T : ℝ ↦
        (MN3 * (Real.sqrt (2 * T) * C2 +
          (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2)) / T +
          (M : ℝ) * (N : ℝ) * Cκ * τ * (T ^ ζ * Real.sqrt (2 * T) / T)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hStat.add hChg
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [dynamicRegretBoundTwoSidedLog2_def]; dsimp [MN3, C2]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hStat hUpper ?_ ?_
  · filter_upwards [hκ0, eventually_gt_atTop (0 : ℝ)] with T h0 hT
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [dynamicRegretBoundTwoSidedLog2_def]; dsimp [MN3, C2]
    have hNonneg : 0 ≤ (M : ℝ) * (N : ℝ) * κ T * Real.sqrt (2 * T) * τ := by positivity
    linarith
  · filter_upwards [hκ, eventually_gt_atTop (0 : ℝ)] with T hle hT
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [dynamicRegretBoundTwoSidedLog2_def, dynamicRegretBoundTwoSidedLog2_def]
    have hMul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (show 0 ≤ (M : ℝ) * (N : ℝ) by positivity))
      (mul_nonneg (Real.sqrt_nonneg (2 * T)) hτ)
    linarith

/-- **End-to-end sub-linear expected dynamic regret**
$\lim_{T \to \infty} \frac{1}{T}\mathbb{E}[R(T)] = 0$ for `dynamicPolicyReward` whenever
changing super-epoch counts obey $|\mathcal{E}_r| \le C_\kappa T^\zeta$ with $\zeta < 1 / 2$
(`ref.tex`, lines 193, 219, and 247). -/
theorem tendsto_dynamicPolicy_regret_div_atTop_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (S0 Tx τNat : ℕ) {Cκ ζ : ℝ}
    (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0) (hζ : ζ < 1 / 2)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    {Er : ℕ → Finset ℕ} (hEr : ∀ r, Er r ⊆ Finset.Icc 1 r)
    (hκ : ∀ᶠ T in atTop, ((Er (completedSuperEpochs τNat T)).card : ℝ) ≤ Cκ * (T : ℝ) ^ ζ)
    {K_sup : ℕ → ℕ}
    (hK_stat : ∀ r, ∀ i ∈ (Finset.Icc 1 r) \ Er r,
      ∀ t ∈ superEpochSlotsSet τNat i, K_seq t = K_sup i)
    {kStar_sup : ℕ → Fin M → ℕ} {J2_sup : ℕ → ℝ}
    (hkStar_sup : ∀ i, 1 ≤ K_sup i → IsOptimalConfig (K_sup i) μ (kStar_sup i))
    (hUnique : ∀ i, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsOptimalConfig (K_sup i) μ k → k = kStar_sup i)
    (hJ : ∀ i, 1 ≤ K_sup i → J2_sup i < systemReward μ (kStar_sup i))
    (hGap : ∀ i, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsFeasibleConfig (K_sup i) k → ¬IsOptimalConfig (K_sup i) μ k →
        systemReward μ k ≤ J2_sup i)
    (hSample : ∀ i, 1 ≤ K_sup i →
      estimationSampleSize (rewardGapDelta M N (systemReward μ (kStar_sup i)) (J2_sup i)) ≤
        (S0 : ℝ))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ (t : ℕ) (j : Fin (M * N)) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    Tendsto (fun T : ℕ ↦ dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) / (T : ℝ)) atTop (𝓝 0) := by
  have hCκ_nonneg : 0 ≤ Cκ := by
    obtain ⟨T0, hT0⟩ := (hκ.and (eventually_ge_atTop 1)).exists
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hT0.1)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT0.2) ζ)
  have hMain : Tendsto (fun T : ℝ ↦
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) T (Cκ * T ^ ζ) / T) atTop (𝓝 0) :=
    tendsto_dynamicRegretBoundTwoSidedLog2_div_atTop_zero M N (Nat.cast_nonneg τNat) hζ
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact mul_nonneg hCκ_nonneg (Real.rpow_nonneg hT.le ζ))
      (Eventually.of_forall (fun _ ↦ le_rfl))
  have hTailTend : Tendsto (fun T : ℝ ↦
      ((M : ℝ) * (N : ℝ) * (Real.sqrt (2 * T) + 1) * (τNat : ℝ)) / T) atTop (𝓝 0) := by
    have h1 := (tendsto_sqrt_two_mul_div_atTop_zero.add tendsto_inv_atTop_zero).const_mul
      ((M : ℝ) * (N : ℝ) * (τNat : ℝ))
    simp only [add_zero, mul_zero] at h1
    exact h1.congr (fun T ↦ by ring)
  have hUpper : Tendsto (fun T : ℕ ↦
      (dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) (Cκ * (T : ℝ) ^ ζ) +
        (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ)) / (T : ℝ))
      atTop (𝓝 0) := by
    have hSum : Tendsto (fun T : ℝ ↦
        dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) T (Cκ * T ^ ζ) / T +
          ((M : ℝ) * (N : ℝ) * (Real.sqrt (2 * T) + 1) * (τNat : ℝ)) / T) atTop (𝓝 0) := by
      simpa only [add_zero] using hMain.add hTailTend
    exact (hSum.comp tendsto_natCast_atTop_atTop).congr (fun T ↦ by
      dsimp only [Function.comp_apply]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun T ↦ div_nonneg
      (dynamicStochasticExpectedRegret_dynamicPolicyReward_nonneg P τNat S0 Tx T hM hS0
        hμ hK_seq hkStar_seq Y hIndep hMeas hBdd (fun t _ ↦ hMean t))
      (Nat.cast_nonneg T))) ?_
  filter_upwards [hκ, eventually_ge_atTop τNat] with T hκT hT_ge
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hτ hT_ge)
  let r := completedSuperEpochs τNat T
  exact div_le_div_of_nonneg_right
    (theorem2_dynamicStochasticExpectedRegret_any_horizon P S0 Tx τNat r T
      (one_le_completedSuperEpochs hτ hT_ge) hτ hM hN hS0
      (superEpochOffsetNat_completedSuperEpochs_le τNat T)
      (lt_superEpochOffsetNat_completedSuperEpochs_succ hτ T).le
      hμ hK_seq hkStar_seq (hEr r) hκT (hK_stat r)
      (fun i _ hi ↦ hkStar_sup i hi) (fun i _ hi ↦ hUnique i hi) (fun i _ hi ↦ hJ i hi)
      (fun i _ hi ↦ hGap i hi) (fun i _ hi ↦ hSample i hi)
      Y hIndep hMeas hBdd (fun t _ ↦ hMean t))
    hT_pos.le

end Papers.arxiv_2101_04388
