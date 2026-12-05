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
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.StaticRegret
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Dynamic Expected System Regret Bounds (Section V, Algorithm 4 & Theorem 2)

This module formalizes the horizon-free execution of Algorithm 4 (`dynamicPolicyReward`) and the
end-to-end Theorem 2 dynamic expected system regret bounds over completed and arbitrary time
horizons (without callback hypotheses) from Section V of Meghana Bande, Akshayaa Magesh, and
Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic Multi-User Bandits*
(`arXiv:2101.04388v1`), in Lean with standard Lean axioms. Dynamic regret non-negativity,
asymptotic order $O(T^{1/2}\log T + \kappa_T T^{1/2})$, and sub-linear time-averaged expected
regret for $\kappa_T \le C_\kappa T^\zeta$ ($\zeta < 1 / 2$) are proved in `DynamicAsymptotics`.

## Main declarations

* `Papers.«arxiv-2101.04388».restrictUserRewards` and
  `Papers.«arxiv-2101.04388».dynamicPolicyReward`: capacity-indexed reward restriction and
  horizon-free Algorithm 4 stochastic reward process restarting Algorithm 1 at each super-epoch.
* `Papers.«arxiv-2101.04388».stationarySuperEpoch_dynamicPolicyReward_regret_le`: stationary
  super-epoch reduction to Theorem 1 (and zero regret when $K_i = 0$).
* `Papers.«arxiv-2101.04388».theorem2_dynamicStochasticIntervalRegret_le` and
  `Papers.«arxiv-2101.04388».theorem2_dynamicStochasticExpectedRegret_any_horizon`: end-to-end
  Theorem 2 expected dynamic regret upper bounds across completed super-epochs and arbitrary
  horizons $T \in [\tau_{\mathrm{Nat}} \sum_{i=1}^r i, \tau_{\mathrm{Nat}} \sum_{i=1}^{r+1} i]$.

## Source correspondence

* Section V (`ref.tex`, `\label{sec:dynm}`, Algorithm 4 `\label{sto:dyn}`, lines 191–248).

## Formalization notes

* In Section V (`ref.tex`, line 218 vs. lines 230 and 245), the Theorem 2 statement display writes
  $M N \kappa_T \sqrt{2T}$ without the super-epoch base length factor $\tau$ derived in lines 230
  and 245 ($M N \kappa_T \sqrt{2T}\,\tau$). See `DynamicRegretCounterexample` for the $2$-channel
  bandit counterexample to `dynamicRegretBoundDisplay`. In addition, mirroring Theorem 1, the
  $2^\ell$ allocation schedule and two-sided cumulative Hoeffding concentration yield base-$2$
  logarithms and allocation constant $\frac{4}{e - 2}$ in `dynamicRegretBoundTwoSidedLog2`.
-/

public section

namespace Papers.arxiv_2101_04388

open Filter MeasureTheory
open scoped Topology ENNReal

/-! ### Algorithm 4 Stochastic Execution and End-to-End Theorem 2 -/

/-- Restriction of a capacity-indexed multi-user reward table `Y` to $K \le M N$ active users. -/
def restrictUserRewards {Ω : Type*} {K M N : ℕ} (hK : K ≤ M * N)
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (t : ℕ) (j : Fin K) (m : Fin M) (n : ℕ) (ω : Ω) : ℝ :=
  Y t (Fin.castLE hK j) m n ω

lemma restrictUserRewards_def {Ω : Type*} {K M N : ℕ} (hK : K ≤ M * N)
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (t : ℕ) (j : Fin K) (m : Fin M) (n : ℕ) (ω : Ω) :
    restrictUserRewards hK Y t j m n ω = Y t (Fin.castLE hK j) m n ω := by rfl

/-- Horizon-free Algorithm 4 stochastic reward process (`ref.tex`, lines 196–207): at slot $t$,
each active user restarts Algorithm 1 (`decentralizedPolicyReward`) at the current super-epoch
start `superEpochOffsetNat τNat (completedSuperEpochs τNat t)` without knowing $T$. -/
noncomputable def dynamicPolicyReward {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) : ℝ :=
  decentralizedPolicyReward (restrictUserRewards (hK_seq t) Y)
    (superEpochOffsetNat τNat (completedSuperEpochs τNat t)) N S0 Tx (hK_seq t) hM hS0 t j ω

lemma dynamicPolicyReward_def {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) :
    dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω =
      decentralizedPolicyReward (restrictUserRewards (hK_seq t) Y)
        (superEpochOffsetNat τNat (completedSuperEpochs τNat t)) N S0 Tx (hK_seq t) hM hS0 t j ω :=
  by rfl

lemma dynamicPolicyReward_mem_Icc {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) :
    dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∈ Set.Icc (0 : ℝ) 1 :=
  decentralizedPolicyReward_mem_Icc (restrictUserRewards (hK_seq t) Y)
    (fun t' j' m' n' ω' ↦ hBdd t' (Fin.castLE (hK_seq t) j') m' n' ω')
    _ S0 Tx (hK_seq t) hM hS0 t j ω

private lemma decentralizedPolicyReward_restrict_cast {Ω : Type*} {K₁ K₂ M N : ℕ}
    (hEq : K₁ = K₂) (hK₁ : K₁ ≤ M * N) (hK₂ : K₂ ≤ M * N)
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (t₀ S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0) (t : ℕ) (j : Fin K₁) (ω : Ω) :
    decentralizedPolicyReward (restrictUserRewards hK₁ Y) t₀ N S0 Tx hK₁ hM hS0 t j ω =
      decentralizedPolicyReward (restrictUserRewards hK₂ Y) t₀ N S0 Tx hK₂ hM hS0
        t (finCongr hEq j) ω := by
  subst hEq
  rfl

lemma restrictUserRewards_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K M N : ℕ} (hK : K ≤ M * N)
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P) :
    ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ restrictUserRewards hK Y t j m (n.1 + 1) ω)
      P :=
  hIndep.comp
    (fun _ (tbl : Fin (M * N) → Fin M → Fin N → ℝ) (j : Fin K) (m : Fin M) (n : Fin N) ↦
      tbl (Fin.castLE hK j) m n)
    (fun _ ↦ by fun_prop)

/-- **Stationary super-epoch regret reduction**: on any stationary super-epoch $i \ge 1$ where
$K_t = K_{\mathrm{sup}}(i)$ for all $t \in [t_{i-1}, t_i)$, `dynamicPolicyReward` incurs zero regret
when $K_{\mathrm{sup}}(i) = 0$ and reduces to Theorem 1 when $1 \le K_{\mathrm{sup}}(i) \le M N$,
yielding at most $(M N)^3 (S_0 \log_2(i \tau_{\mathrm{Nat}}) + \frac{4}{e-2})$. -/
theorem stationarySuperEpoch_dynamicPolicyReward_regret_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (S0 Tx τNat i : ℕ)
    (hi : 1 ≤ i) (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    {K_i : ℕ} (hK_stat : ∀ t ∈ superEpochSlotsSet τNat i, K_seq t = K_i)
    {kStar_i : Fin M → ℕ} {J2_i : ℝ}
    (hkStar_i : 1 ≤ K_i → IsOptimalConfig K_i μ kStar_i)
    (hUnique_i : 1 ≤ K_i → ∀ k : Fin M → ℕ, IsOptimalConfig K_i μ k → k = kStar_i)
    (hJ_i : 1 ≤ K_i → J2_i < systemReward μ kStar_i)
    (hGap_i : 1 ≤ K_i → ∀ k : Fin M → ℕ, IsFeasibleConfig K_i k → ¬IsOptimalConfig K_i μ k →
      systemReward μ k ≤ J2_i)
    (hSample_i : 1 ≤ K_i →
      estimationSampleSize (rewardGapDelta M N (systemReward μ kStar_i) J2_i) ≤ (S0 : ℝ))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t ∈ superEpochSlotsSet τNat i, ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ),
      1 ≤ n → ∫ ω, Y t j m n ω ∂P = μ m n) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i)
        (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      ((M : ℝ) * (N : ℝ)) ^ 3 *
        ((S0 : ℝ) * Real.logb 2 (superEpochDuration (τNat : ℝ) i) + 4 / (Real.exp 1 - 2)) := by
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hτ_real : (1 : ℝ) ≤ (τNat : ℝ) := Nat.one_le_cast.mpr hτ
  have hdur1 : 1 ≤ superEpochDuration (τNat : ℝ) i := by
    rw [superEpochDuration_def]; nlinarith
  have hlog0 : 0 ≤ Real.logb 2 (superEpochDuration (τNat : ℝ) i) :=
    Real.logb_nonneg (by norm_num) hdur1
  have hexp : 0 < Real.exp 1 - 2 := exp_one_sub_two_pos
  have hFactor0 :
      0 ≤ (S0 : ℝ) * Real.logb 2 (superEpochDuration (τNat : ℝ) i) + 4 / (Real.exp 1 - 2) := by
    positivity
  rcases Nat.eq_zero_or_pos K_i with rfl | hKi_pos
  · have hZero : dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i)
        (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) = 0 := by
      rw [dynamicStochasticIntervalRegret_def]
      refine Finset.sum_eq_zero (fun t ht ↦ ?_)
      have hKt0 : K_seq t = 0 := hK_stat t ht
      have hkSum0 : ∑ m : Fin M, kStar_seq t m = 0 :=
        hKt0 ▸ (hkStar_seq t).isFeasibleConfig.sum_eq
      have hRew0 : systemReward μ (kStar_seq t) = 0 := by
        rw [systemReward_def]
        refine Finset.sum_eq_zero (fun m _ ↦ ?_)
        have hm0 : kStar_seq t m = 0 :=
          Nat.eq_zero_of_le_zero ((hkStar_seq t).isFeasibleConfig.le_users m |>.trans_eq hKt0)
        simp [hm0]
      have hUser0 : (∑ j : Fin (K_seq t),
          ∫ ω, dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P) = 0 :=
        Finset.sum_eq_zero (fun j _ ↦ False.elim (by have := j.2; omega))
      rw [hRew0, hUser0, sub_self]
    rw [hZero]
    positivity
  · set t₀ := superEpochOffsetNat τNat (i - 1)
    have ht₀_mem : t₀ ∈ superEpochSlotsSet τNat i := by
      rw [superEpochSlotsSet_eq_Ico_add hi, Finset.mem_Ico]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.mul_pos hi hτ)⟩
    have hKi_le : K_i ≤ M * N := hK_stat t₀ ht₀_mem ▸ hK_seq t₀
    let rStat := decentralizedPolicyReward (restrictUserRewards hKi_le Y) t₀ N S0 Tx hKi_le hM hS0
    have hEqReg : dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i)
        (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) =
        stochasticIntervalRegret P μ kStar_i (Finset.Ico t₀ (t₀ + i * τNat)) rStat := by
      rw [← superEpochSlotsSet_eq_Ico_add hi, dynamicStochasticIntervalRegret_def,
        stochasticIntervalRegret_eq_sum_sub]
      refine Finset.sum_congr rfl (fun t ht ↦ ?_)
      have hRewEq : systemReward μ (kStar_seq t) = systemReward μ kStar_i :=
        (hK_stat t ht ▸ hkStar_seq t).systemReward_eq (hkStar_i hKi_pos)
      have hCompEq : superEpochOffsetNat τNat (completedSuperEpochs τNat t) = t₀ := by
        rw [completedSuperEpochs_eq_of_mem_superEpochSlotsSet hτ hi ht]
      have hSumEq : (∑ j : Fin (K_seq t),
            ∫ ω, dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P) =
          ∑ j' : Fin K_i, ∫ ω, rStat t j' ω ∂P := by
        have hCongr : (∑ j : Fin (K_seq t),
              ∫ ω, dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P) =
            ∑ j : Fin (K_seq t), ∫ ω, rStat t (finCongr (hK_stat t ht) j) ω ∂P := by
          refine Finset.sum_congr rfl (fun j _ ↦
            integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
          rw [dynamicPolicyReward_def, hCompEq]
          exact decentralizedPolicyReward_restrict_cast (hK_stat t ht) (hK_seq t) hKi_le
            Y t₀ S0 Tx hM hS0 t j ω
        rw [hCongr]
        exact Equiv.sum_comp (finCongr (hK_stat t ht)) (fun j' : Fin K_i ↦ ∫ ω, rStat t j' ω ∂P)
      rw [hRewEq, hSumEq]
    rw [hEqReg]
    have hThm1 := theorem1_stochasticIntervalRegret_le_two_sided_logb2 P S0 Tx t₀ (i * τNat)
      hKi_pos hKi_le hM hN hS0 hμ (hkStar_i hKi_pos) (hUnique_i hKi_pos) (hJ_i hKi_pos)
      (hGap_i hKi_pos) (hSample_i hKi_pos) (restrictUserRewards hKi_le Y)
      (restrictUserRewards_iIndepFun hKi_le Y hIndep)
      (fun t' j' m' n' ↦ hMeas t' (Fin.castLE hKi_le j') m' n')
      (fun t' j' m' n' ω' ↦ hBdd t' (Fin.castLE hKi_le j') m' n' ω')
      (fun t ht j m n hn ↦
        hMean t (by rwa [superEpochSlotsSet_eq_Ico_add hi]) (Fin.castLE hKi_le j) m n hn)
    refine hThm1.trans ?_
    rw [staticTotalRegretBoundTwoSidedLog2_def, Nat.cast_mul, ← superEpochDuration_def]
    have hKi_cast : (K_i : ℝ) ≤ (M : ℝ) * (N : ℝ) := by exact_mod_cast hKi_le
    have hKi_nonneg : (0 : ℝ) ≤ (K_i : ℝ) := Nat.cast_nonneg K_i
    have hMN_nonneg : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
    have hKsq : (K_i : ℝ) ^ 2 ≤ ((M : ℝ) * (N : ℝ)) ^ 2 := by nlinarith
    have hCube : (K_i : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) ≤ ((M : ℝ) * (N : ℝ)) ^ 3 := by nlinarith
    have hRewrite : (K_i : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) *
          Real.logb 2 (superEpochDuration (τNat : ℝ) i) +
        4 * (K_i : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) =
      ((K_i : ℝ) ^ 2 * (M : ℝ) * (N : ℝ)) *
        ((S0 : ℝ) * Real.logb 2 (superEpochDuration (τNat : ℝ) i) + 4 / (Real.exp 1 - 2)) := by
      ring
    rw [hRewrite]
    exact mul_le_mul_of_nonneg_right hCube hFactor0

private lemma sum_stationary_logb2_le (M N : ℕ) {τ S0 T : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hτ : 1 ≤ τ) (hS0 : 0 ≤ S0) (hT : cumulativeSuperEpochTime τ r ≤ T) :
    ∑ i ∈ Finset.Icc 1 r,
        ((M : ℝ) * (N : ℝ)) ^ 3 *
          (S0 * Real.logb 2 (superEpochDuration τ i) + 4 / (Real.exp 1 - 2)) ≤
      ((M : ℝ) * (N : ℝ)) ^ 3 *
        (Real.sqrt (2 * T) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) +
          (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hτ_pos : (0 : ℝ) < τ := by linarith
  have hr_sqrt : (r : ℝ) ≤ Real.sqrt (2 * T) := superEpochCount_le_sqrt_two_mul hτ hT
  have h1T : 1 ≤ T := (one_le_cumulativeSuperEpochTime hr hτ).trans hT
  have hStep1 : ∑ i ∈ Finset.Icc 1 r,
        (S0 * Real.logb 2 (superEpochDuration τ i) + 4 / (Real.exp 1 - 2)) ≤
      (r : ℝ) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) +
        (r : ℝ) * S0 * Real.logb 2 (r : ℝ) := by
    calc
      ∑ i ∈ Finset.Icc 1 r, (S0 * Real.logb 2 (superEpochDuration τ i) + 4 / (Real.exp 1 - 2))
          ≤ ∑ _i ∈ Finset.Icc 1 r, (S0 * Real.logb 2 ((r : ℝ) * τ) + 4 / (Real.exp 1 - 2)) := by
            refine Finset.sum_le_sum (fun i hi ↦ ?_)
            rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
            have hlog : Real.logb 2 (superEpochDuration τ i) ≤ Real.logb 2 ((r : ℝ) * τ) := by
              rw [superEpochDuration_def]
              exact Real.logb_le_logb_of_le (by norm_num) (mul_pos hi_pos hτ_pos)
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hir) hτ_pos.le)
            linarith [mul_le_mul_of_nonneg_left hlog hS0]
      _ = (r : ℝ) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) +
            (r : ℝ) * S0 * Real.logb 2 (r : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              Real.logb_mul (ne_of_gt hr_pos) (ne_of_gt hτ_pos)]
            ring
  have hC0 : 0 ≤ S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2) := by
    have hlogτ : 0 ≤ Real.logb 2 τ := Real.logb_nonneg (by norm_num) hτ
    have hexp := exp_one_sub_two_pos
    positivity
  have hTerm1 : (r : ℝ) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) ≤
      Real.sqrt (2 * T) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) :=
    mul_le_mul_of_nonneg_right hr_sqrt hC0
  have hlogr0 : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) hr1
  have hlogr_le : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (2 * T) / 2 := by
    calc
      Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Real.sqrt (2 * T)) :=
        Real.logb_le_logb_of_le (by norm_num) hr_pos hr_sqrt
      _ = Real.logb 2 (2 * T) / 2 := by
        rw [Real.logb, Real.logb, Real.log_sqrt (by linarith)]
        ring
  have hTerm2 : (r : ℝ) * S0 * Real.logb 2 (r : ℝ) ≤
      (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2 := by
    have hprod : ((r : ℝ) * S0) * Real.logb 2 (r : ℝ) ≤
        ((Real.sqrt (2 * T) + 1) * S0) * (Real.logb 2 (2 * T) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hS0) hlogr_le hlogr0 (by positivity)
    linarith
  exact hStep1.trans (add_le_add hTerm1 hTerm2)

/-- **End-to-end Theorem 2 over $r$ completed super-epochs** (`Finset.range (superEpochOffsetNat
τNat r)` when `superEpochOffsetNat τNat r ≤ T`): without callback hypotheses, `dynamicPolicyReward`
incurs expected dynamic regret at most `dynamicRegretBoundTwoSidedLog2 M N τNat S0 T κT`. -/
theorem theorem2_dynamicStochasticIntervalRegret_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (S0 Tx τNat r T : ℕ) {κT : ℝ}
    (hr : 1 ≤ r) (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    (hT : superEpochOffsetNat τNat r ≤ T)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    {Er : Finset ℕ} (hEr : Er ⊆ Finset.Icc 1 r) (hκ : (Er.card : ℝ) ≤ κT)
    {K_sup : ℕ → ℕ}
    (hK_stat : ∀ i ∈ (Finset.Icc 1 r) \ Er, ∀ t ∈ superEpochSlotsSet τNat i, K_seq t = K_sup i)
    {kStar_sup : ℕ → Fin M → ℕ} {J2_sup : ℕ → ℝ}
    (hkStar_sup : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      IsOptimalConfig (K_sup i) μ (kStar_sup i))
    (hUnique : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsOptimalConfig (K_sup i) μ k → k = kStar_sup i)
    (hJ : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      J2_sup i < systemReward μ (kStar_sup i))
    (hGap : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsFeasibleConfig (K_sup i) k → ¬IsOptimalConfig (K_sup i) μ k →
        systemReward μ k ≤ J2_sup i)
    (hSample : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      estimationSampleSize (rewardGapDelta M N (systemReward μ (kStar_sup i)) (J2_sup i)) ≤
        (S0 : ℝ))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < superEpochOffsetNat τNat r, ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ),
      1 ≤ n → ∫ ω, Y t j m n ω ∂P = μ m n) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq
        (Finset.range (superEpochOffsetNat τNat r))
        (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) κT := by
  set rPol := dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0
  have hT_cum : cumulativeSuperEpochTime (τNat : ℝ) r ≤ (T : ℝ) := by
    rw [← cast_superEpochOffsetNat]; exact_mod_cast hT
  rw [← biUnion_superEpochSlotsSet τNat r,
    dynamicStochasticIntervalRegret_biUnion P μ K_seq kStar_seq (Finset.Icc 1 r)
      (superEpochSlotsSet τNat) (pairwiseDisjoint_superEpochSlotsSet τNat r) rPol,
    ← Finset.sum_sdiff hEr, dynamicRegretBoundTwoSidedLog2_def]
  have hStat : ∑ i ∈ (Finset.Icc 1 r) \ Er,
        dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i) rPol ≤
      ((M : ℝ) * (N : ℝ)) ^ 3 *
        (Real.sqrt (2 * (T : ℝ)) * ((S0 : ℝ) * Real.logb 2 (τNat : ℝ) + 4 / (Real.exp 1 - 2)) +
          (Real.sqrt (2 * (T : ℝ)) + 1) * (S0 : ℝ) * Real.logb 2 (2 * (T : ℝ)) / 2) := by
    have hPerSup : ∀ i ∈ (Finset.Icc 1 r) \ Er,
        dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i) rPol ≤
          ((M : ℝ) * (N : ℝ)) ^ 3 * ((S0 : ℝ) *
            Real.logb 2 (superEpochDuration (τNat : ℝ) i) + 4 / (Real.exp 1 - 2)) := by
      intro i hi
      have hi_Icc : i ∈ Finset.Icc 1 r := Finset.sdiff_subset hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_Icc).1
      exact stationarySuperEpoch_dynamicPolicyReward_regret_le P S0 Tx τNat i hi1 hτ hM hN hS0
        hμ hK_seq hkStar_seq (hK_stat i hi) (hkStar_sup i hi) (hUnique i hi) (hJ i hi)
        (hGap i hi) (hSample i hi) Y hIndep hMeas hBdd (fun t ht ↦ hMean t (by
          have hmem : t ∈ Finset.range (superEpochOffsetNat τNat r) := by
            rw [← biUnion_superEpochSlotsSet]
            exact Finset.mem_biUnion.mpr ⟨i, hi_Icc, ht⟩
          exact Finset.mem_range.mp hmem))
    refine (Finset.sum_le_sum hPerSup).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ ↦ ?_)).trans
      (sum_stationary_logb2_le M N hr (Nat.one_le_cast.mpr hτ) (Nat.cast_nonneg S0) hT_cum)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
    have hτ1 : (1 : ℝ) ≤ (τNat : ℝ) := Nat.one_le_cast.mpr hτ
    have hlog0 : 0 ≤ Real.logb 2 (superEpochDuration (τNat : ℝ) i) :=
      Real.logb_nonneg (by norm_num) (by rw [superEpochDuration_def]; nlinarith)
    have hexp := exp_one_sub_two_pos
    positivity
  have hChange := sum_changingSuperEpoch_stochasticRegret_le_sqrt P τNat r hτ hT_cum hμ hEr hκ
    (rAct := rPol) (fun _ _ t _ ↦ hK_seq t) (fun _ _ t _ ↦ (hkStar_seq t).isFeasibleConfig)
    (fun _ _ t _ j ↦ integral_nonneg (fun ω ↦
      (dynamicPolicyReward_mem_Icc Y hBdd K_seq hK_seq τNat S0 Tx hM hS0 t j ω).1))
  exact add_le_add hStat hChange

/-- **End-to-end Theorem 2 for any horizon $T$** satisfying
$\tau_{\mathrm{Nat}} \sum_{i=1}^r i \le T \le \tau_{\mathrm{Nat}} \sum_{i=1}^{r+1} i$
(`ref.tex`, lines 201 and 217): accounts for both the first $r$ completed super-epochs and up to
$(r + 1) \tau_{\mathrm{Nat}} \le (\sqrt{2T} + 1)\tau_{\mathrm{Nat}}$ slots in the partial
$(r + 1)$-th super-epoch. -/
theorem theorem2_dynamicStochasticExpectedRegret_any_horizon
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (S0 Tx τNat r T : ℕ) {κT : ℝ}
    (hr : 1 ≤ r) (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    (hT_low : superEpochOffsetNat τNat r ≤ T)
    (hT_high : T ≤ superEpochOffsetNat τNat (r + 1))
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    {kStar_seq : ℕ → Fin M → ℕ} (hkStar_seq : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t))
    {Er : Finset ℕ} (hEr : Er ⊆ Finset.Icc 1 r) (hκ : (Er.card : ℝ) ≤ κT)
    {K_sup : ℕ → ℕ}
    (hK_stat : ∀ i ∈ (Finset.Icc 1 r) \ Er, ∀ t ∈ superEpochSlotsSet τNat i, K_seq t = K_sup i)
    {kStar_sup : ℕ → Fin M → ℕ} {J2_sup : ℕ → ℝ}
    (hkStar_sup : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      IsOptimalConfig (K_sup i) μ (kStar_sup i))
    (hUnique : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsOptimalConfig (K_sup i) μ k → k = kStar_sup i)
    (hJ : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      J2_sup i < systemReward μ (kStar_sup i))
    (hGap : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      ∀ k : Fin M → ℕ, IsFeasibleConfig (K_sup i) k → ¬IsOptimalConfig (K_sup i) μ k →
        systemReward μ k ≤ J2_sup i)
    (hSample : ∀ i ∈ (Finset.Icc 1 r) \ Er, 1 ≤ K_sup i →
      estimationSampleSize (rewardGapDelta M N (systemReward μ (kStar_sup i)) (J2_sup i)) ≤
        (S0 : ℝ))
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < superEpochOffsetNat τNat r, ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ),
      1 ≤ n → ∫ ω, Y t j m n ω ∂P = μ m n) :
    dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
        (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) κT +
        (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) := by
  set A := superEpochOffsetNat τNat r
  set rPol := dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0
  have hSplit : Finset.range T = Finset.range A ∪ Finset.Ico A T := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.range A) (Finset.Ico A T) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [dynamicStochasticExpectedRegret_def, hSplit,
    dynamicStochasticIntervalRegret_union P μ K_seq kStar_seq hDisj rPol]
  have hMain := theorem2_dynamicStochasticIntervalRegret_le P S0 Tx τNat r T hr hτ hM hN hS0
    hT_low hμ hK_seq hkStar_seq hEr hκ hK_stat hkStar_sup hUnique hJ hGap hSample
    Y hIndep hMeas hBdd hMean
  have hTailSlot := dynamicStochasticIntervalRegret_le_mul_cap_mul_card P hμ
    (S := Finset.Ico A T) (r := rPol)
    (fun t _ ↦ hK_seq t) (fun t _ ↦ (hkStar_seq t).isFeasibleConfig)
    (fun t _ j ↦ integral_nonneg (fun ω ↦
      (dynamicPolicyReward_mem_Icc Y hBdd K_seq hK_seq τNat S0 Tx hM hS0 t j ω).1))
  have hCardLe : (Finset.Ico A T).card ≤ (r + 1) * τNat := by
    rw [Nat.card_Ico]; rw [superEpochOffsetNat_succ] at hT_high; omega
  have hT_cum : cumulativeSuperEpochTime (τNat : ℝ) r ≤ (T : ℝ) := by
    rw [← cast_superEpochOffsetNat]; exact_mod_cast hT_low
  have hr_sqrt : (r : ℝ) ≤ Real.sqrt (2 * (T : ℝ)) :=
    superEpochCount_le_sqrt_two_mul (Nat.one_le_cast.mpr hτ) hT_cum
  have hTail : dynamicStochasticIntervalRegret P μ K_seq kStar_seq (Finset.Ico A T) rPol ≤
      (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) := by
    have hCardReal : ((Finset.Ico A T).card : ℝ) ≤ (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) := by
      calc ((Finset.Ico A T).card : ℝ) ≤ (((r + 1) * τNat : ℕ) : ℝ) := Nat.cast_le.mpr hCardLe
        _ = ((r : ℝ) + 1) * (τNat : ℝ) := by push_cast; ring
        _ ≤ (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τNat)
    calc dynamicStochasticIntervalRegret P μ K_seq kStar_seq (Finset.Ico A T) rPol
        ≤ (M : ℝ) * (N : ℝ) * ((Finset.Ico A T).card : ℝ) := hTailSlot
      _ ≤ (M : ℝ) * (N : ℝ) * ((Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ)) :=
          mul_le_mul_of_nonneg_left hCardReal (by positivity)
      _ = (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) := by ring
  exact add_le_add hMain hTail

end Papers.arxiv_2101_04388
