module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_12929.Convergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# RMAPD Convergence Rates and Probability Guarantee (Theorem 1 and Lemma 2)

Formalization of the expected duality-gap convergence rate (`Theorem 1`) and single-run
convergence-in-probability guarantee (`Lemma 2`) for Algorithm 1 (RMAPD) from Koppel, Bedi,
Ganguly, and Aggarwal (`arXiv:2110.12929`):

1. **Consensus cross-term expectation bounds** (`integral_crossTerm1_le`,
   `integral_crossTerm2_le`, `integral_crossTerm3_le`): transfer of `Lemma 3` primal and dual
   consensus errors onto the three discrepancy terms in `kl_divergence_martingale`.
2. **One-step expected Lyapunov descent and telescoping rate (`Theorem 1`)**
   (`integral_lyapunovFn_succ_le`, `rmapdBeta`, `rmapdAlpha`, `duality_gap_rate`,
   `duality_gap_rate_avgOccupancy`): expected time-averaged duality gap decay
   `O(t̃_mix * √(√n * ℰ₀ * |S| * |A| * D(Γ, ρ) / T))`.
3. **Single-run convergence in probability (`Lemma 2`)** (`rmapdSampleCount`,
   `rmapdOutputPolicy`, `isStochasticMatrix_rmapdOutputPolicy`,
   `rmapd_convergence_in_probability`): Markov inequality with
   `avg_reward_sub_policyAverageCost_le_tau_mul` showing `ℙ(λ* - ε ≤ λ_{πhat}) ≥ 2 / 3` after
   `⌈576 * τ² * (4 tMix + 1)² * √n * ℰ₀ * |S| * |A| * D(Γ, ρ) / ε²⌉` iterations.

## Source correspondence

* `conv_analysis.tex` (``,
  ``), `appendix.tex`
  (``): `integral_lyapunovFn_succ_le`,
  `rmapdBeta`, `duality_gap_rate`, `duality_gap_rate_avgOccupancy`.
* `conv_analysis.tex` (``), `appendix.tex` (``):
  `rmapdSampleCount`, `rmapdOutputPolicy`, `rmapd_convergence_in_probability`.

## Formalization Notes

* `conv_analysis.tex` (``) and `appendix.tex`
  line 1019: printed duality gap has sign typo `+ r_a` in `conv_analysis.tex` line 67; Theorems 1
  and Lemma 2 hold with `- r_a` (`dualityGapFn`).
* `appendix.tex` lines 842–859 convert `‖·‖_∞` to `‖·‖_1` while lines 924, 933, 951 alternate
  between `√|S||A|` and `|S||A|` and between `n` and `√n`; `Rates.lean` proves exact explicit
  constants matching `√n * |S| * |A|`.
* `appendix.tex` (``, line 1025) writes a `3 / 2` Markov coefficient
  (`ℙ(X ≥ 3/2 E[X])`) instead of `3` (`ℙ(X ≥ 3 E[X]) ≤ 1/3`), and omits the `1 / η` and
  constant-factor audit folded into `16` and `576 = (3 * 8)²`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

section Helpers

private lemma one_le_networkConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 ≤ networkConst ι B η :=
  (partialNetworkConst_zero ι B η).symm.le.trans
    (partialNetworkConst_le_networkConst hB hη₀ hη₁ 0)

private lemma one_le_partialNetworkConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) (t : ℕ) :
    1 ≤ partialNetworkConst ι B η t := by
  have hgam : 0 ≤ gammaConst ι η := le_trans zero_le_one (one_le_gammaConst (ι := ι) hη₀ hη₁)
  have hrho₀ := zero_lt_rhoConst (ι := ι) (B := B) hη₀ hη₁
  have hrho₁ := rhoConst_lt_one (ι := ι) hB hη₀ hη₁
  have hnum : 0 ≤ gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η) :=
    div_nonneg (mul_nonneg hgam (sub_nonneg.mpr (pow_le_one₀ hrho₀.le hrho₁.le)))
      (sub_pos.mpr hrho₁).le
  rw [partialNetworkConst_def]
  linarith

private lemma abs_apply_le_norm_euclidean {S : Type*} [Fintype S] (x : S → ℝ) (s : S) :
    |x s| ≤ ‖WithLp.toLp 2 x‖ := by
  have hsq : |x s| ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sq_abs]
    refine Finset.single_le_sum (f := fun u : S ↦ ‖(WithLp.toLp 2 x) u‖ ^ 2)
      (fun u _ ↦ sq_nonneg _) (Finset.mem_univ s) |>.trans_eq' ?_
    simp only [Real.norm_eq_abs, sq_abs]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma sum_abs_sub_occupancy_le_two {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)] {τ : ℝ} {μ ν : S × JointAction A → ℝ}
    (hμ : μ ∈ occupancySet τ) (hν : ν ∈ occupancySet τ) :
    ∑ s : S, ∑ a : JointAction A, |μ (s, a) - ν (s, a)| ≤ 2 := by
  have hpt (s : S) (a : JointAction A) : |μ (s, a) - ν (s, a)| ≤ μ (s, a) + ν (s, a) :=
    abs_le.mpr ⟨by linarith [hμ.1 (s, a), hν.1 (s, a)], by linarith [hμ.1 (s, a), hν.1 (s, a)]⟩
  calc ∑ s : S, ∑ a : JointAction A, |μ (s, a) - ν (s, a)|
      ≤ ∑ s : S, ∑ a : JointAction A, (μ (s, a) + ν (s, a)) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ hpt s a
    _ = ∑ sa : S × JointAction A, μ sa + ∑ sa : S × JointAction A, ν sa := by
        simp_rw [Finset.sum_add_distrib, ← Fintype.sum_prod_type]
    _ = 2 := by rw [hμ.2.1, hν.2.1]; norm_num

private lemma abs_sub_sum_kernel_le_two_norm {ι S : Type*} {A : ι → Type*} [Fintype S]
    {P : S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P) (x : S → ℝ)
    (s : S) (a : JointAction A) :
    |x s - ∑ s' : S, P s a s' * x s'| ≤ 2 * ‖WithLp.toLp 2 x‖ := by
  have h1 : |x s| ≤ ‖WithLp.toLp 2 x‖ := abs_apply_le_norm_euclidean x s
  have h2 : |∑ s' : S, P s a s' * x s'| ≤ ‖WithLp.toLp 2 x‖ := by
    calc |∑ s' : S, P s a s' * x s'|
        ≤ ∑ s' : S, |P s a s' * x s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, P s a s' * |x s'| := Finset.sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg s a s')]
      _ ≤ ∑ s' : S, P s a s' * ‖WithLp.toLp 2 x‖ := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_norm_euclidean x s') (hP.nonneg s a s')
      _ = ‖WithLp.toLp 2 x‖ := by rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
  have htri : |x s - ∑ s' : S, P s a s' * x s'| ≤ |x s| + |∑ s' : S, P s a s' * x s'| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x s) (-∑ s' : S, P s a s' * x s')
  linarith

private lemma abs_bellman_residual_optBias_le_shiftParam {ι S : Type*} {A : ι → Type*} [Fintype S]
    {P : S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep) {tMix : ℕ}
    {vstar : S → ℝ} (hvstar : vstar ∈ valueBoundSet tMix) (i : ι) (s : S)
    (a : JointAction A) :
    |∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a| ≤ shiftParam tMix := by
  have h1 : |∑ s' : S, P s a s' * vstar s'| ≤ 2 * (tMix : ℝ) := by
    calc |∑ s' : S, P s a s' * vstar s'|
        ≤ ∑ s' : S, |P s a s' * vstar s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, P s a s' * |vstar s'| := Finset.sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg s a s')]
      _ ≤ ∑ s' : S, P s a s' * (2 * (tMix : ℝ)) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hvstar s') (hP.nonneg s a s')
      _ = 2 * (tMix : ℝ) := by rw [← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
  have h2 : |vstar s| ≤ 2 * (tMix : ℝ) := hvstar s
  have h3 : |localReward P rStep i s a| ≤ 1 := by
    have hm := localReward_mem_Icc hP hr i s a
    exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have htri : |∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a| ≤
      |∑ s' : S, P s a s' * vstar s'| + |vstar s| + |localReward P rStep i s a| := by
    have ha := abs_add_le (∑ s' : S, P s a s' * vstar s' - vstar s) (localReward P rStep i s a)
    have hb : |∑ s' : S, P s a s' * vstar s' - vstar s| ≤
        |∑ s' : S, P s a s' * vstar s'| + |vstar s| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∑ s' : S, P s a s' * vstar s') (-vstar s)
    linarith
  rw [shiftParam_def]; linarith

private lemma sum_norm_consensusVec_sub_mean_le {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] {Wmat : Matrix ι ι ℝ} (hW : Wmat ∈ doublyStochastic ℝ ι) (v : ι → S → ℝ) :
    ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ consensusVec Wmat v i s - agentMean v s)‖ ≤
      ∑ j : ι, ‖WithLp.toLp 2 (fun s ↦ v j s - agentMean v s)‖ := by
  have hpt (i : ι) :
      ‖WithLp.toLp 2 (fun s ↦ consensusVec Wmat v i s - agentMean v s)‖ ≤
        ∑ j : ι, Wmat i j * ‖WithLp.toLp 2 (fun s ↦ v j s - agentMean v s)‖ := by
    have heq : WithLp.toLp 2 (fun s ↦ consensusVec Wmat v i s - agentMean v s) =
        ∑ j : ι, Wmat i j • WithLp.toLp 2 (fun s ↦ v j s - agentMean v s) := by
      ext s
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        consensusVec_apply]
      have hbar : (∑ j : ι, Wmat i j) * agentMean v s = agentMean v s := by
        rw [sum_row_of_mem_doublyStochastic hW i, one_mul]
      calc ∑ j : ι, Wmat i j * v j s - agentMean v s
          = ∑ j : ι, Wmat i j * v j s - ∑ j : ι, Wmat i j * agentMean v s := by
            rw [← Finset.sum_mul, hbar]
        _ = ∑ j : ι, Wmat i j * (v j s - agentMean v s) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
  calc ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ consensusVec Wmat v i s - agentMean v s)‖
      ≤ ∑ i : ι, ∑ j : ι, Wmat i j * ‖WithLp.toLp 2 (fun s ↦ v j s - agentMean v s)‖ :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = ∑ j : ι, (∑ i : ι, Wmat i j) * ‖WithLp.toLp 2 (fun s ↦ v j s - agentMean v s)‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι, ‖WithLp.toLp 2 (fun s ↦ v j s - agentMean v s)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hW j, one_mul]

private lemma sum_abs_consensusVec_sub_mean_le {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)] {Wmat : Matrix ι ι ℝ}
    (hW : Wmat ∈ doublyStochastic ℝ ι) (μ : ι → S × JointAction A → ℝ) :
    ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        |consensusVec Wmat μ i (s, a) - agentMean μ (s, a)| ≤
      ∑ j : ι, ∑ s : S, ∑ a : JointAction A, |μ j (s, a) - agentMean μ (s, a)| := by
  have hpt (i : ι) (s : S) (a : JointAction A) :
      |consensusVec Wmat μ i (s, a) - agentMean μ (s, a)| ≤
        ∑ j : ι, Wmat i j * |μ j (s, a) - agentMean μ (s, a)| := by
    have heq : consensusVec Wmat μ i (s, a) - agentMean μ (s, a) =
        ∑ j : ι, Wmat i j * (μ j (s, a) - agentMean μ (s, a)) := by
      have hbar : (∑ j : ι, Wmat i j) * agentMean μ (s, a) = agentMean μ (s, a) := by
        rw [sum_row_of_mem_doublyStochastic hW i, one_mul]
      calc consensusVec Wmat μ i (s, a) - agentMean μ (s, a)
          = ∑ j : ι, Wmat i j * μ j (s, a) - (∑ j : ι, Wmat i j) * agentMean μ (s, a) := by
            rw [consensusVec_apply, hbar]
        _ = ∑ j : ι, Wmat i j * μ j (s, a) - ∑ j : ι, Wmat i j * agentMean μ (s, a) := by
            rw [Finset.sum_mul]
        _ = ∑ j : ι, Wmat i j * (μ j (s, a) - agentMean μ (s, a)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (Wmat i j) _ _).symm
    rw [heq]
    calc |∑ j : ι, Wmat i j * (μ j (s, a) - agentMean μ (s, a))|
        ≤ ∑ j : ι, |Wmat i j * (μ j (s, a) - agentMean μ (s, a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, Wmat i j * |μ j (s, a) - agentMean μ (s, a)| :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
  calc ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        |consensusVec Wmat μ i (s, a) - agentMean μ (s, a)|
      ≤ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          ∑ j : ι, Wmat i j * |μ j (s, a) - agentMean μ (s, a)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          hpt i s a
    _ = ∑ s : S, ∑ a : JointAction A, ∑ i : ι, ∑ j : ι,
          Wmat i j * |μ j (s, a) - agentMean μ (s, a)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ a : JointAction A, ∑ j : ι,
          (∑ i : ι, Wmat i j) * |μ j (s, a) - agentMean μ (s, a)| := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ s : S, ∑ a : JointAction A, ∑ j : ι, |μ j (s, a) - agentMean μ (s, a)| := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hW j, one_mul]
    _ = ∑ s : S, ∑ j : ι, ∑ a : JointAction A, |μ j (s, a) - agentMean μ (s, a)| :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ = ∑ j : ι, ∑ s : S, ∑ a : JointAction A, |μ j (s, a) - agentMean μ (s, a)| :=
        Finset.sum_comm

end Helpers

section CrossTermExpectations

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Expected bound on the first consensus cross-term `Term_1` in `kl_divergence_martingale`. -/
theorem integral_crossTerm1_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hE : IsErgodicMDP P τ) (tMix : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    let α := (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
          ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
              rmapdMeanValue rStep W τ tMix α β t ω s) -
            ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
              rmapdMeanValue rStep W τ tMix α β t ω s')) ∂law ≤
      4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
        (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2 := by
  intro α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let μstar := optOccupancy hU rStep
  have hμstar_mem : μstar ∈ occupancySet τ := optOccupancy_mem_occupancySet hE rStep
  have hpt (ω : ℕ → AgentStep ι S A) :
      β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
            ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
                rmapdMeanValue rStep W τ tMix α β t ω s) -
              ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
                rmapdMeanValue rStep W τ tMix α β t ω s')) ≤
        (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω j s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖) := by
    let μ := rmapdOccupancy rStep W τ tMix α β t ω
    let v := rmapdValue rStep W τ tMix α β t ω
    let vtilde := rmapdConsensusValue rStep W τ tMix α β t ω
    let vbar := rmapdMeanValue rStep W τ tMix α β t ω
    have hi_le (i : ι) :
        ∑ s : S, ∑ a : JointAction A,
            (μ i (s, a) - μstar (s, a)) *
              ((vtilde i s - vbar s) - ∑ s' : S, P s a s' * (vtilde i s' - vbar s')) ≤
          4 * ‖WithLp.toLp 2 (fun s ↦ vtilde i s - vbar s)‖ := by
      let x : S → ℝ := fun s ↦ vtilde i s - vbar s
      calc ∑ s : S, ∑ a : JointAction A,
            (μ i (s, a) - μstar (s, a)) * (x s - ∑ s' : S, P s a s' * x s')
          ≤ ∑ s : S, ∑ a : JointAction A,
              |μ i (s, a) - μstar (s, a)| * |x s - ∑ s' : S, P s a s' * x s'| :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
              rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ s : S, ∑ a : JointAction A,
              |μ i (s, a) - μstar (s, a)| * (2 * ‖WithLp.toLp 2 x‖) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (abs_sub_sum_kernel_le_two_norm hP x s a) (abs_nonneg _)
        _ = (∑ s : S, ∑ a : JointAction A, |μ i (s, a) - μstar (s, a)|) *
              (2 * ‖WithLp.toLp 2 x‖) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ 2 * (2 * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_sub_occupancy_le_two
                (rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω i) hμstar_mem)
              (by positivity)
        _ = 4 * ‖WithLp.toLp 2 x‖ := by ring
    have hsum_i : ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μ i (s, a) - μstar (s, a)) *
            ((vtilde i s - vbar s) - ∑ s' : S, P s a s' * (vtilde i s' - vbar s')) ≤
        4 * ∑ j : ι, ‖WithLp.toLp 2 (fun s ↦ v j s - vbar s)‖ := by
      calc ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μ i (s, a) - μstar (s, a)) *
              ((vtilde i s - vbar s) - ∑ s' : S, P s a s' * (vtilde i s' - vbar s'))
          ≤ ∑ i : ι, 4 * ‖WithLp.toLp 2 (fun s ↦ vtilde i s - vbar s)‖ :=
            Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = 4 * ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ vtilde i s - vbar s)‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ j : ι, ‖WithLp.toLp 2 (fun s ↦ v j s - vbar s)‖ :=
            mul_le_mul_of_nonneg_left
              (sum_norm_consensusVec_sub_mean_le (hW.doublyStochastic t) v) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hsum_i (mul_nonneg hβ (by positivity) :
      0 ≤ β * (Fintype.card ι : ℝ)⁻¹)
    linarith
  have hint_lhs : Integrable (fun ω ↦ β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
      ∑ a : JointAction A, (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
        ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s) -
          ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
            rmapdMeanValue rStep W τ tMix α β t ω s'))) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdConsensusValue_def, rmapdMeanValue_def, ho, hv]
  have hint_rhs : Integrable (fun ω ↦ (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
      ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω j s -
        rmapdMeanValue rStep W τ tMix α β t ω s)‖)) law :=
    (integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanValue_def, hv]).const_mul _
  have habs_α : |α| = (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β :=
    abs_of_nonneg (by dsimp only [α]; positivity)
  calc ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
          ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
              rmapdMeanValue rStep W τ tMix α β t ω s) -
            ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
              rmapdMeanValue rStep W τ tMix α β t ω s')) ∂law
      ≤ ∫ ω, (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω j s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖) ∂law :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (4 * β) * ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω j s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖ ∂law := integral_const_mul _ _
    _ ≤ (4 * β) * (Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * |α| *
          partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left
          (integral_mean_l2_rmapdValue_sub_le P hP rStep hW hτ tMix α β t) (by positivity)
    _ = 4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2 := by
        rw [habs_α]; ring

/-- Expected bound on the second consensus cross-term `Term_2` in `kl_divergence_martingale`. -/
theorem integral_crossTerm2_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hE : IsErgodicMDP P τ) (tMix : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    let α := (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
          (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
              rmapdMeanValue rStep W τ tMix α β t ω s') -
            (rmapdValue rStep W τ tMix α β t ω i s -
              rmapdMeanValue rStep W τ tMix α β t ω s)) ∂law ≤
      4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
        (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2 := by
  intro α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let μstar := optOccupancy hU rStep
  have hμstar_mem : μstar ∈ occupancySet τ := optOccupancy_mem_occupancySet hE rStep
  have hpt (ω : ℕ → AgentStep ι S A) :
      β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
                rmapdMeanValue rStep W τ tMix α β t ω s') -
              (rmapdValue rStep W τ tMix α β t ω i s -
                rmapdMeanValue rStep W τ tMix α β t ω s)) ≤
        (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖) := by
    let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
    let v := rmapdValue rStep W τ tMix α β t ω
    let vbar := rmapdMeanValue rStep W τ tMix α β t ω
    have hi_le (i : ι) :
        ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * (v i s' - vbar s') - (v i s - vbar s)) ≤
          4 * ‖WithLp.toLp 2 (fun s ↦ v i s - vbar s)‖ := by
      let y : S → ℝ := fun s ↦ v i s - vbar s
      calc ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μstar (s, a)) * (∑ s' : S, P s a s' * y s' - y s)
          ≤ ∑ s : S, ∑ a : JointAction A,
              |μtilde i (s, a) - μstar (s, a)| * |∑ s' : S, P s a s' * y s' - y s| :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
              rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ s : S, ∑ a : JointAction A,
              |μtilde i (s, a) - μstar (s, a)| * (2 * ‖WithLp.toLp 2 y‖) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left
                ((abs_sub_comm _ _).trans_le (abs_sub_sum_kernel_le_two_norm hP y s a))
                (abs_nonneg _)
        _ = (∑ s : S, ∑ a : JointAction A, |μtilde i (s, a) - μstar (s, a)|) *
              (2 * ‖WithLp.toLp 2 y‖) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ 2 * (2 * ‖WithLp.toLp 2 y‖) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_sub_occupancy_le_two
                (rmapdConsensusOccupancy_mem_occupancySet hW hτ tMix α β t ω i) hμstar_mem)
              (by positivity)
        _ = 4 * ‖WithLp.toLp 2 y‖ := by ring
    have hsum_i : ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μtilde i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * (v i s' - vbar s') - (v i s - vbar s)) ≤
        4 * ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ v i s - vbar s)‖ := by
      calc ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * (v i s' - vbar s') - (v i s - vbar s))
          ≤ ∑ i : ι, 4 * ‖WithLp.toLp 2 (fun s ↦ v i s - vbar s)‖ :=
            Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = 4 * ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ v i s - vbar s)‖ :=
            (Finset.mul_sum _ _ _).symm
    have hm := mul_le_mul_of_nonneg_left hsum_i (mul_nonneg hβ (by positivity) :
      0 ≤ β * (Fintype.card ι : ℝ)⁻¹)
    linarith
  have hint_lhs : Integrable (fun ω ↦ β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
      ∑ a : JointAction A, (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
          μstar (s, a)) *
        (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
            rmapdMeanValue rStep W τ tMix α β t ω s') -
          (rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s))) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdConsensusOccupancy_def, rmapdMeanValue_def, ho, hv]
  have hint_rhs : Integrable (fun ω ↦ (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
        rmapdMeanValue rStep W τ tMix α β t ω s)‖)) law :=
    (integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanValue_def, hv]).const_mul _
  have habs_α : |α| = (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β :=
    abs_of_nonneg (by dsimp only [α]; positivity)
  calc ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
              rmapdMeanValue rStep W τ tMix α β t ω s') -
            (rmapdValue rStep W τ tMix α β t ω i s -
              rmapdMeanValue rStep W τ tMix α β t ω s)) ∂law
      ≤ ∫ ω, (4 * β) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖) ∂law :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (4 * β) * ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖ ∂law := integral_const_mul _ _
    _ ≤ (4 * β) * (Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * |α| *
          partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left
          (integral_mean_l2_rmapdValue_sub_le P hP rStep hW hτ tMix α β t) (by positivity)
    _ = 4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2 := by
        rw [habs_α]; ring

/-- Expected bound on the third consensus cross-term `Term_3` in `kl_divergence_martingale`. -/
theorem integral_crossTerm3_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    let α := (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
            (∑ s' : S, P s a s' * optBias hU rStep s' - optBias hU rStep s +
              localReward P rStep i s a) ∂law ≤
      2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) * partialNetworkConst ι B η t * β ^ 2 := by
  intro α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let vstar := optBias hU rStep
  have hvstar_mem : vstar ∈ valueBoundSet tMix := by
    simpa only [vstar, Subsingleton.elim hU hFM.isUnichain] using optBias_mem_valueBoundSet hr hFM
  have hM := (shiftParam_pos tMix).le
  have hpt (ω : ℕ → AgentStep ι S A) :
      β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) ≤
        (β * shiftParam tMix) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∑ s : S, ∑ a : JointAction A,
          |rmapdOccupancy rStep W τ tMix α β t ω j (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|) := by
    let μ := rmapdOccupancy rStep W τ tMix α β t ω
    let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
    let μbar := rmapdMeanOccupancy rStep W τ tMix α β t ω
    have hsum_i : ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μtilde i (s, a) - μbar (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) ≤
        shiftParam tMix * ∑ j : ι, ∑ s : S, ∑ a : JointAction A, |μ j (s, a) - μbar (s, a)| := by
      calc ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μbar (s, a)) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a)
          ≤ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              |μtilde i (s, a) - μbar (s, a)| *
                |∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              |μtilde i (s, a) - μbar (s, a)| * shiftParam tMix :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left
                (abs_bellman_residual_optBias_le_shiftParam hP hr hvstar_mem i s a) (abs_nonneg _)
        _ = shiftParam tMix * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              |μtilde i (s, a) - μbar (s, a)| := by
            simp_rw [← Finset.sum_mul]; ring
        _ ≤ shiftParam tMix * ∑ j : ι, ∑ s : S, ∑ a : JointAction A, |μ j (s, a) - μbar (s, a)| :=
            mul_le_mul_of_nonneg_left
              (sum_abs_consensusVec_sub_mean_le (hW.doublyStochastic t) μ) hM
    have hm := mul_le_mul_of_nonneg_left hsum_i (mul_nonneg hβ (by positivity) :
      0 ≤ β * (Fintype.card ι : ℝ)⁻¹)
    linarith
  have hint_lhs : Integrable (fun ω ↦ β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
      ∑ a : JointAction A, (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
        (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a)) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdConsensusOccupancy_def, rmapdMeanOccupancy_def, ho]
  have hint_rhs : Integrable (fun ω ↦ (β * shiftParam tMix) * ((Fintype.card ι : ℝ)⁻¹ *
      ∑ j : ι, ∑ s : S, ∑ a : JointAction A, |rmapdOccupancy rStep W τ tMix α β t ω j (s, a) -
        rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|)) law :=
    (integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanOccupancy_def, ho]).const_mul _
  calc ∫ ω, β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) ∂law
      ≤ ∫ ω, (β * shiftParam tMix) * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∑ s : S,
          ∑ a : JointAction A, |rmapdOccupancy rStep W τ tMix α β t ω j (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)|) ∂law :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (β * shiftParam tMix) * ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∑ s : S,
          ∑ a : JointAction A, |rmapdOccupancy rStep W τ tMix α β t ω j (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)| ∂law := integral_const_mul _ _
    _ ≤ (β * shiftParam tMix) * (2 * shiftParam tMix * β * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left
          (integral_mean_l1_rmapdOccupancy_sub_le P hP hr hW hτ tMix α hβ t)
          (mul_nonneg hβ hM)
    _ = 2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * partialNetworkConst ι B η t * β ^ 2 := by ring

end CrossTermExpectations

section ExpectedDescentAndRate

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

private lemma integrable_lyapunovFn [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (hU : IsUnichainMDP P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (lyapunovFn P hU rStep W τ tMix α β t)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
    simp only [lyapunovFn_def, rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h,
      rmapdValue_depends_frestrictLe rStep W τ tMix α β t h]

private lemma integrable_dualityGapFn [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (hU : IsUnichainMDP P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Integrable (dualityGapFn P hU rStep W τ tMix α β t)
      (rmapdLaw P hP rStep hW hτ tMix α β) :=
  integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
    simp only [dualityGapFn_def, rmapdMeanOccupancy_def,
      rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h]

/-- Unconditional one-step expected descent for the repaired Lyapunov function `ℰ_t`. -/
theorem integral_lyapunovFn_succ_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    let α := (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law ≤
      ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
        β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law +
        16 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
  intro α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let c0 : ℝ :=
    (2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) +
      (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2) * β ^ 2
  let f1 : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦
    β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
      (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
        ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s) -
          ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
            rmapdMeanValue rStep W τ tMix α β t ω s'))
  let f2 : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦
    β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
      (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
        (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
            rmapdMeanValue rStep W τ tMix α β t ω s') -
          (rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s))
  let f3 : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦
    β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
      (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
        rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
          (∑ s' : S, P s a s' * optBias hU rStep s' - optBias hU rStep s +
            localReward P rStep i s a)
  have hint_lyap : Integrable (lyapunovFn P hU rStep W τ tMix α β t) law :=
    integrable_lyapunovFn P hP hU rStep hW hτ tMix α β t
  have hint_gap : Integrable (dualityGapFn P hU rStep W τ tMix α β t) law :=
    integrable_dualityGapFn P hP hU rStep hW hτ tMix α β t
  have hint_f1 : Integrable f1 law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [f1, rmapdConsensusValue_def, rmapdMeanValue_def, ho, hv]
  have hint_f2 : Integrable f2 law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      have hv := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [f2, rmapdConsensusOccupancy_def, rmapdMeanValue_def, ho, hv]
  have hint_f3 : Integrable f3 law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have ho := rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h
      simp only [f3, rmapdConsensusOccupancy_def, rmapdMeanOccupancy_def, ho]
  have hint_rhs :
      Integrable (fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω + c0 + f1 ω + f2 ω + f3 ω) law :=
    ((((hint_lyap.sub (hint_gap.const_mul β)).add (integrable_const c0)).add hint_f1).add
      hint_f2).add hint_f3
  have hint_eq :
      ∫ ω, (lyapunovFn P hU rStep W τ tMix α β t ω -
          β * dualityGapFn P hU rStep W τ tMix α β t ω + c0 + f1 ω + f2 ω + f3 ω) ∂law =
        ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
          β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law +
          c0 + ∫ ω, f1 ω ∂law + ∫ ω, f2 ω ∂law + ∫ ω, f3 ω ∂law := by
    have h12 : Integrable (fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω) law :=
      hint_lyap.sub (hint_gap.const_mul β)
    have h12c : Integrable (fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω + c0) law :=
      h12.add (integrable_const c0)
    have h12c1 : Integrable (fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω + c0 + f1 ω) law :=
      h12c.add hint_f1
    have h12c12 : Integrable (fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω + c0 + f1 ω + f2 ω) law :=
      h12c1.add hint_f2
    rw [integral_add h12c12 hint_f3, integral_add h12c1 hint_f2, integral_add h12c hint_f1,
      integral_add h12 (integrable_const c0),
      integral_sub hint_lyap (hint_gap.const_mul β), integral_const_mul, integral_const]
    simp only [MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  have hce_int : ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law ≤
      ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
        β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law +
        c0 + ∫ ω, f1 ω ∂law + ∫ ω, f2 ω ∂law + ∫ ω, f3 ω ∂law := by
    rw [← integral_condExp (Filtration.piLE.le t), ← hint_eq]
    exact integral_mono_ae integrable_condExp hint_rhs
      (kl_divergence_martingale hr hW hE hFM hβ t)
  have hf1_le := integral_crossTerm1_le (rStep := rStep) hW hE tMix hβ t
  have hf2_le := integral_crossTerm2_le (rStep := rStep) hW hE tMix hβ t
  have hf3_le := integral_crossTerm3_le hr hW hE hFM hβ t
  have hsqrtN : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hScard : 1 ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hAcard : 1 ≤ (Fintype.card (JointAction A) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD1 : 1 ≤ networkConst ι B η := one_le_networkConst hW.one_le hW.eta_pos hW.eta_lt_one
  have hZ_le_D : partialNetworkConst ι B η t ≤ networkConst ι B η :=
    partialNetworkConst_le_networkConst hW.one_le hW.eta_pos hW.eta_lt_one t
  have hM_ge : (tMix : ℝ) ≤ shiftParam tMix := by
    rw [shiftParam_def]; linarith [show (0 : ℝ) ≤ (tMix : ℝ) by positivity]
  have hM_sq : (tMix : ℝ) ^ 2 ≤ (shiftParam tMix) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hM_ge 2
  have hinv_eta : 1 / η ≤ networkConst ι B η / 8 :=
    (inv_eta_lt_networkConst_div_eight hW.one_le hW.eta_pos hW.eta_lt_one).le
  have hsqrt2 : Real.sqrt 2 ≤ 1.45 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hDpos : 0 ≤ networkConst ι B η :=
    (zero_lt_networkConst hW.one_le hW.eta_pos hW.eta_lt_one).le
  have hMpos : 0 ≤ shiftParam tMix := (shiftParam_pos tMix).le
  have hZpos : 0 ≤ partialNetworkConst ι B η t :=
    (zero_lt_partialNetworkConst hW.one_le hW.eta_pos hW.eta_lt_one t).le
  have hc_base :
      c0 ≤ (2 + 1 / 8) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
        networkConst ι B η * β ^ 2 := by
    have h1 : 2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * β ^ 2 ≤
        2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
      have hsub : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι : ℝ) * networkConst ι B η :=
        one_le_mul_of_one_le_of_one_le hsqrtN hD1
      calc 2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * β ^ 2
          = (2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
              (shiftParam tMix) ^ 2 * β ^ 2) * 1 := by ring
        _ ≤ (2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
              (shiftParam tMix) ^ 2 * β ^ 2) *
              (Real.sqrt (Fintype.card ι : ℝ) * networkConst ι B η) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
              (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
              networkConst ι B η * β ^ 2 := by ring
    have h2 : (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β ^ 2 ≤
        (1 / 8) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
      have hNA : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card (JointAction A) : ℝ) :=
        one_le_mul_of_one_le_of_one_le hsqrtN hAcard
      calc (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β ^ 2
          ≤ (networkConst ι B η / 8) * (Fintype.card S : ℝ) * (shiftParam tMix) ^ 2 * β ^ 2 := by
            gcongr
        _ = ((1 / 8) * (Fintype.card S : ℝ) * (shiftParam tMix) ^ 2 *
              networkConst ι B η * β ^ 2) * 1 := by ring
        _ ≤ ((1 / 8) * (Fintype.card S : ℝ) * (shiftParam tMix) ^ 2 *
              networkConst ι B η * β ^ 2) *
              (Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card (JointAction A) : ℝ)) :=
            mul_le_mul_of_nonneg_left hNA (by positivity)
        _ = (1 / 8) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
              (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
              networkConst ι B η * β ^ 2 := by ring
    dsimp only [c0]; linarith
  have hc_12 :
      4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2 ≤
        (4 * 1.45) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
    calc 4 * Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (tMix : ℝ) ^ 2 * partialNetworkConst ι B η t * β ^ 2
        ≤ (4 * 1.45) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (shiftParam tMix) ^ 2 * networkConst ι B η * β ^ 2 := by
          gcongr
      _ = ((4 * 1.45) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (shiftParam tMix) ^ 2 * networkConst ι B η * β ^ 2) * 1 := by ring
      _ ≤ ((4 * 1.45) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (shiftParam tMix) ^ 2 * networkConst ι B η * β ^ 2) *
            (Fintype.card (JointAction A) : ℝ) :=
          mul_le_mul_of_nonneg_left hAcard (by positivity)
      _ = (4 * 1.45) * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
            networkConst ι B η * β ^ 2 := by ring
  have hc_3 :
      2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * partialNetworkConst ι B η t * β ^ 2 ≤
        2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
    calc 2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * partialNetworkConst ι B η t * β ^ 2
        ≤ 2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * networkConst ι B η * β ^ 2 := by
          gcongr
      _ = (2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
            (shiftParam tMix) ^ 2 * networkConst ι B η * β ^ 2) * 1 := by ring
      _ ≤ (2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
            (shiftParam tMix) ^ 2 * networkConst ι B η * β ^ 2) *
            Real.sqrt (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrtN (by positivity)
      _ = 2 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
            networkConst ι B η * β ^ 2 := by ring
  have hsum_coeff :
      c0 + ∫ ω, f1 ω ∂law + ∫ ω, f2 ω ∂law + ∫ ω, f3 ω ∂law ≤
        16 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
          networkConst ι B η * β ^ 2 := by
    have hquad_nn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
        networkConst ι B η * β ^ 2 := by positivity
    have hf1' := hf1_le.trans hc_12
    have hf2' := hf2_le.trans hc_12
    have hf3' := hf3_le.trans hc_3
    have hsum16 : (2 + 1 / 8 + 4 * 1.45 + 4 * 1.45 + 2 : ℝ) ≤ 16 := by norm_num
    calc c0 + ∫ ω, f1 ω ∂law + ∫ ω, f2 ω ∂law + ∫ ω, f3 ω ∂law
        ≤ (2 + 1 / 8 + 4 * 1.45 + 4 * 1.45 + 2) *
            (Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
              (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
              networkConst ι B η * β ^ 2) := by linarith
      _ ≤ 16 * (Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
            networkConst ι B η * β ^ 2) := mul_le_mul_of_nonneg_right hsum16 hquad_nn
      _ = 16 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
            (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
            networkConst ι B η * β ^ 2 := by ring
  linarith

end ExpectedDescentAndRate

section StepSize

/-- Optimal dual step size `β` for `T` iterations of RMAPD. -/
noncomputable def rmapdBeta (ι S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι] [Fintype S]
    [∀ i, Fintype (A i)] (B : ℕ) (η : ℝ) (tMix T : ℕ) : ℝ :=
  Real.sqrt (rmapdInitBound S A / (16 * Real.sqrt (Fintype.card ι : ℝ) *
    (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 *
    networkConst ι B η * (T : ℝ)))

/-- Optimal primal step size `α = |S| * tMix² * β` for `T` iterations of RMAPD. -/
noncomputable def rmapdAlpha (ι S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι] [Fintype S]
    [∀ i, Fintype (A i)] (B : ℕ) (η : ℝ) (tMix T : ℕ) : ℝ :=
  (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * rmapdBeta ι S A B η tMix T

lemma rmapdBeta_nonneg {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    [∀ i, Fintype (A i)] (B : ℕ) (η : ℝ) (tMix T : ℕ) :
    0 ≤ rmapdBeta ι S A B η tMix T :=
  Real.sqrt_nonneg _

lemma rmapdBeta_pos {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype S] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {B : ℕ} (hB : 1 ≤ B) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (tMix : ℕ) {T : ℕ} (hT : 0 < T) :
    0 < rmapdBeta ι S A B η tMix T := by
  have hE0 : 0 < rmapdInitBound (ι := ι) S A :=
    lt_of_lt_of_le (by norm_num) (two_le_rmapdInitBound (ι := ι))
  have hN : (0 : ℝ) < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA : (0 : ℝ) < (Fintype.card (JointAction A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < shiftParam tMix := shiftParam_pos tMix
  have hD : 0 < networkConst ι B η := zero_lt_networkConst hB hη₀ hη₁
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  exact Real.sqrt_pos.mpr (div_pos hE0 (by positivity))

end StepSize

section ExpectedDescentAndRate

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Time-averaged mean occupancy measure `μ̂ = T⁻¹ ∑ t < T, μ̄^t`. -/
noncomputable def rmapdTimeAvgOccupancy (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (T : ℕ) (ω : ℕ → AgentStep ι S A)
    (sa : S × JointAction A) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, rmapdMeanOccupancy rStep W τ tMix α β t ω sa

omit [Nonempty S] [∀ i, Nonempty (A i)] in
/-- Definitional unfolding of `rmapdTimeAvgOccupancy`. -/
lemma rmapdTimeAvgOccupancy_def (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (T : ℕ) (ω : ℕ → AgentStep ι S A)
    (sa : S × JointAction A) :
    rmapdTimeAvgOccupancy rStep W τ tMix α β T ω sa =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, rmapdMeanOccupancy rStep W τ tMix α β t ω sa := rfl

/-- **Theorem 1 (`eq:KL_divergence_martingale_final400`)**: expected time-averaged duality gap
convergence rate `O(t̃_mix * √(√n * ℰ₀ * |S| * |A| * D(Γ, ρ) / T))` under optimal step size
`β = rmapdBeta ι S A B η tMix T` and `α = |S| * tMix² * β`. -/
theorem duality_gap_rate [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {T : ℕ} (hT : 0 < T) :
    let β := rmapdBeta ι S A B η tMix T
    let α := rmapdAlpha ι S A B η tMix T
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law ≤
      8 * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound (ι := ι) S A * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) * networkConst ι B η / (T : ℝ)) := by
  intro β α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let C : ℝ := 16 * Real.sqrt (Fintype.card ι : ℝ) * (Fintype.card S : ℝ) *
    (Fintype.card (JointAction A) : ℝ) * (shiftParam tMix) ^ 2 * networkConst ι B η
  have hE0_pos : 0 < rmapdInitBound (ι := ι) S A :=
    lt_of_lt_of_le (by norm_num) (two_le_rmapdInitBound (ι := ι))
  have hN_pos : (0 : ℝ) < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card (JointAction A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < shiftParam tMix := shiftParam_pos tMix
  have hD_pos : 0 < networkConst ι B η := zero_lt_networkConst hW.one_le hW.eta_pos hW.eta_lt_one
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hβ_pos : 0 < β := rmapdBeta_pos hW.one_le hW.eta_pos hW.eta_lt_one tMix hT
  have hstep (t : ℕ) :
      β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law ≤
        ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
          ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law + C * β ^ 2 := by
    have hdesc : ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law ≤
        ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
          β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law + C * β ^ 2 :=
      integral_lyapunovFn_succ_le hr hW hE hFM hβ_pos.le t
    linarith
  have htele :
      β * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law ≤
        ∫ ω, lyapunovFn P hU rStep W τ tMix α β 0 ω ∂law -
          ∫ ω, lyapunovFn P hU rStep W τ tMix α β T ω ∂law + (T : ℝ) * (C * β ^ 2) := by
    calc β * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law
        = ∑ t ∈ Finset.range T, β * ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T,
            (∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
              ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law + C * β ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (∑ t ∈ Finset.range T,
            (∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law -
              ∫ ω, lyapunovFn P hU rStep W τ tMix α β (t + 1) ω ∂law)) +
            ∑ _t ∈ Finset.range T, C * β ^ 2 := Finset.sum_add_distrib
      _ = ∫ ω, lyapunovFn P hU rStep W τ tMix α β 0 ω ∂law -
            ∫ ω, lyapunovFn P hU rStep W τ tMix α β T ω ∂law + (T : ℝ) * (C * β ^ 2) := by
          rw [Finset.sum_range_sub' (fun t ↦ ∫ ω, lyapunovFn P hU rStep W τ tMix α β t ω ∂law) T,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hE0_le : ∫ ω, lyapunovFn P hU rStep W τ tMix α β 0 ω ∂law ≤ rmapdInitBound S A := by
    have hpt : ∀ ω, lyapunovFn P hU rStep W τ tMix α β 0 ω ≤ rmapdInitBound S A := by
      intro ω
      simpa only [Subsingleton.elim hU hFM.isUnichain] using
        lyapunovFn_zero_le rStep hr hFM W τ α β ω
    calc ∫ ω, lyapunovFn P hU rStep W τ tMix α β 0 ω ∂law
        ≤ ∫ _ω, rmapdInitBound S A ∂law :=
          integral_mono (integrable_lyapunovFn P hP hU rStep hW hτ tMix α β 0)
            (integrable_const _) hpt
      _ = rmapdInitBound S A := by simp
  have hET_nn : 0 ≤ ∫ ω, lyapunovFn P hU rStep W τ tMix α β T ω ∂law :=
    integral_nonneg fun ω ↦ lyapunovFn_nonneg hU rStep hW hτ tMix α β T ω
  have hdiv :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law ≤
        rmapdInitBound S A / (β * (T : ℝ)) + C * β := by
    have hβT_pos : 0 < β * (T : ℝ) := mul_pos hβ_pos hT_pos
    have hbound : β * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law ≤
        rmapdInitBound S A + (T : ℝ) * (C * β ^ 2) := by linarith
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law
        = (β * ∑ t ∈ Finset.range T, ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law) /
            (β * (T : ℝ)) := by field_simp [hβ_pos.ne', hT_pos.ne']
      _ ≤ (rmapdInitBound S A + (T : ℝ) * (C * β ^ 2)) / (β * (T : ℝ)) :=
          div_le_div_of_nonneg_right hbound hβT_pos.le
      _ = rmapdInitBound S A / (β * (T : ℝ)) + C * β := by
          field_simp [hβ_pos.ne', hT_pos.ne']
  have hβ_def : β = Real.sqrt (rmapdInitBound S A / (C * (T : ℝ))) := by
    dsimp only [β, rmapdBeta, C]
  have hterm1 : rmapdInitBound S A / (β * (T : ℝ)) =
      4 * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) * rmapdInitBound S A *
        (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / (T : ℝ)) := by
    have hrad : rmapdInitBound S A / (β * (T : ℝ)) =
        Real.sqrt (rmapdInitBound S A * C / (T : ℝ)) := by
      have hsq : (rmapdInitBound S A / (β * (T : ℝ))) ^ 2 = rmapdInitBound S A * C / (T : ℝ) := by
        rw [div_pow, mul_pow, hβ_def,
          Real.sq_sqrt (div_nonneg hE0_pos.le (mul_pos hC_pos hT_pos).le)]
        field_simp [hC_pos.ne', hT_pos.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg hE0_pos.le (mul_pos hβ_pos hT_pos).le)]
    rw [hrad]
    have hfac : rmapdInitBound S A * C / (T : ℝ) = (4 * shiftParam tMix) ^ 2 *
        (Real.sqrt (Fintype.card ι : ℝ) * rmapdInitBound S A * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * networkConst ι B η / (T : ℝ)) := by
      dsimp only [C]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hterm2 : C * β = 4 * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) *
      rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
      networkConst ι B η / (T : ℝ)) := by
    have hrad : C * β = Real.sqrt (rmapdInitBound S A * C / (T : ℝ)) := by
      have hsq : (C * β) ^ 2 = rmapdInitBound S A * C / (T : ℝ) := by
        rw [mul_pow, hβ_def, Real.sq_sqrt (div_nonneg hE0_pos.le (mul_pos hC_pos hT_pos).le)]
        field_simp [hC_pos.ne', hT_pos.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hC_pos.le hβ_pos.le)]
    rw [hrad]
    have hfac : rmapdInitBound S A * C / (T : ℝ) = (4 * shiftParam tMix) ^ 2 *
        (Real.sqrt (Fintype.card ι : ℝ) * rmapdInitBound S A * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) * networkConst ι B η / (T : ℝ)) := by
      dsimp only [C]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  linarith [hterm1, hterm2]

/-- **Theorem 1 (time-averaged occupancy form, ``)**:
equivalent statement on the time-averaged mean occupancy `μ̂ = T⁻¹ ∑ t < T, μ̄^t`. -/
theorem duality_gap_rate_avgOccupancy [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {T : ℕ} (hT : 0 < T) :
    let β := rmapdBeta ι S A B η tMix T
    let α := rmapdAlpha ι S A B η tMix T
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    ∫ ω, (optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A,
        rmapdTimeAvgOccupancy rStep W τ tMix α β T ω (s, a) *
          (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
            teamReward P rStep s a)) ∂law ≤
      8 * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) * rmapdInitBound S A *
        (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / (T : ℝ)) := by
  intro β α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have heq : (fun ω ↦ optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A,
        rmapdTimeAvgOccupancy rStep W τ tMix α β T ω (s, a) *
          (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
            teamReward P rStep s a)) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        dualityGapFn P hU rStep W τ tMix α β t ω := by
    ext ω
    simp_rw [rmapdTimeAvgOccupancy, Finset.mul_sum, Finset.sum_mul, dualityGapFn_def, mul_add]
    have hlam : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, optAvgReward hU rStep =
        optAvgReward hU rStep := by
      simp [hT_ne]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlam]; congr 1
    calc ∑ s : S, ∑ a : JointAction A, ∑ t ∈ Finset.range T,
          (T : ℝ)⁻¹ * rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
            (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
              teamReward P rStep s a)
        = ∑ s : S, ∑ t ∈ Finset.range T, ∑ a : JointAction A,
            (T : ℝ)⁻¹ * rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
              (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
                teamReward P rStep s a) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ t ∈ Finset.range T, ∑ s : S, ∑ a : JointAction A,
            (T : ℝ)⁻¹ * (rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
              (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
                teamReward P rStep s a)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
      _ = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * ∑ s : S, ∑ a : JointAction A,
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
              (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
                teamReward P rStep s a) :=
          Finset.sum_congr rfl fun t _ ↦ by
            simp_rw [← Finset.mul_sum]
  have hint_t (t : ℕ) : Integrable (dualityGapFn P hU rStep W τ tMix α β t) law :=
    integrable_dualityGapFn P hP hU rStep hW hτ tMix α β t
  rw [heq, integral_const_mul, integral_finsetSum _ fun t _ ↦ hint_t t]
  exact duality_gap_rate hr hW hE hFM hT

end ExpectedDescentAndRate

section ConvergenceInProbability

private lemma measurable_of_dependsOn_frestrictLe {ι S : Type*} {A : ι → Type*}
    [Finite ι] [Finite S] [Nonempty S] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    [MeasurableSpace (AgentStep ι S A)] [MeasurableSingletonClass (AgentStep ι S A)] (m : ℕ)
    (f : (ℕ → AgentStep ι S A) → ℝ)
    (hf : ∀ ω₁ ω₂, frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) m ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) m ω₂ → f ω₁ = f ω₂) :
    Measurable f := by
  classical
  let s₀ : AgentStep ι S A :=
    fun _ ↦ (Classical.arbitrary S, Classical.arbitrary (JointAction A), Classical.arbitrary S)
  let extPrefix : ((_ : Iic m) → AgentStep ι S A) → ℕ → AgentStep ι S A :=
    fun h k ↦ if hk : k ≤ m then h ⟨k, mem_Iic.2 hk⟩ else s₀
  let g : ((_ : Iic m) → AgentStep ι S A) → ℝ := fun h ↦ f (extPrefix h)
  have heq : f = fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) m ω) := by
    ext ω
    refine hf ω (extPrefix (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) m ω)) ?_
    funext k; dsimp only [extPrefix, frestrictLe]; simp [mem_Iic.mp k.2]
  rw [heq]
  exact (measurable_of_countable g).comp
    (measurable_frestrictLe (X := fun _ : ℕ ↦ AgentStep ι S A) m)

/-- Single-run iteration count for Lemma 2 (`prop`):
`⌈576 * τ² * (4 tMix + 1)² * √n * ℰ₀ * |S| * |A| * D(Γ, ρ) / ε²⌉`. -/
noncomputable def rmapdSampleCount (ι S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι]
    [Fintype S] [∀ i, Fintype (A i)] (B : ℕ) (η τ : ℝ) (tMix : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
    rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
    networkConst ι B η / ε ^ 2)

lemma one_le_rmapdSampleCount {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {B : ℕ} (hB : 1 ≤ B) {η τ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hτ : 1 < τ) (tMix : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    1 ≤ rmapdSampleCount ι S A B η τ tMix ε := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hM : 0 < shiftParam tMix := shiftParam_pos tMix
  have hN : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hE0 : 0 < rmapdInitBound (ι := ι) S A :=
    lt_of_lt_of_le (by norm_num) (two_le_rmapdInitBound (ι := ι))
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA : (0 : ℝ) < (Fintype.card (JointAction A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 < networkConst ι B η := zero_lt_networkConst hB hη₀ hη₁
  exact Nat.ceil_pos.mpr (by positivity)

lemma rmapdSampleCount_le {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {B : ℕ} (hB : 1 ≤ B) {η τ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hτ : 1 < τ) (tMix : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (rmapdSampleCount ι S A B η τ tMix ε : ℝ) ≤
      576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / ε ^ 2 + 1 := by
  have hτ0 : 0 ≤ τ := (zero_lt_one.trans hτ).le
  have hM : 0 ≤ shiftParam tMix := (shiftParam_pos tMix).le
  have hN : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_nonneg _
  have hE0 : 0 ≤ rmapdInitBound (ι := ι) S A :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_rmapdInitBound (ι := ι))
  have hS : 0 ≤ (Fintype.card S : ℝ) := Nat.cast_nonneg _
  have hA : 0 ≤ (Fintype.card (JointAction A) : ℝ) := Nat.cast_nonneg _
  have hD : 0 ≤ networkConst ι B η := (zero_lt_networkConst hB hη₀ hη₁).le
  exact (Nat.ceil_lt_add_one (by positivity)).le

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Output randomized joint policy `πhat(ω) = T⁻¹ ∑ t < T, π̄^t(ω)` generated by Algorithm 1. -/
noncomputable def rmapdOutputPolicy (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (T : ℕ) (ω : ℕ → AgentStep ι S A) :
    Matrix S (JointAction A) ℝ :=
  avgOccupancyPolicy (fun t : Fin T ↦ rmapdMeanOccupancy rStep W τ tMix α β t.1 ω)

lemma isStochasticMatrix_rmapdOutputPolicy [Nonempty ι] {T : ℕ} (hT : 0 < T)
    (rStep : ι → S → JointAction A → S → ℝ) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ)
    (ω : ℕ → AgentStep ι S A) :
    IsStochasticMatrix (rmapdOutputPolicy rStep W τ tMix α β T ω) :=
  isStochasticMatrix_avgOccupancyPolicy hT
    (fun t sa ↦ (rmapdMeanOccupancy_mem_occupancySet hW hτ tMix α β t.1 ω).1 sa)
    (fun t s ↦ sum_action_pos_of_mem_occupancySet (zero_lt_one.trans hτ)
      (rmapdMeanOccupancy_mem_occupancySet hW hτ tMix α β t.1 ω) s)

omit [Nonempty S] [∀ i, Nonempty (A i)] in
lemma rmapdOutputPolicy_depends_frestrictLe {T : ℕ} (hT : 0 < T)
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) {ω₁ ω₂ : ℕ → AgentStep ι S A}
    (h : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) ω₂) :
    rmapdOutputPolicy rStep W τ tMix α β T ω₁ =
      rmapdOutputPolicy rStep W τ tMix α β T ω₂ := by
  have hmean (t : Fin T) :
      rmapdMeanOccupancy rStep W τ tMix α β t.1 ω₁ =
        rmapdMeanOccupancy rStep W τ tMix α β t.1 ω₂ := by
    have ht : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t.1 ω₁ =
        frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t.1 ω₂ := by
      have hle : t.1 ≤ T - 1 := by omega
      funext ⟨k, hk⟩
      exact congrFun h ⟨k, mem_Iic.2 ((mem_Iic.1 hk).trans hle)⟩
    simp only [rmapdMeanOccupancy_def,
      rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t.1 ht]
  simp only [rmapdOutputPolicy, hmean]

/-- **Lemma 2 (`prop`)**: single-run PAC convergence in probability. After at least
`T ≥ rmapdSampleCount ι S A B η τ tMix ε` iterations with optimal step size
`β = rmapdBeta ι S A B η tMix T`, the output policy `πhat` is `ε`-optimal with probability at
least `2 / 3`. -/
theorem rmapd_convergence_in_probability [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hT_ge : rmapdSampleCount ι S A B η τ tMix ε ≤ T) :
    let hU := hE.isUnichain
    let hτ := hE.one_lt_tau
    let β := rmapdBeta ι S A B η tMix T
    let α := rmapdAlpha ι S A B η tMix T
    let hT := lt_of_lt_of_le (one_le_rmapdSampleCount hW.one_le hW.eta_pos hW.eta_lt_one hτ tMix hε)
      hT_ge
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hτ tMix α β
    (2 / 3 : ℝ) ≤ law.real {ω | optAvgReward hU rStep - ε ≤
      policyAvgReward rStep (hU.isUnichain_stochastic
        (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω))} := by
  intro hU hτ β α hT law
  let hP := hU.isMDPTransitionKernel
  let X : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦
    τ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualityGapFn P hU rStep W τ tMix α β t ω)
  have hX_nonneg (ω : ℕ → AgentStep ι S A) : 0 ≤ X ω := by
    have hτ0 : 0 ≤ τ := (zero_lt_one.trans hτ).le
    have hT0 : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
    exact mul_nonneg hτ0 (mul_nonneg hT0 (Finset.sum_nonneg fun t _ ↦
      dualityGapFn_nonneg hU rStep hW hτ tMix α β t ω))
  have hX_int : Integrable X law :=
    ((integrable_finsetSum _ fun t _ ↦
      integrable_dualityGapFn P hP hU rStep hW hτ tMix α β t).const_mul _).const_mul _
  have hEX_le : ∫ ω, X ω ∂law ≤ ε / 3 := by
    have hrate := duality_gap_rate hr hW hE hFM hT
    have hEX_eq : ∫ ω, X ω ∂law =
        τ * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, dualityGapFn P hU rStep W τ tMix α β t ω ∂law) := by
      dsimp only [X]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun t _ ↦ integrable_dualityGapFn P hP hU rStep hW hτ tMix α β t]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hceil : 576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound (ι := ι) S A * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) * networkConst ι B η / ε ^ 2 ≤ (T : ℝ) := by
      have hce : rmapdSampleCount ι S A B η τ tMix ε ≤ T := hT_ge
      rw [rmapdSampleCount] at hce
      exact (Nat.le_ceil _).trans (by exact_mod_cast hce)
    have hsq : (8 * τ * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / (T : ℝ))) ^ 2 ≤ (ε / 3) ^ 2 := by
      have hrad_nn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * rmapdInitBound S A *
          (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          networkConst ι B η / (T : ℝ) := by
        have hE0 := (by norm_num : (0 : ℝ) ≤ 2).trans
          (two_le_rmapdInitBound (ι := ι) (S := S) (A := A))
        have hD := (zero_lt_networkConst (ι := ι) hW.one_le hW.eta_pos hW.eta_lt_one).le
        positivity
      have h64 : (8 * τ * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) *
          rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          networkConst ι B η / (T : ℝ))) ^ 2 =
          (576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
            rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
            networkConst ι B η / (T : ℝ)) / 9 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
        ring
      have hdiv := (div_le_iff₀ (sq_pos_of_pos hε)).mp hceil
      have hprod : 576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
          rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          networkConst ι B η / (T : ℝ) ≤ ε ^ 2 := by
        rw [div_le_iff₀ hT_pos]; linarith
      rw [h64]
      linarith
    have hτ0 : 0 ≤ τ := (zero_lt_one.trans hτ).le
    have hM0 : 0 ≤ shiftParam tMix := (shiftParam_pos tMix).le
    have hrad_le : τ * (8 * shiftParam tMix * Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / (T : ℝ))) ≤ ε / 3 := by
      have hroot := le_of_sq_le_sq hsq (by positivity)
      linarith
    rw [hEX_eq]
    exact (mul_le_mul_of_nonneg_left hrate hτ0).trans hrad_le
  have hmarkov : law.real {ω | ε ≤ X ω} ≤ 1 / 3 := by
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX_nonneg) hX_int ε
    have hmul : ε * law.real {ω | ε ≤ X ω} ≤ ε * (1 / 3 : ℝ) := hm.trans (by linarith)
    exact le_of_mul_le_mul_left hmul hε
  have hgap_pt (ω : ℕ → AgentStep ι S A) :
      optAvgReward hU rStep - policyAvgReward rStep (hU.isUnichain_stochastic
        (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω)) ≤ X ω := by
    let μSeq : Fin T → S × JointAction A → ℝ :=
      fun t ↦ rmapdMeanOccupancy rStep W τ tMix α β t.1 ω
    have hbound := avg_reward_sub_policyAverageCost_le_tau_mul (teamReward P rStep) hT
      (fun t sa ↦ (rmapdMeanOccupancy_mem_occupancySet hW hτ tMix α β t.1 ω).1 sa)
      (fun t ↦ (rmapdMeanOccupancy_mem_occupancySet hW hτ tMix α β t.1 ω).2.1)
      hτ
      (fun t s ↦ (rmapdMeanOccupancy_mem_occupancySet hW hτ tMix α β t.1 ω).2.2 s)
      (hU.isUnichain_stochastic (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω))
      (fun s ↦ hE.stationary_upper (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω)
        s)
      (lam := optAvgReward hU rStep) (v := optBias hU rStep)
      (fun s a ↦ by linarith [optBias_dual_ineq hU rStep s a])
    have hsum_eq :
        (T : ℝ)⁻¹ * ∑ t : Fin T, (∑ s : S, ∑ a : JointAction A, μSeq t (s, a) *
            (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
              teamReward P rStep s a)) + optAvgReward hU rStep =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dualityGapFn P hU rStep W τ tMix α β t ω := by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ ∑ s : S, ∑ a : JointAction A,
        rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
          (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
            teamReward P rStep s a)) T]
      simp_rw [dualityGapFn_def, Finset.sum_add_distrib, mul_add]
      have hlam : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, optAvgReward hU rStep =
          optAvgReward hU rStep := by simp [hT_ne]
      rw [hlam]; ring
    simpa only [X, ← hsum_eq, policyAvgReward_def, rmapdOutputPolicy] using hbound
  let goodSet : Set (ℕ → AgentStep ι S A) :=
    {ω | optAvgReward hU rStep - ε ≤ policyAvgReward rStep (hU.isUnichain_stochastic
      (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω))}
  have hgood_meas : MeasurableSet goodSet := by
    let φ : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦ policyAvgReward rStep (hU.isUnichain_stochastic
      (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω))
    have hφ_meas : Measurable φ := by
      refine measurable_of_dependsOn_frestrictLe (T - 1) φ fun ω₁ ω₂ h ↦ ?_
      have hπ := rmapdOutputPolicy_depends_frestrictLe hT rStep W τ tMix α β h
      simp only [φ, hπ]
    exact hφ_meas (measurableSet_Ici : MeasurableSet (Set.Ici (optAvgReward hU rStep - ε)))
  have hcompl_sub : goodSetᶜ ⊆ {ω | ε ≤ X ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, goodSet] at hω
    have hgap := hgap_pt ω
    simp only [Set.mem_ofPred_eq]
    linarith
  have hcompl_le : law.real goodSetᶜ ≤ 1 / 3 :=
    (measureReal_mono hcompl_sub (measure_ne_top law _)).trans hmarkov
  have htot : law.real goodSet + law.real goodSetᶜ = 1 := by
    rw [measureReal_compl hgood_meas, MeasureTheory.probReal_univ, add_sub_cancel]
  change (2 / 3 : ℝ) ≤ law.real goodSet
  linarith

end ConvergenceInProbability

end Papers.arxiv_2110_12929
