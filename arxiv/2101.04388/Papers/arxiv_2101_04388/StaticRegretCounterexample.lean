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
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.StaticRegret
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Natural Logarithm vs. Base-2 Logarithm Bandit Counterexample for Theorem 1

This module constructs a standing-assumption-compliant $1$-user, $10$-channel, capacity-$1$
multi-user bandit system (`natLogMeanReward`, $\Delta = 1/20$, $T_0 = S_0 = 200$, $2000$ estimation
slots per epoch) demonstrating that after $L = 20$ complete epochs of Algorithm 1 at horizon
$T = 2137150$, $L = 20 > \ln T$ (while $20 < \log_2 T$), and the actual expected system regret of
`decentralizedPolicyReward` equals $36000$, strictly exceeding `staticTotalRegretBound` (evaluated
with the natural logarithm $\ln T$) while obeying `staticTotalRegretBoundLog2`.

## Main declarations

* `Papers.«arxiv-2101.04388».natLogMeanReward` and `Papers.«arxiv-2101.04388».natLogOptConfig`:
  $1$-user, $10$-channel, capacity-$1$ channel mean reward table and its unique optimal
  configuration.
* `Papers.«arxiv-2101.04388».theorem1_natural_log_counterexample`: end-to-end verification that
  Algorithm 1 incurs exact expected system regret $36000 > \mathrm{staticTotalRegretBound}$
  ($< 30028$) at $T = 2137150$, while bounded above by `staticTotalRegretBoundLog2`.

## Source correspondence

* Section IV (`ref.tex`, `\label{sec:anal}`, `\label{regret}`, lines 167–190).

## Formalization notes

* In Section IV (`ref.tex`, line 174), the proof writes $L < \log T$ for $L$ complete epochs whose
  allocation phases have durations $2^1, \dots, 2^L$. Interpreting $\log T$ as the natural logarithm
  $\ln T$ fails in `theorem1_natural_log_counterexample`, whereas the base-$2$ logarithm $\log_2 T$
  holds (`completedEpochs_lt_logb_two`, `completedEpochs_succ_le_logb_two`).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-- Concrete $10$-channel, capacity-$1$ mean reward table with $\mu(0, 1) = 1$ and $\mu(m, 1) = 0$
for $m \ne 0$. -/
noncomputable def natLogMeanReward (m : Fin 10) (n : ℕ) : ℝ :=
  if m = 0 ∧ n ≤ 1 then 1 else 0

lemma natLogMeanReward_def (m : Fin 10) (n : ℕ) :
    natLogMeanReward m n = if m = 0 ∧ n ≤ 1 then 1 else 0 := by rfl

/-- Unique optimal $1$-user configuration placing user $0$ on channel $0$. -/
def natLogOptConfig (m : Fin 10) : ℕ := if m = 0 then 1 else 0

lemma natLogOptConfig_def (m : Fin 10) :
    natLogOptConfig m = if m = 0 then 1 else 0 := by rfl

theorem isChannelMeanReward_natLogMeanReward : IsChannelMeanReward 1 natLogMeanReward := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun m n ↦ ?_, fun m n₁ n₂ _ hle ↦ ?_, fun m n hn ↦ ?_⟩
  · rw [natLogMeanReward_def]; split_ifs <;> norm_num
  · simp only [natLogMeanReward_def]
    split_ifs with h1 h2
    · norm_num
    · exact False.elim (h2 ⟨h1.1, hle.trans h1.2⟩)
    · norm_num
    · norm_num
  · rw [natLogMeanReward_def]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))

private lemma systemReward_natLogOptConfig :
    systemReward natLogMeanReward natLogOptConfig = 1 := by
  rw [systemReward_def, Finset.sum_eq_single 0]
  · simp [natLogOptConfig_def, natLogMeanReward_def]
  · intro m _ hm; simp [natLogOptConfig_def, hm]
  · simp

private lemma systemReward_natLogMeanReward_of_ne {k : Fin 10 → ℕ}
    (hk : IsFeasibleConfig 1 k) (hne : k ≠ natLogOptConfig) :
    systemReward natLogMeanReward k = 0 := by
  have hk0 : k 0 = 0 := by
    by_contra hpos
    have hk0_eq : k 0 = 1 := by have := hk.le_users 0; omega
    apply hne; ext m
    by_cases hm : m = 0
    · subst hm; simp [natLogOptConfig_def, hk0_eq]
    · have hle := Finset.add_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (0 : Fin 10)) (Finset.mem_univ m) (Ne.symm hm)
      have hkm : k m = 0 := by have := hk.sum_eq; omega
      simp [natLogOptConfig_def, hm, hkm]
  rw [systemReward_def]
  refine Finset.sum_eq_zero (fun m _ ↦ ?_)
  by_cases hm : m = 0
  · subst hm; simp [hk0]
  · simp [natLogMeanReward_def, hm]

theorem isOptimalConfig_natLogOptConfig :
    IsOptimalConfig 1 natLogMeanReward natLogOptConfig := by
  rw [isOptimalConfig_iff, systemReward_natLogOptConfig]
  refine ⟨by rw [isFeasibleConfig_iff]; decide, fun k hk ↦ ?_⟩
  by_cases hEq : k = natLogOptConfig
  · subst hEq; rw [systemReward_natLogOptConfig]
  · rw [systemReward_natLogMeanReward_of_ne hk hEq]; norm_num

private lemma fin1_apply_zero_of_channelOccupancy_eq {M : ℕ} {a : Fin 1 → Fin M} {ch : Fin M}
    (h : channelOccupancy a ch = 1) : a 0 = ch := by
  rw [channelOccupancy_def] at h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (h.symm ▸ Nat.one_pos)
  have hj_eq : j = 0 := Subsingleton.elim j 0
  simpa [hj_eq] using (Finset.mem_filter.mp hj).2

private lemma channelOccupancy_fin1_apply {M : ℕ} (a : Fin 1 → Fin M) :
    channelOccupancy a (a 0) = 1 := by
  rw [channelOccupancy_def]
  have hF : Finset.univ.filter (fun j : Fin 1 ↦ a j = a 0) = {0} := by
    ext j; fin_cases j; simp
  rw [hF]; rfl

/-- Deterministic $[0, 1]$-valued bandit reward environment realizing `natLogMeanReward` on
`(Unit, Measure.dirac ())`. -/
noncomputable def natLogRewardProcess (_t : ℕ) (_j : Fin 1) (m : Fin 10) (n : ℕ) (_ω : Unit) : ℝ :=
  natLogMeanReward m n

lemma natLogRewardProcess_def (t : ℕ) (j : Fin 1) (m : Fin 10) (n : ℕ) (ω : Unit) :
    natLogRewardProcess t j m n ω = natLogMeanReward m n := by rfl

/-- **Genuine bandit counterexample to interpreting $\log T$ as the natural logarithm $\ln T$ in
Theorem 1**: in the valid $1$-user, $10$-channel, capacity-$1$ system `natLogMeanReward`
($\Delta = 1/20$, $T_0 = S_0 = 200$, $2000$ estimation slots per epoch), after $L = 20$ complete
epochs at horizon $T = 2137150$, we have $20 = L > \ln T$ (while $20 < \log_2 T$), and the actual
expected regret of `decentralizedPolicyReward` on `natLogRewardProcess` (satisfying all standing
Theorem 1 reward-process hypotheses) equals $36000 > \mathrm{staticTotalRegretBound}$ ($< 30028$),
while bounded above by `staticTotalRegretBoundLog2`. -/
theorem theorem1_natural_log_counterexample :
    ∃ (Y : ℕ → Fin 1 → Fin 10 → ℕ → Unit → ℝ),
      let P : Measure Unit := Measure.dirac ()
      let Δ := rewardGapDelta 10 1 (systemReward natLogMeanReward natLogOptConfig) 0
      let hK : 1 ≤ 10 * 1 := by decide
      let hM : 2 ≤ 10 := by decide
      let hS0 : 1 ≤ 200 := by decide
      let rPol := decentralizedPolicyReward Y 0 1 200 1 hK hM hS0
      IsChannelMeanReward 1 natLogMeanReward ∧
      IsOptimalConfig 1 natLogMeanReward natLogOptConfig ∧
      (∀ k : Fin 10 → ℕ, IsOptimalConfig 1 natLogMeanReward k → k = natLogOptConfig) ∧
      (∀ k : Fin 10 → ℕ, IsFeasibleConfig 1 k → ¬IsOptimalConfig 1 natLogMeanReward k →
        systemReward natLogMeanReward k ≤ 0) ∧
      ProbabilityTheory.iIndepFun
        (fun t ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y t j m (n.1 + 1) ω) P ∧
      (∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P) ∧
      (∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t' j' m' n', 1 ≤ n' → ∫ ω, Y t' j' m' n' ω ∂P = natLogMeanReward m' n') ∧
      Δ = 1 / 20 ∧
      estimationSampleSize Δ = 200 ∧
      completedEpochs (activeEstSlots 1 10 1 200) 2137150 = 20 ∧
      Real.log 2137150 < 20 ∧
      20 < Real.logb 2 2137150 ∧
      stochasticExpectedRegret P natLogMeanReward natLogOptConfig 2137150 rPol = 36000 ∧
      staticTotalRegretBound 1 10 1 Δ 2137150 <
        stochasticExpectedRegret P natLogMeanReward natLogOptConfig 2137150 rPol ∧
      stochasticExpectedRegret P natLogMeanReward natLogOptConfig 2137150 rPol ≤
        staticTotalRegretBoundLog2 1 10 1 Δ 2137150 := by
  let Y := natLogRewardProcess
  let P : Measure Unit := Measure.dirac ()
  have hK : 1 ≤ 10 * 1 := by decide
  have hM : 2 ≤ 10 := by decide
  have hS0 : 1 ≤ 200 := by decide
  have hμ := isChannelMeanReward_natLogMeanReward
  have hkStar := isOptimalConfig_natLogOptConfig
  have hRewStar := systemReward_natLogOptConfig
  have hUnique : ∀ k : Fin 10 → ℕ, IsOptimalConfig 1 natLogMeanReward k → k = natLogOptConfig := by
    intro k hkOpt
    by_contra hne
    have h1 := hkOpt.systemReward_eq hkStar
    rw [systemReward_natLogMeanReward_of_ne hkOpt.isFeasibleConfig hne, hRewStar] at h1
    norm_num at h1
  have hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y t j m (n.1 + 1) ω) P := by
    let c : Fin 1 → Fin 10 → Fin 1 → ℝ := fun _ m n ↦ natLogMeanReward m (n.1 + 1)
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hAll : ∀ s ∈ S, c ∈ sets s
    · have hU : ∀ s ∈ S,
          (fun ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s =
            Set.univ :=
        fun s hs ↦ Set.eq_univ_of_forall (fun _ ↦ hAll s hs)
      have hInter : (⋂ s ∈ S,
          (fun ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s) =
          Set.univ :=
        Set.eq_univ_of_forall (fun ω ↦ Set.mem_iInter₂.mpr fun s hs ↦ by rw [hU s hs]; trivial)
      rw [hInter, show P Set.univ = 1 by simp [P]]
      exact (Finset.prod_eq_one (fun s hs ↦ by rw [hU s hs]; simp [P])).symm
    · push Not at hAll
      rcases hAll with ⟨s₀, hs₀, hnot⟩
      have hE : (fun ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y s₀ j m (n.1 + 1) ω) ⁻¹' sets s₀ =
          ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ ↦ hnot)
      have hInter : (⋂ s ∈ S,
          (fun ω (j : Fin 1) (m : Fin 10) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun ω hω ↦ by
          have hm := Set.mem_iInter₂.mp hω s₀ hs₀; rwa [hE] at hm)
      rw [hInter, measure_empty]
      exact (Finset.prod_eq_zero hs₀ (by rw [hE, measure_empty])).symm
  have hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P :=
    fun _ _ _ _ ↦ aemeasurable_const
  have hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ m' n' _ ↦ ⟨hμ.nonneg m' n', hμ.le_one m' n'⟩
  have hMean : ∀ t' j' m' n', 1 ≤ n' → ∫ ω, Y t' j' m' n' ω ∂P = natLogMeanReward m' n' :=
    fun _ _ _ _ _ ↦ by dsimp [Y, natLogRewardProcess, P]; rw [integral_dirac]
  have hΔ : rewardGapDelta 10 1 (systemReward natLogMeanReward natLogOptConfig) 0 = 1 / 20 := by
    rw [hRewStar, rewardGapDelta_def]; norm_num
  have hT0 : estimationSampleSize (1 / 20) = 200 := by rw [estimationSampleSize_def]; norm_num
  have hEstLen : (activeEstBlocks 1 10 1).length = 10 :=
    le_antisymm (by simpa using activeEstBlocks_length_le 1 10 1)
      (by simpa using mul_le_activeEstBlocks_length (M := 10) le_rfl le_rfl)
  have hEstSlots : activeEstSlots 1 10 1 200 = 2000 := by rw [activeEstSlots_def, hEstLen]
  have hComp : completedEpochs 2000 2137150 = 20 := by
    rw [completedEpochs_eq_iff, epochOffset_eq, epochOffset_eq]; norm_num
  have hLogNat : Real.log 2137150 < 15 := by
    have he : (8 / 3 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpow : (2137150 : ℝ) < Real.exp 15 := by
      calc (2137150 : ℝ) < (8 / 3 : ℝ) ^ 15 := by norm_num
        _ < (Real.exp 1) ^ 15 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
    simpa using Real.log_lt_log (by norm_num) hpow
  have hLogb2 : (21 : ℝ) < Real.logb 2 2137150 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  set rPol := decentralizedPolicyReward Y 0 1 200 1 hK hM hS0
  have hChooseEq : ∀ ℓ : ℕ, 1 ≤ ℓ →
      chooseOptimalConfig (N := 1) (policyEmpiricalMean Y 0 1 200 0 ℓ ()) hK = natLogOptConfig := by
    intro ℓ hℓ
    refine eq_kStar_of_unique_optimal_le_delta_min (δ := 1 / 20) hK hkStar hUnique
      (isOptimalConfig_chooseOptimalConfig (N := 1) _ hK) hμ.eq_zero_of_ge
      (fun m n hn ↦ by
        rw [policyEmpiricalMean_def]
        split_ifs with hc
        · omega
        · rfl)
      (fun k hk hnot ↦ (systemReward_natLogMeanReward_of_ne hk (fun h ↦ hnot (h ▸ hkStar))).le)
      (by rw [hRewStar]; norm_num) (by norm_num) (by rw [hΔ]) (fun m n hn1 hnMin ↦ ?_)
    have hn1_eq : n = 1 := by omega
    subst hn1_eq
    have hnCond : 1 ≤ 1 ∧ 1 ≤ min 1 1 := ⟨le_rfl, le_rfl⟩
    rw [policyEmpiricalMean_def]
    split_ifs
    dsimp only [Y, natLogRewardProcess]
    have hEmp : empiricalMeanReward (fun _ _ ↦ natLogMeanReward m 1) (ℓ * 200) () =
        natLogMeanReward m 1 := by
      rw [empiricalMeanReward_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    rw [hEmp, sub_self, abs_zero]; norm_num
  let blkCh : Fin (activeEstBlocks 1 10 1).length → Fin 10 :=
    fun q ↦ ((activeEstBlocks 1 10 1)[q.1]).2.2
  have hBlkCh_surj : Function.Surjective blkCh := by
    intro ch
    let idx := userEstBlockIdx (K := 1) (M := 10) (N := 1) 0 ch ⟨0, by decide⟩
    obtain ⟨g, _, hGet, _⟩ := userEstBlockIdx_spec (K := 1) (M := 10) (N := 1) 0 ch ⟨0, by decide⟩
    exact ⟨idx, by dsimp only [blkCh]; rw [hGet]⟩
  have hBlkCh_bij : Function.Bijective blkCh :=
    (Fintype.bijective_iff_surjective_and_card blkCh).mpr
      ⟨hBlkCh_surj, by simp [hEstLen]⟩
  have hEpochReg : ∀ mEp ∈ Finset.range 20,
      stochasticIntervalRegret P natLogMeanReward natLogOptConfig
        (Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 (mEp + 1))) rPol = 1800 := by
    intro mEp _
    have hSplit : Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 (mEp + 1)) =
        Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 mEp + 2000) ∪
          Finset.Ico (epochOffset 2000 mEp + 2000) (epochOffset 2000 (mEp + 1)) := by
      have hpos : 0 < 2 ^ (mEp + 1) := Nat.two_pow_pos (mEp + 1)
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (by rw [epochOffset_succ]; omega)]
    have hDisj : Disjoint (Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 mEp + 2000))
        (Finset.Ico (epochOffset 2000 mEp + 2000) (epochOffset 2000 (mEp + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hSplit, stochasticIntervalRegret_union P _ _ hDisj]
    have hAlloc0 : stochasticIntervalRegret P natLogMeanReward natLogOptConfig
        (Finset.Ico (epochOffset 2000 mEp + 2000) (epochOffset 2000 (mEp + 1))) rPol = 0 := by
      rw [stochasticIntervalRegret_eq_sum_sub, hRewStar]
      refine Finset.sum_eq_zero (fun t ht ↦ ?_)
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      rw [epochOffset_succ] at ht2
      set v := t - epochOffset 2000 mEp
      have hm_eq : completedEpochs (activeEstSlots 1 10 1 200) (t - 0) = mEp := by
        rw [hEstSlots, Nat.sub_zero, show t = epochOffset 2000 mEp + v by omega]
        exact completedEpochs_offset_add (by omega)
      have hAct0 : decentralizedPolicyAction Y 0 1 200 1 hK hM hS0 t () 0 = 0 := by
        rw [decentralizedPolicyAction_def]
        dsimp only
        split_ifs with hv_lt
        · rw [hm_eq, hEstSlots, Nat.sub_zero] at hv_lt; omega
        · have hCh : chooseOptimalConfig (N := 1)
              (policyEmpiricalMean Y 0 1 200 0
                (completedEpochs (activeEstSlots 1 10 1 200) (t - 0) + 1) ()) hK =
              natLogOptConfig := by
            rw [hm_eq]; exact hChooseEq (mEp + 1) (Nat.succ_pos mEp)
          refine fin1_apply_zero_of_channelOccupancy_eq ?_
          rw [channelOccupancy_roundRobinProfile, channelOccupancy_orderedActionProfile,
            hCh, natLogOptConfig_def]
          simp
      have hR1 : rPol t 0 () = 1 := by
        dsimp only [rPol]
        rw [decentralizedPolicyReward_def]
        dsimp only
        rw [channelOccupancy_fin1_apply, hAct0]
        simp [Y, natLogRewardProcess_def, natLogMeanReward_def]
      simp [P, hR1]
    have hEst1800 : stochasticIntervalRegret P natLogMeanReward natLogOptConfig
        (Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 mEp + 2000)) rPol = 1800 := by
      have hBlocks : Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 mEp + 2000) =
          (Finset.univ : Finset (Fin (activeEstBlocks 1 10 1).length)).biUnion (fun q ↦
            Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
              (epochOffset 2000 mEp + (q.1 + 1) * 200)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨⟨(t - epochOffset 2000 mEp) / 200, by rw [hEstLen]; omega⟩, ?_⟩
          dsimp only
          have := Nat.div_add_mod (t - epochOffset 2000 mEp) 200
          have := Nat.mod_lt (t - epochOffset 2000 mEp) (by decide : 0 < 200)
          omega
        · rintro ⟨q, h1, h2⟩; have hq : q.1 < 10 := q.2.trans_eq hEstLen; omega
      let univB : Finset (Fin (activeEstBlocks 1 10 1).length) := Finset.univ
      have hDisjB : (univB : Set (Fin (activeEstBlocks 1 10 1).length)).PairwiseDisjoint
          (fun q ↦ Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
            (epochOffset 2000 mEp + (q.1 + 1) * 200)) := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have : (q₁.1 + 1) * 200 ≤ q₂.1 * 200 := Nat.mul_le_mul_right 200 (Nat.succ_le_of_lt h)
          omega
        · have : (q₂.1 + 1) * 200 ≤ q₁.1 * 200 := Nat.mul_le_mul_right 200 (Nat.succ_le_of_lt h)
          omega
      rw [hBlocks, stochasticIntervalRegret_biUnion P _ _ _ _ hDisjB]
      have hQTerm : ∀ q : Fin (activeEstBlocks 1 10 1).length,
          stochasticIntervalRegret P natLogMeanReward natLogOptConfig
            (Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
              (epochOffset 2000 mEp + (q.1 + 1) * 200)) rPol =
            if blkCh q = 0 then 0 else 200 := by
        intro q
        rw [stochasticIntervalRegret_eq_sum_sub, hRewStar]
        have hCard200 : (Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
            (epochOffset 2000 mEp + (q.1 + 1) * 200)).card = 200 := by simp; omega
        have hConst : ∀ t ∈ Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
            (epochOffset 2000 mEp + (q.1 + 1) * 200),
            (1 : ℝ) - (∑ j : Fin 1, ∫ ω, rPol t j ω ∂P) = if blkCh q = 0 then 0 else 1 := by
          intro t ht
          rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
          set v := t - epochOffset 2000 mEp
          have hv2000 : v < 2000 := by have hq : q.1 < 10 := q.2.trans_eq hEstLen; omega
          have hm_eq : completedEpochs (activeEstSlots 1 10 1 200) (t - 0) = mEp := by
            rw [hEstSlots, Nat.sub_zero, show t = epochOffset 2000 mEp + v by omega]
            exact completedEpochs_offset_add (lt_of_lt_of_le hv2000 (Nat.le_add_right _ _))
          have hv_div : (t - 0 - epochOffset (activeEstSlots 1 10 1 200)
              (completedEpochs (activeEstSlots 1 10 1 200) (t - 0))) / 200 = q.1 := by
            rw [hm_eq, hEstSlots, Nat.sub_zero]
            have : q.1 * 200 ≤ v := by omega
            have : v < (q.1 + 1) * 200 := by omega
            omega
          have hActQ : decentralizedPolicyAction Y 0 1 200 1 hK hM hS0 t () 0 = blkCh q := by
            rw [decentralizedPolicyAction_def]
            dsimp only
            split_ifs with hv_lt
            · have hBlkEq : (activeEstBlocks 1 10 1)[(t - 0 -
                  epochOffset (activeEstSlots 1 10 1 200)
                    (completedEpochs (activeEstSlots 1 10 1 200) (t - 0))) / 200]'(
                    (Nat.div_lt_iff_lt_mul hS0).mpr (by
                      simpa [activeEstSlots_def] using hv_lt)) =
                  (activeEstBlocks 1 10 1)[q.1] := by
                congr 1
              let blk := (activeEstBlocks 1 10 1)[q.1]
              have hn0 : blk.1.1 = 0 := by have := blk.1.2; omega
              have h0_eq : (0 : Fin 1) =
                  estimationGroupUser 1 (blk.1.1 + 1) (Nat.succ_pos _)
                    ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right 1 1))
                    blk.2.1 ⟨0, Nat.succ_pos _⟩ :=
                Subsingleton.elim _ _
              have hProf : ∀ (b : Σ i : Fin (min 1 1),
                  Fin (estimationGroupCount 1 (i.1 + 1)) × Fin 10),
                  b = blk →
                  estimationGroupActionProfile hM (Nat.succ_pos _)
                    ((Nat.succ_le_of_lt b.1.2).trans (Nat.min_le_right 1 1)) b.2.1 b.2.2 0 =
                  blk.2.2 := by
                rintro _ rfl
                rw [h0_eq, estimationGroupActionProfile_estimationGroupUser]
              exact hProf _ hBlkEq
            · exfalso
              rw [hm_eq, hEstSlots, Nat.sub_zero] at hv_lt
              exact hv_lt hv2000
          have hR_val : rPol t 0 () = if blkCh q = 0 then 1 else 0 := by
            dsimp only [rPol]
            rw [decentralizedPolicyReward_def]
            dsimp only
            rw [channelOccupancy_fin1_apply, hActQ]
            simp only [Y, natLogRewardProcess_def, natLogMeanReward_def, le_rfl, and_true]
          simp only [Fin.sum_univ_one, P, integral_dirac, hR_val]
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, hCard200, nsmul_eq_mul]
        split_ifs <;> norm_num
      calc ∑ q : Fin (activeEstBlocks 1 10 1).length,
            stochasticIntervalRegret P natLogMeanReward natLogOptConfig
              (Finset.Ico (epochOffset 2000 mEp + q.1 * 200)
                (epochOffset 2000 mEp + (q.1 + 1) * 200)) rPol
          = ∑ q : Fin (activeEstBlocks 1 10 1).length, (if blkCh q = 0 then (0 : ℝ) else 200) :=
            Finset.sum_congr rfl (fun q _ ↦ hQTerm q)
        _ = ∑ ch : Fin 10, (if ch = 0 then (0 : ℝ) else 200) :=
            Equiv.sum_comp (Equiv.ofBijective blkCh hBlkCh_bij)
              (fun ch : Fin 10 ↦ if ch = 0 then (0 : ℝ) else 200)
        _ = 1800 := by norm_num [Fin.sum_univ_succ]
    rw [hEst1800, hAlloc0, add_zero]
  have hReg36000 : stochasticExpectedRegret P natLogMeanReward natLogOptConfig 2137150 rPol =
      36000 := by
    have hRange : Finset.range 2137150 =
        (Finset.range 20).biUnion (fun mEp ↦
          Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 (mEp + 1))) := by
      ext t; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
      have hOff20 : epochOffset 2000 20 = 2137150 := by rw [epochOffset_eq]; norm_num
      constructor
      · intro ht
        refine ⟨completedEpochs 2000 t, ?_, epochOffset_completedEpochs_le 2000 t,
          lt_epochOffset_completedEpochs_succ 2000 t⟩
        by_contra hge
        have := (epochOffset_mono 2000 (Nat.le_of_not_lt hge)).trans
          (epochOffset_completedEpochs_le 2000 t)
        omega
      · rintro ⟨mEp, hmEp, _, ht2⟩
        have hle20 : epochOffset 2000 (mEp + 1) ≤ epochOffset 2000 20 :=
          epochOffset_mono 2000 (by omega)
        omega
    have hDisjEp : ((Finset.range 20 : Set ℕ)).PairwiseDisjoint
        (fun mEp ↦ Finset.Ico (epochOffset 2000 mEp) (epochOffset 2000 (mEp + 1))) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2
      rcases lt_or_gt_of_ne hne with h | h
      · have : epochOffset 2000 (m₁ + 1) ≤ epochOffset 2000 m₂ :=
          epochOffset_mono 2000 (by omega)
        omega
      · have : epochOffset 2000 (m₂ + 1) ≤ epochOffset 2000 m₁ :=
          epochOffset_mono 2000 (by omega)
        omega
    have hStochEq : stochasticExpectedRegret P natLogMeanReward natLogOptConfig 2137150 rPol =
        stochasticIntervalRegret P natLogMeanReward natLogOptConfig
          (Finset.range 2137150) rPol := by
      rw [stochasticExpectedRegret_def, stochasticIntervalRegret_def, Finset.card_range]
    rw [hStochEq, hRange, stochasticIntervalRegret_biUnion P _ _ _ _ hDisjEp,
      Finset.sum_congr rfl hEpochReg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hBoundNatLt : staticTotalRegretBound 1 10 1 (1 / 20) 2137150 < 36000 := by
    rw [staticTotalRegretBound_def]
    push_cast
    have h20div : 20 / (Real.exp 1 - 2) < (28 : ℝ) := by
      have hexp := Real.exp_one_gt_d9
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hSimp : (1 : ℝ) ^ 2 * 10 * 1 / (2 * (1 / 20 : ℝ) ^ 2) * Real.log 2137150 +
        2 * (1 : ℝ) ^ 2 * 10 * 1 / (Real.exp 1 - 2) =
        2000 * Real.log 2137150 + 20 / (Real.exp 1 - 2) := by ring
    rw [hSimp]; linarith
  have hBoundLog2Ge : (36000 : ℝ) ≤ staticTotalRegretBoundLog2 1 10 1 (1 / 20) 2137150 := by
    rw [staticTotalRegretBoundLog2_def]
    push_cast
    have hexp_pos : 0 < 2 * (1 : ℝ) ^ 2 * 10 * 1 / (Real.exp 1 - 2) := by
      have := Real.exp_one_gt_two; positivity
    have hCoef : (1 : ℝ) ^ 2 * 10 * 1 / (2 * (1 / 20 : ℝ) ^ 2) = 2000 := by norm_num
    rw [hCoef]; linarith
  refine ⟨Y, hμ, hkStar, hUnique,
    fun k hk hnot ↦ (systemReward_natLogMeanReward_of_ne hk (fun h ↦ hnot (h ▸ hkStar))).le,
    hIndep, hMeas, hBdd, hMean,
    hΔ, by rw [hΔ, hT0], by rwa [hEstSlots], by linarith, by linarith, hReg36000, ?_, ?_⟩
  · rwa [hΔ, hReg36000]
  · rwa [hΔ, hReg36000]

end Papers.arxiv_2101_04388
