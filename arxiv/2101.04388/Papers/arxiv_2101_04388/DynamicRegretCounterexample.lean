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

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_04388.BroadcastPolicy
public import Papers.arxiv_2101_04388.DynamicRegret
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic

/-!
# Genuine Single-Departure Algorithm 4 Counterexample to Unscaled Theorem 2 Display (Section V)

This module constructs a standing-assumption-compliant $2$-channel, capacity-$1$ multi-user bandit
counterexample with a **single** user departure ($\kappa_T = 1$, $|\mathcal{E}_1| = 1 \le 1$)
showing that the unscaled Theorem 2 display (`dynamicRegretBoundDisplay`, which omits the factor
$\tau$ present in `ref.tex`, lines 230 and 245) is strictly smaller than the expected system regret
actually incurred by the epoch-broadcast execution of Algorithm 4 (`epochBroadcastDynamicReward`),
whereas `dynamicRegretBoundWithTau` holds.

## Main declarations

* `Papers.«arxiv-2101.04388».dynCounterexampleMean` and
  `Papers.«arxiv-2101.04388».dynCounterexampleProcess`:
  $2$-channel, capacity-$1$ mean reward table and $[0, 1]$-valued bandit reward process.
* `Papers.«arxiv-2101.04388».theorem2_display_missing_tau_counterexample`:
  standing-assumption-compliant $2$-channel, capacity-$1$ bandit counterexample with a single user
  departure ($\kappa_T = 1$, $|\mathcal{E}_1| = 1$) where `epochBroadcastDynamicReward` incurs
  expected regret $\ge 33554432 > \mathrm{dynamicRegretBoundDisplay}$ ($< 31705120$) at
  $\tau = T = 134480000$, while bounded above by `dynamicRegretBoundWithTau`.

## Source correspondence

* Section III (`ref.tex`, lines 104 and 114) and Section V (`ref.tex`, `\label{sec:dynm}`,
  Algorithm 4 and Theorem 2 display line 218 vs. proof lines 227–245).

## Formalization notes

* In Section V (`ref.tex`, line 218 vs. lines 230 and 245), the Theorem 2 display omits the
  super-epoch base duration factor $\tau$ derived in lines 230 and 245. Under Algorithm 4 with
  epoch-start $K$-broadcasts and a single user departure ($\kappa_T = 1$),
  `theorem2_display_missing_tau_counterexample` proves that `dynamicRegretBoundDisplay` is strictly
  smaller than the incurred Algorithm 4 regret, whereas `dynamicRegretBoundWithTau` holds.
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-! ### Genuine Single-Departure Algorithm 4 Counterexample to `dynamicRegretBoundDisplay` -/

/-- Two-channel, capacity-$1$ mean reward table with $\mu(0, 1) = 1$ and $\mu(m, n) = 0$
otherwise. -/
noncomputable def dynCounterexampleMean (m : Fin 2) (n : ℕ) : ℝ :=
  if m = 0 ∧ n ≤ 1 then 1 else 0

lemma dynCounterexampleMean_def (m : Fin 2) (n : ℕ) :
    dynCounterexampleMean m n = if m = 0 ∧ n ≤ 1 then 1 else 0 := by rfl

lemma isChannelMeanReward_dynCounterexampleMean :
    IsChannelMeanReward 1 dynCounterexampleMean := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun m n ↦ ?_, fun m n₁ n₂ _ hle ↦ ?_, fun m n hn ↦ ?_⟩
  · rw [dynCounterexampleMean_def]; split_ifs <;> norm_num
  · rw [dynCounterexampleMean_def, dynCounterexampleMean_def]
    split_ifs with h1 h2
    · norm_num
    · exact False.elim (h2 ⟨h1.1, hle.trans h1.2⟩)
    · norm_num
    · norm_num
  · rw [dynCounterexampleMean_def]
    exact ite_eq_right_iff.mpr (fun _ ↦ False.elim (by omega))

/-- Deterministic $[0, 1]$-valued bandit reward environment realizing `dynCounterexampleMean` on
`(Unit, Measure.dirac ())`. -/
noncomputable def dynCounterexampleProcess
    (_t : ℕ) (_j : Fin (2 * 1)) (m : Fin 2) (n : ℕ) (_ω : Unit) : ℝ :=
  dynCounterexampleMean m n

lemma dynCounterexampleProcess_def (t : ℕ) (j : Fin (2 * 1)) (m : Fin 2) (n : ℕ) (ω : Unit) :
    dynCounterexampleProcess t j m n ω = dynCounterexampleMean m n := by rfl

private lemma activeEstSlots_two_two_one_eight : activeEstSlots 2 2 1 8 = 32 := by
  have hLen : (activeEstBlocks 2 2 1).length = 4 :=
    le_antisymm (by simpa using activeEstBlocks_length_le 2 2 1)
      (by simpa using @mul_le_activeEstBlocks_length 2 2 1 (by decide) (by decide))
  rw [activeEstSlots_def, hLen]

private lemma card_mod_two_Ico (a n : ℕ) (r : Fin 2) :
    ((Finset.Ico a (a + 2 * n)).filter (fun t ↦ (t - a) % 2 = r.1)).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hSplit : Finset.Ico a (a + 2 * (n + 1)) =
        Finset.Ico a (a + 2 * n) ∪ {a + 2 * n, a + 2 * n + 1} := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hDisj : Disjoint (Finset.Ico a (a + 2 * n)) ({a + 2 * n, a + 2 * n + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      omega
    rw [hSplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDisj), ih]
    fin_cases r
    · have hPair : (({a + 2 * n, a + 2 * n + 1} : Finset ℕ).filter (fun t ↦ (t - a) % 2 = 0)) =
          {a + 2 * n} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hmod⟩
          · rfl
          · exfalso; omega
        · rintro rfl
          exact ⟨Or.inl rfl, by omega⟩
      simp [hPair]
    · have hPair : (({a + 2 * n, a + 2 * n + 1} : Finset ℕ).filter (fun t ↦ (t - a) % 2 = 1)) =
          {a + 2 * n + 1} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hmod⟩
          · exfalso; omega
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, by omega⟩
      simp [hPair]

/-- **Genuine Algorithm 4 counterexample** to the unscaled Theorem 2 display formula
(`dynamicRegretBoundDisplay`, which omits the factor $\tau$ on the user-change term in `ref.tex`,
line 218): on `dynCounterexampleMean` ($M = 2$, $N = 1$, $\Delta = 1 / 4$, $S_0 = T_0 = 8$,
$T_x = 1$, $\tau = T = 134480000$) with a **single** user departure $K_t : 2 \to 1$ right after the
epoch-$26$ broadcast at slot $67109662$ (so exact user-change count $\kappa_T = 1$ and
$|\mathcal{E}_1| = 1 \le 1$), `epochBroadcastDynamicReward` incurs expected system regret
$\ge 2^{25} = 33554432 > \mathrm{dynamicRegretBoundDisplay}$ ($< 31705120$), while bounded above by
`dynamicRegretBoundWithTau` (`ref.tex`, line 245). -/
theorem theorem2_display_missing_tau_counterexample :
    ∃ (K_seq : ℕ → ℕ) (hK_le : ∀ t, K_seq t ≤ 2 * 1)
      (kStar_seq : ℕ → Fin 2 → ℕ) (Er : Finset ℕ),
      let P : Measure Unit := Measure.dirac ()
      let μ := dynCounterexampleMean
      let Y := dynCounterexampleProcess
      let hM : 2 ≤ 2 := by decide
      let hS0 : 1 ≤ 8 := by decide
      let rPol := epochBroadcastDynamicReward Y K_seq hK_le 134480000 8 1 hM hS0
      let Δ : ℝ := rewardGapDelta 2 1 1 0
      IsChannelMeanReward 1 μ ∧
      (∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t)) ∧
      ProbabilityTheory.iIndepFun
        (fun t ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y t j m (n.1 + 1) ω) P ∧
      (∀ t j m n, AEMeasurable (Y t j m n) P) ∧
      (∀ t j m n ω, Y t j m n ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t j m n, 1 ≤ n → ∫ ω, Y t j m n ω ∂P = μ m n) ∧
      ((Finset.range 134480000).filter (fun t ↦ K_seq (t + 1) ≠ K_seq t)).card = 1 ∧
      Er ⊆ Finset.Icc 1 1 ∧
      (Er.card : ℝ) ≤ 1 ∧
      Δ = 1 / 4 ∧
      estimationSampleSize Δ = 8 ∧
      superEpochEstimationBound 2 1 134480000 Δ < 134480000 ∧
      (cumulativeSuperEpochTime 134480000 1 ≤ 134480000 ∧
        134480000 ≤ cumulativeSuperEpochTime 134480000 2) ∧
      (33554432 : ℝ) ≤ dynamicStochasticExpectedRegret P μ K_seq kStar_seq 134480000 rPol ∧
      dynamicRegretBoundDisplay 2 1 134480000 Δ 134480000 1 <
        dynamicStochasticExpectedRegret P μ K_seq kStar_seq 134480000 rPol ∧
      dynamicStochasticExpectedRegret P μ K_seq kStar_seq 134480000 rPol ≤
        dynamicRegretBoundWithTau 2 1 134480000 Δ 134480000 1 := by
  let K_seq : ℕ → ℕ := fun t ↦ if t ≤ 67109662 then 2 else 1
  have hK_le : ∀ t, K_seq t ≤ 2 * 1 := fun t ↦ by dsimp [K_seq]; split_ifs <;> omega
  let kOpt2 : Fin 2 → ℕ := ![1, 1]
  let kOpt1 : Fin 2 → ℕ := ![1, 0]
  let kStar_seq : ℕ → Fin 2 → ℕ := fun t ↦ if t ≤ 67109662 then kOpt2 else kOpt1
  let P : Measure Unit := Measure.dirac ()
  let μ := dynCounterexampleMean
  let Y := dynCounterexampleProcess
  have hM : 2 ≤ 2 := by decide
  have hS0 : 1 ≤ 8 := by decide
  let rPol := epochBroadcastDynamicReward Y K_seq hK_le 134480000 8 1 hM hS0
  have hμ := isChannelMeanReward_dynCounterexampleMean
  have hRewOpt2 : systemReward μ kOpt2 = 1 := by
    simp [systemReward_def, Fin.sum_univ_two, kOpt2, μ, dynCounterexampleMean_def]
  have hRewOpt1 : systemReward μ kOpt1 = 1 := by
    simp [systemReward_def, Fin.sum_univ_two, kOpt1, μ, dynCounterexampleMean_def]
  have hRewStar : ∀ t, systemReward μ (kStar_seq t) = 1 := by
    intro t; dsimp [kStar_seq]; split_ifs; exacts [hRewOpt2, hRewOpt1]
  have hFeasBound : ∀ {k : Fin 2 → ℕ}, systemReward μ k ≤ 1 := by
    intro k
    rw [systemReward_def, Fin.sum_univ_two]
    have h0 : (k 0 : ℝ) * μ 0 (k 0) ≤ 1 := by
      dsimp [μ]; rw [dynCounterexampleMean_def]
      rcases Nat.lt_trichotomy (k 0) 1 with hlt | heq | hgt
      · have hk0 : k 0 = 0 := by omega
        simp [hk0]
      · simp [heq]
      · have hnot : ¬k 0 ≤ 1 := by omega
        simp [hnot]
    have h1 : (k 1 : ℝ) * μ 1 (k 1) = 0 := by
      dsimp [μ]; rw [dynCounterexampleMean_def]; simp
    linarith
  have hkOpt2 : IsOptimalConfig 2 μ kOpt2 := by
    rw [isOptimalConfig_iff, hRewOpt2]
    exact ⟨by rw [isFeasibleConfig_iff]; decide, fun k _ ↦ hFeasBound⟩
  have hkOpt1 : IsOptimalConfig 1 μ kOpt1 := by
    rw [isOptimalConfig_iff, hRewOpt1]
    exact ⟨by rw [isFeasibleConfig_iff]; decide, fun k _ ↦ hFeasBound⟩
  have hkStar : ∀ t, IsOptimalConfig (K_seq t) μ (kStar_seq t) := by
    intro t; dsimp [K_seq, kStar_seq]; split_ifs; exacts [hkOpt2, hkOpt1]
  have hUnique2 : ∀ k : Fin 2 → ℕ, IsOptimalConfig 2 μ k → k = kOpt2 := by
    intro k hk
    have hSum : k 0 + k 1 = 2 := by
      simpa [isFeasibleConfig_iff, Fin.sum_univ_two] using hk.isFeasibleConfig
    have hRewEq : systemReward μ k = 1 := hk.systemReward_eq hkOpt2 |>.trans hRewOpt2
    rw [systemReward_def, Fin.sum_univ_two] at hRewEq
    have h1 : (k 1 : ℝ) * μ 1 (k 1) = 0 := by
      dsimp [μ]; rw [dynCounterexampleMean_def]; simp
    have hk0_eq1 : k 0 = 1 := by
      by_contra hne
      have h00 : (k 0 : ℝ) * μ 0 (k 0) = 0 := by
        dsimp [μ]; rw [dynCounterexampleMean_def]
        rcases Nat.lt_trichotomy (k 0) 1 with hlt | heq | hgt
        · have hk0 : k 0 = 0 := by omega
          simp [hk0]
        · exact False.elim (hne heq)
        · have hnot : ¬k 0 ≤ 1 := by omega
          simp [hnot]
      linarith
    ext m; fin_cases m <;> simp [kOpt2] <;> omega
  have hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y t j m (n.1 + 1) ω) P := by
    let c : Fin (2 * 1) → Fin 2 → Fin 1 → ℝ := fun _ m n ↦ μ m (n.1 + 1)
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hAll : ∀ s ∈ S, c ∈ sets s
    · have hU : ∀ s ∈ S,
          (fun ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s =
            Set.univ :=
        fun s hs ↦ Set.eq_univ_of_forall (fun _ ↦ hAll s hs)
      have hInter : (⋂ s ∈ S,
          (fun ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s) =
          Set.univ :=
        Set.eq_univ_of_forall (fun _ ↦ Set.mem_iInter₂.mpr fun s hs ↦ by rw [hU s hs]; trivial)
      rw [hInter, show P Set.univ = 1 by simp [P]]
      exact (Finset.prod_eq_one (fun s hs ↦ by rw [hU s hs]; simp [P])).symm
    · push Not at hAll
      rcases hAll with ⟨s₀, hs₀, hnot⟩
      have hE : (fun ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y s₀ j m (n.1 + 1) ω) ⁻¹'
          sets s₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ ↦ hnot)
      have hInter : (⋂ s ∈ S,
          (fun ω (j : Fin (2 * 1)) (m : Fin 2) (n : Fin 1) ↦ Y s j m (n.1 + 1) ω) ⁻¹' sets s) =
          ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun ω hω ↦ by
          have hm := Set.mem_iInter₂.mp hω s₀ hs₀; rwa [hE] at hm)
      rw [hInter, measure_empty]
      exact (Finset.prod_eq_zero hs₀ (by rw [hE, measure_empty])).symm
  have hMeas : ∀ t j m n, AEMeasurable (Y t j m n) P := fun _ _ _ _ ↦ aemeasurable_const
  have hBdd : ∀ t j m n ω, Y t j m n ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ m n _ ↦ ⟨hμ.nonneg m n, hμ.le_one m n⟩
  have hMean : ∀ t j m n, 1 ≤ n → ∫ ω, Y t j m n ω ∂P = μ m n :=
    fun _ _ _ _ _ ↦ by dsimp [Y, dynCounterexampleProcess, P]; rw [integral_dirac]
  have hChgCard : ((Finset.range 134480000).filter (fun t ↦ K_seq (t + 1) ≠ K_seq t)).card = 1 := by
    have hSet : (Finset.range 134480000).filter (fun t ↦ K_seq (t + 1) ≠ K_seq t) = {67109662} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, K_seq]
      constructor
      · rintro ⟨_, hne⟩
        by_cases h1 : t ≤ 67109662
        · by_cases h2 : t + 1 ≤ 67109662
          · simp [h1, h2] at hne
          · omega
        · have h2 : ¬(t + 1 ≤ 67109662) := by omega
          simp [h1, h2] at hne
      · rintro rfl
        norm_num
    rw [hSet, Finset.card_singleton]
  have hΔ : rewardGapDelta 2 1 1 0 = 1 / 4 := by rw [rewardGapDelta_def]; norm_num
  have hT0 : estimationSampleSize (1 / 4) = 8 := by rw [estimationSampleSize_def]; norm_num
  have hEst32 : activeEstSlots 2 2 1 8 = 32 := activeEstSlots_two_two_one_eight
  have hOff25_ep : epochOffset 32 25 = 67109662 := by rw [epochOffset_eq]; norm_num
  have hOff25 : broadcastEpochOffset K_seq 2 1 8 0 25 = 67109662 := by
    have hEq := broadcastEpochOffset_eq_epochOffset_of_const (K_seq := K_seq) (K := 2)
      (M := 2) (N := 1) (S0 := 8) (t₀ := 0) 25 (fun t _ ht ↦ by
        rw [hEst32, zero_add, hOff25_ep] at ht
        dsimp [K_seq]; exact ite_eq_left_iff.mpr (fun _ ↦ False.elim (by omega)))
    rwa [hEst32, hOff25_ep] at hEq
  have hKb67 : K_seq (0 + 67109662) = 2 := rfl
  have hKb25 : K_seq (0 + broadcastEpochOffset K_seq 2 1 8 0 25) = 2 := by
    rw [hOff25]; exact hKb67
  have hOff26 : broadcastEpochOffset K_seq 2 1 8 0 26 = 134218558 := by
    rw [broadcastEpochOffset_succ, hKb25, hOff25, hEst32]; norm_num
  -- Extract the user index assigned channel `1` in `orderedActionProfile kOpt2` without unfolding:
  have hkOpt2Sum : ∑ m : Fin 2, kOpt2 m = 2 := hkOpt2.isFeasibleConfig.sum_eq
  let aOpt2 : Fin 2 → Fin 2 := orderedActionProfile kOpt2 hkOpt2Sum
  have hOcc1 : channelOccupancy aOpt2 1 = 1 := by
    rw [channelOccupancy_orderedActionProfile]; rfl
  have hExIdx : ∃ idx₁ : Fin 2, aOpt2 idx₁ = 1 := by
    by_contra hNone
    push Not at hNone
    have hZero : channelOccupancy aOpt2 1 = 0 := by
      rw [channelOccupancy_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      exact hNone x
    omega
  rcases hExIdx with ⟨idx₁, hIdx1⟩
  let badSlots : Finset ℕ :=
    (Finset.Ico 67109694 (67109694 + 2 * 33554432)).filter (fun t ↦ (t - 67109694) % 2 = idx₁.1)
  have hBadSub : badSlots ⊆ Finset.range 134480000 := by
    intro t ht
    have hIco := (Finset.mem_filter.mp ht).1
    rw [Finset.mem_Ico] at hIco
    exact Finset.mem_range.mpr (by omega)
  have hBadCard : badSlots.card = 33554432 := card_mod_two_Ico 67109694 33554432 idx₁
  have hPerSlotNonneg : ∀ t ∈ Finset.range 134480000,
      0 ≤ systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P := by
    intro t _
    rw [hRewStar t, sub_nonneg]
    let a_t := epochBroadcastDynamicAction Y K_seq hK_le 134480000 8 1 hM hS0 t ()
    have hSumInt : (∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P) =
        ∑ j : Fin (K_seq t), μ (a_t j) (channelOccupancy a_t (a_t j)) := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp only [rPol, epochBroadcastDynamicReward_def, P, integral_dirac, Y,
        dynCounterexampleProcess_def, μ, a_t]
    rw [hSumInt, sum_user_mean_reward_eq_systemReward]
    exact hFeasBound
  have hPerSlotBad : ∀ t ∈ badSlots,
      systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P = 1 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htIco, hMod⟩
    rcases Finset.mem_Ico.mp htIco with ⟨ht_lo, ht_hi⟩
    have ht_gt : ¬(t ≤ 67109662) := by omega
    have hKt1 : K_seq t = 1 := by
      dsimp [K_seq]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (ht_gt h))
    have hCompSup : completedSuperEpochs 134480000 t = 0 := by
      have hMem1 : t ∈ superEpochSlotsSet 134480000 1 := by
        rw [superEpochSlotsSet_def, superEpochOffsetNat_zero, superEpochOffsetNat_one,
          Finset.mem_Ico]
        exact ⟨Nat.zero_le t, by omega⟩
      exact completedSuperEpochs_eq_of_mem_superEpochSlotsSet (by decide) (by decide) hMem1
    have hCompEp : completedBroadcastEpochs K_seq 2 1 8 0 t = 25 := by
      rw [completedBroadcastEpochs_eq_iff, hOff25, hOff26]
      omega
    have hChoose2 : ∀ jB : Fin 2,
        chooseOptimalConfig (N := 1)
          (broadcastEmpiricalMean Y K_seq 0 8 2 (by decide) jB 26 ()) (by decide : 2 ≤ 2 * 1) =
          kOpt2 := by
      intro jB
      refine eq_kStar_of_unique_optimal_le_delta_min (J2 := 0) (δ := 1 / 4)
        (by decide : 2 ≤ 2 * 1) hkOpt2 hUnique2
        (isOptimalConfig_chooseOptimalConfig (N := 1) _ (by decide))
        hμ.eq_zero_of_ge
        (fun ch n hn ↦ by
          rw [broadcastEmpiricalMean_def]
          exact dite_eq_right_iff.mpr (fun _ ↦ False.elim (by omega)))
        (fun k hk hnot ↦ by
          have hne : k ≠ kOpt2 := fun h ↦ hnot (h ▸ hkOpt2)
          have hSum : k 0 + k 1 = 2 := by simpa [isFeasibleConfig_iff, Fin.sum_univ_two] using hk
          have hk0_ne1 : k 0 ≠ 1 := by
            intro h1; apply hne; ext m; fin_cases m <;> simp [kOpt2] <;> omega
          rw [systemReward_def, Fin.sum_univ_two]
          have h1 : (k 1 : ℝ) * μ 1 (k 1) = 0 := by
            dsimp [μ]; rw [dynCounterexampleMean_def]; simp
          have h0 : (k 0 : ℝ) * μ 0 (k 0) = 0 := by
            dsimp [μ]; rw [dynCounterexampleMean_def]
            rcases Nat.lt_trichotomy (k 0) 1 with hlt | heq | hgt
            · have hk0 : k 0 = 0 := by omega
              simp [hk0]
            · exact False.elim (hk0_ne1 heq)
            · have hnot1 : ¬k 0 ≤ 1 := by omega
              simp [hnot1]
          linarith)
        (by rw [hRewOpt2]; norm_num) (by norm_num) (by rw [hRewOpt2, hΔ]) (fun ch n hn1 hnMin ↦ ?_)
      have hn1_eq : n = 1 := by omega
      subst hn1_eq
      have hnCond : 1 ≤ 1 ∧ 1 ≤ min 1 2 := ⟨le_rfl, by decide⟩
      rw [broadcastEmpiricalMean_def]
      simp only [hnCond]
      dsimp only [Y, dynCounterexampleProcess]
      have hEmp : empiricalMeanReward (fun _ _ ↦ dynCounterexampleMean ch 1) (26 * 8) () =
          dynCounterexampleMean ch 1 := by
        rw [empiricalMeanReward_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)]
      rw [hEmp]; dsimp [μ]; rw [sub_self, abs_zero]; norm_num
    have hAct1 : ∀ j : Fin (K_seq t),
        epochBroadcastDynamicAction Y K_seq hK_le 134480000 8 1 hM hS0 t () j = 1 := by
      intro j
      have hj0 : j.1 = 0 := by have := j.2; omega
      rw [epochBroadcastDynamicAction_def]
      have hGen : ∀ (s mEp : ℕ), s = 0 → mEp = 25 →
          (let u := t - s
           let off := broadcastEpochOffset K_seq 2 1 8 s mEp
           let Kb := K_seq (s + off)
           if hj : j.1 < Kb then
             let jB : Fin Kb := ⟨j.1, hj⟩
             let μHat := broadcastEmpiricalMean Y K_seq s 8 Kb (hK_le (s + off)) jB (mEp + 1) ()
             let estSlots := activeEstSlots Kb 2 1 8
             let v := u - off
             if hv : v < estSlots then
               let q : Fin (activeEstBlocks Kb 2 1).length :=
                 ⟨v / 8,
                   (Nat.div_lt_iff_lt_mul hS0).mpr
                     (by simpa [estSlots, activeEstSlots_def] using hv)⟩
               let blk := (activeEstBlocks Kb 2 1)[q.1]
               estimationGroupActionProfile hM (Nat.succ_pos _)
                 ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right 1 Kb)) blk.2.1 blk.2.2 jB
             else
               let kHat := chooseOptimalConfig (N := 1) μHat (hK_le (s + off))
               have hkSum : ∑ m : Fin 2, kHat m = Kb :=
                 (isOptimalConfig_chooseOptimalConfig (N := 1) μHat
                   (hK_le (s + off))).isFeasibleConfig.sum_eq
               roundRobinProfile (orderedActionProfile kHat hkSum) 1 (v - estSlots) jB
           else
             ⟨0, by omega⟩) = 1 := by
        rintro s mEp rfl rfl
        dsimp only
        have hj_lt : j.1 < K_seq (0 + broadcastEpochOffset K_seq 2 1 8 0 25) := by
          rw [hKb25, hj0]; decide
        have hv_not : ¬(t - 0 - broadcastEpochOffset K_seq 2 1 8 0 25 <
            activeEstSlots (K_seq (0 + broadcastEpochOffset K_seq 2 1 8 0 25)) 2 1 8) := by
          rw [Nat.sub_zero, hOff25, hKb67, hEst32]; omega
        simp only [hj_lt, hv_not, ↓reduceDIte]
        have hEval : ∀ (Kb : ℕ) (hEq : Kb = 2) (hKb : Kb ≤ 2 * 1) (jB : Fin Kb) (hjB : jB.1 = 0)
            (μHat : Fin 2 → ℕ → ℝ)
            (hCh : chooseOptimalConfig (N := 1) μHat hKb = kOpt2)
            (est : ℕ) (hest : est = 32),
            roundRobinProfile
              (orderedActionProfile (chooseOptimalConfig (N := 1) μHat hKb)
                (isOptimalConfig_chooseOptimalConfig (N := 1) μHat hKb).isFeasibleConfig.sum_eq)
              1 (t - 0 - broadcastEpochOffset K_seq 2 1 8 0 25 - est) jB = 1 := by
          rintro Kb rfl hKb jB hjB μHat hCh est rfl
          have hjB0 : jB = 0 := Fin.ext hjB
          subst hjB0
          have hOrd : ∀ (k₁ : Fin 2 → ℕ) (hk₁ : ∑ m : Fin 2, k₁ m = 2),
              k₁ = kOpt2 → orderedActionProfile k₁ hk₁ = aOpt2 := by
            rintro _ hk₁ rfl
            rfl
          rw [hOrd _ _ hCh, roundRobinProfile_def, Nat.div_one, Nat.sub_zero, hOff25]
          have hShiftIdx : roundRobinShift (t - 67109662 - 32) (0 : Fin 2) = idx₁ := by
            ext
            rw [roundRobinShift_val, Fin.val_zero, zero_add,
              show t - 67109662 - 32 = t - 67109694 by omega, hMod]
          rw [hShiftIdx]
          exact hIdx1
        refine hEval (K_seq (0 + broadcastEpochOffset K_seq 2 1 8 0 25)) hKb25 _ ⟨j.1, hj_lt⟩ hj0 _
          ?_ (activeEstSlots (K_seq (0 + broadcastEpochOffset K_seq 2 1 8 0 25)) 2 1 8)
          (by rw [hKb25, hEst32])
        have hChAux : ∀ (Kb : ℕ) (hEq : Kb = 2) (hKb : Kb ≤ 2 * 1) (jB : Fin Kb),
            chooseOptimalConfig (N := 1) (broadcastEmpiricalMean Y K_seq 0 8 Kb hKb jB 26 ()) hKb =
              kOpt2 := by
          rintro Kb rfl hKb jB
          exact hChoose2 jB
        exact hChAux _ hKb25 _ _
      exact hGen (superEpochOffsetNat 134480000 (completedSuperEpochs 134480000 t))
        (completedBroadcastEpochs K_seq 2 1 8
          (superEpochOffsetNat 134480000 (completedSuperEpochs 134480000 t))
          (t - superEpochOffsetNat 134480000 (completedSuperEpochs 134480000 t)))
        (by rw [hCompSup, superEpochOffsetNat_zero])
        (by rw [hCompSup, superEpochOffsetNat_zero, Nat.sub_zero, hCompEp])
    have hUserSum0 : (∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P) = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      simp only [rPol, epochBroadcastDynamicReward_def, P, integral_dirac, Y,
        dynCounterexampleProcess_def, hAct1 j, dynCounterexampleMean_def]
      norm_num
    rw [hRewStar t, hUserSum0, sub_zero]
  have hRegLower : (33554432 : ℝ) ≤
      dynamicStochasticExpectedRegret P μ K_seq kStar_seq 134480000 rPol := by
    rw [dynamicStochasticExpectedRegret_def, dynamicStochasticIntervalRegret_def]
    calc (33554432 : ℝ)
        = ∑ _t ∈ badSlots, (1 : ℝ) := by
          rw [Finset.sum_const, hBadCard, nsmul_eq_mul, mul_one]; norm_num
      _ = ∑ t ∈ badSlots,
            (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P) :=
          (Finset.sum_congr rfl hPerSlotBad).symm
      _ ≤ ∑ t ∈ Finset.range 134480000,
            (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P) :=
          Finset.sum_le_sum_of_subset_of_nonneg hBadSub (fun t ht _ ↦ hPerSlotNonneg t ht)
  have hRegUpper134m :
      dynamicStochasticExpectedRegret P μ K_seq kStar_seq 134480000 rPol ≤ 134480000 := by
    rw [dynamicStochasticExpectedRegret_def, dynamicStochasticIntervalRegret_def]
    calc ∑ t ∈ Finset.range 134480000,
            (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P)
        ≤ ∑ _t ∈ Finset.range 134480000, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun t _ ↦ ?_)
          rw [hRewStar t]
          have hSumNonneg : 0 ≤ ∑ j : Fin (K_seq t), ∫ ω, rPol t j ω ∂P :=
            Finset.sum_nonneg (fun j _ ↦ integral_nonneg (fun ω ↦ by
              dsimp [rPol]; rw [epochBroadcastDynamicReward_def]
              exact (hBdd t _ _ _ ω).1))
          linarith
      _ = 134480000 := by simp
  have he83 : (8 / 3 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hlog2T : Real.log (2 * 134480000) < 20 := by
    have hpow : (2 * 134480000 : ℝ) < Real.exp 20 := by
      calc (2 * 134480000 : ℝ) < (8 / 3 : ℝ) ^ (20 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (20 : ℕ) := pow_lt_pow_left₀ he83 (by norm_num) (by norm_num)
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    simpa using Real.log_lt_log (by norm_num) hpow
  have hlogT : Real.log 134480000 < 20 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (134480000 : ℝ) < 2 * 134480000)).trans hlog2T
  have hsqrt : Real.sqrt (2 * 134480000) = 16400 := by
    rw [show (2 : ℝ) * 134480000 = (16400 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDispLt : dynamicRegretBoundDisplay 2 1 134480000 (1 / 4) 134480000 1 < 33554432 := by
    rw [dynamicRegretBoundDisplay_def, dynamicStationaryBound_def, dynamicConstC_def, hsqrt]
    norm_num at hlogT hlog2T ⊢
    linarith
  have hWithTauGe : (134480000 : ℝ) ≤
      dynamicRegretBoundWithTau 2 1 134480000 (1 / 4) 134480000 1 := by
    rw [dynamicRegretBoundWithTau_def, dynamicStationaryBound_def, dynamicConstC_def, hsqrt]
    have hlog1 : 0 ≤ Real.log 134480000 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 ≤ Real.log 268960000 := Real.log_nonneg (by norm_num)
    norm_num
    linarith
  refine ⟨K_seq, hK_le, kStar_seq, {1}, hμ, hkStar, hIndep, hMeas, hBdd, hMean,
    hChgCard, by decide, by norm_num, hΔ, by rw [hΔ, hT0], ?_, ?_, hRegLower, ?_, ?_⟩
  · rw [hΔ, superEpochEstimationBound_def]; norm_num; linarith
  · rw [cumulativeSuperEpochTime_eq, cumulativeSuperEpochTime_eq]; constructor <;> norm_num
  · rw [hΔ]; exact hDispLt.trans_le hRegLower
  · rw [hΔ]; exact hRegUpper134m.trans hWithTauGe

end Papers.arxiv_2101_04388
