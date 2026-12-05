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
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_04388.BroadcastPolicy
public import Papers.arxiv_2101_04388.DynamicRegret
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import Papers.arxiv_2101_04388.DecentralizedPolicy

/-!
# Measurability, Regret Non-Negativity, and Theorem 2 for Epoch-Broadcast Algorithm 4

This module extends the end-to-end regret analysis from Section V of Meghana Bande, Akshayaa Magesh,
and Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic Multi-User Bandits*
(`arXiv:2101.04388v1`) to `epochBroadcastDynamicReward` (where the active user count $K_t$ is
broadcast at the beginning of each epoch within every super-epoch, `ref.tex`, lines 104, 114,
and 195–248), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».broadcastSampleSlot_lt_of_allocation`,
  `Papers.«arxiv-2101.04388».aemeasurable_broadcastEmpiricalMean`,
  `Papers.«arxiv-2101.04388».nullMeasurableSet_epochBroadcastDynamicAction_eq`, and
  `Papers.«arxiv-2101.04388».aemeasurable_epochBroadcastDynamicReward`: strict causality of
  allocation-phase sample lookups and measurability of `epochBroadcastDynamicAction` /
  `epochBroadcastDynamicReward`.
* `Papers.«arxiv-2101.04388».sum_integral_epochBroadcastDynamicReward_le_systemReward`,
  `Papers.«arxiv-2101.04388».dynamicStochasticIntervalRegret_epochBroadcastDynamicReward_nonneg`,
  and
  `Papers.«arxiv-2101.04388».dynamicStochasticExpectedRegret_epochBroadcastDynamicReward_nonneg`:
  per-slot reward dominance and non-negativity of expected dynamic regret for
  `epochBroadcastDynamicReward`.
* `Papers.«arxiv-2101.04388».stationarySuperEpoch_epochBroadcastDynamicReward_regret_le`,
  `Papers.«arxiv-2101.04388».theorem2_epochBroadcast_dynamicStochasticIntervalRegret_le`,
  `Papers.«arxiv-2101.04388».theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon`,
  `Papers.«arxiv-2101.04388».epochBroadcast_stochasticExpectedRegret_isBigO`, and
  `Papers.«arxiv-2101.04388».tendsto_epochBroadcast_regret_div_atTop_zero`:
  end-to-end Theorem 2 upper bounds, $O(T^{1/2} \log T + \kappa_T T^{1/2})$ asymptotic order, and
  sub-linearity $\lim_{T \to \infty} \frac{1}{T}\mathbb{E}[R(T)] = 0$ for $\zeta < 1 / 2$ directly
  for `epochBroadcastDynamicReward`.

## Source correspondence

* Section III (`ref.tex`, lines 104 and 114) and Section V (`ref.tex`, `\label{sec:dynm}`,
  Algorithm 4 `\label{sto:dyn}` and Theorem 2, lines 191–248).
-/

public section

namespace Papers.arxiv_2101_04388

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-! ### Causality and Measurability of Epoch-Broadcast Algorithm 4 -/

private lemma integrable_of_aemeasurable_mem_Icc_bc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : AEMeasurable f P) (hBdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f P := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hBdd ω).1]
  exact (hBdd ω).2

private lemma integrable_finset_sum_apply_bc
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_apply_bc
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ S, f i ω ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_apply_bc s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hEq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

lemma epochBroadcastDynamicReward_mem_Icc {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) :
    epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [epochBroadcastDynamicReward_def]
  exact hBdd t (Fin.castLE (hK_seq t) j) _ _ ω

/-- Strict causality of allocation-phase empirical sample lookups under epoch-broadcast
Algorithm 4: whenever slot $t$ is in the allocation phase of broadcast epoch `mEp` within the
super-epoch starting at `t₀ ≤ t`, every sample slot read by `broadcastEmpiricalMean` satisfies
`broadcastSampleSlot K_seq M N S0 t₀ blk s < t`. -/
theorem broadcastSampleSlot_lt_of_allocation
    (K_seq : ℕ → ℕ) {M N S0 t₀ t : ℕ} (hS0 : 1 ≤ S0) (ht₀ : t₀ ≤ t)
    (hv : ¬(t - t₀ - broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)) <
      activeEstSlots (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)))) M N S0))
    (jB : Fin (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
      (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)))))
    (m : Fin M)
    (nFin : Fin (min N (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
      (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀))))))
    (s : ℕ)
    (hs : s < (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀) + 1) * S0) :
    broadcastSampleSlot K_seq M N S0 t₀
      (userEstBlockIdx (M := M) (N := N) jB m nFin).1 s < t := by
  have hoff_le : broadcastEpochOffset K_seq M N S0 t₀
      (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)) ≤ t - t₀ :=
    broadcastEpochOffset_completed_le K_seq M N S0 t₀ (t - t₀)
  have hv_le : activeEstSlots (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
      (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)))) M N S0 ≤
      t - t₀ - broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)) := Nat.le_of_not_lt hv
  have hdiv_le : s / S0 ≤ completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀) :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS0).mpr hs)
  have hOff_le : broadcastEpochOffset K_seq M N S0 t₀ (s / S0) ≤
      broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)) :=
    broadcastEpochOffset_mono K_seq M N S0 t₀ hdiv_le
  have hmod : s % S0 < S0 := Nat.mod_lt s hS0
  have hInEst : (userEstBlockIdx (M := M) (N := N) jB m nFin).1 * S0 + s % S0 <
      activeEstSlots (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)))) M N S0 := by
    have h1 : ((userEstBlockIdx (M := M) (N := N) jB m nFin).1 + 1) * S0 ≤
        activeEstSlots (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
          (completedBroadcastEpochs K_seq M N S0 t₀ (t - t₀)))) M N S0 := by
      rw [activeEstSlots_def]
      exact Nat.mul_le_mul_right S0
        (Nat.succ_le_of_lt (userEstBlockIdx (M := M) (N := N) jB m nFin).2)
    have h2 : ((userEstBlockIdx (M := M) (N := N) jB m nFin).1 + 1) * S0 =
        (userEstBlockIdx (M := M) (N := N) jB m nFin).1 * S0 + S0 :=
      Nat.succ_mul _ S0
    omega
  rw [broadcastSampleSlot_def]
  omega

/-- Every coordinate of `broadcastEmpiricalMean` is `AEMeasurable` whenever the underlying reward
process `Y` is `AEMeasurable`. -/
lemma aemeasurable_broadcastEmpiricalMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (K_seq : ℕ → ℕ) (t₀ S0 Kb : ℕ) (hKb : Kb ≤ M * N)
    (j : Fin Kb) (ℓ : ℕ) (m : Fin M) (n : ℕ) :
    AEMeasurable (fun ω ↦ broadcastEmpiricalMean Y K_seq t₀ S0 Kb hKb j ℓ ω m n) P := by
  have hFunEq : (fun ω ↦ broadcastEmpiricalMean Y K_seq t₀ S0 Kb hKb j ℓ ω m n) =
      if hn : 1 ≤ n ∧ n ≤ min N Kb then
        fun ω ↦ ((ℓ * S0 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range (ℓ * S0),
          Y (broadcastSampleSlot K_seq M N S0 t₀
            (userEstBlockIdx (M := M) (N := N) j m ⟨n - 1, by omega⟩).1 s)
            (Fin.castLE hKb j) m n ω
      else
        fun _ ↦ 0 := by
    ext ω
    rw [broadcastEmpiricalMean_def]
    split_ifs with hn
    · rw [empiricalMeanReward_def]
    · rfl
  rw [hFunEq]
  split_ifs with hn
  · exact (Finset.aemeasurable_fun_sum (Finset.range (ℓ * S0))
      (fun s _ ↦ hMeas _ (Fin.castLE hKb j) m n)).const_mul _
  · exact aemeasurable_const

/-- Fiberwise null-measurability of `epochBroadcastDynamicAction` under `P`. -/
lemma nullMeasurableSet_epochBroadcastDynamicAction_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (a : Fin (K_seq t) → Fin M) :
    NullMeasurableSet
      {ω | epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω = a} P := by
  classical
  set t₀ := superEpochOffsetNat τNat (completedSuperEpochs τNat t)
  set u := t - t₀
  set mEp := completedBroadcastEpochs K_seq M N S0 t₀ u
  set off := broadcastEpochOffset K_seq M N S0 t₀ mEp
  set Kb := K_seq (t₀ + off)
  set estSlots := activeEstSlots Kb M N S0
  set v := u - off
  by_cases hv : v < estSlots
  · let q : Fin (activeEstBlocks Kb M N).length :=
      ⟨v / S0, (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
    let blk := (activeEstBlocks Kb M N)[q.1]
    let a₀ : Fin (K_seq t) → Fin M := fun j ↦
      if hj : j.1 < Kb then
        estimationGroupActionProfile hM (Nat.succ_pos _)
          ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N Kb)) blk.2.1 blk.2.2
          ⟨j.1, hj⟩
      else ⟨0, by omega⟩
    have hActEq : ∀ ω, epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω = a₀ := by
      intro ω
      rw [funext_iff]
      intro j
      rw [epochBroadcastDynamicAction_def]
      dsimp only
      change (if hj : j.1 < Kb then
          let jB : Fin Kb := ⟨j.1, hj⟩
          if hv' : v < estSlots then
            let q' : Fin (activeEstBlocks Kb M N).length :=
              ⟨v / S0,
                (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv')⟩
            let blk' := (activeEstBlocks Kb M N)[q'.1]
            estimationGroupActionProfile hM (Nat.succ_pos _)
              ((Nat.succ_le_of_lt blk'.1.2).trans (Nat.min_le_right N Kb)) blk'.2.1 blk'.2.2 jB
          else
            let μHat := broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω
            let kHat := chooseOptimalConfig (N := N) μHat (hK_seq (t₀ + off))
            have hkSum : ∑ m : Fin M, kHat m = Kb :=
              (isOptimalConfig_chooseOptimalConfig (N := N) μHat
                (hK_seq (t₀ + off))).isFeasibleConfig.sum_eq
            roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) jB
        else ⟨0, by omega⟩) = a₀ j
      by_cases hj : j.1 < Kb
      · simp only [hj, hv, ↓reduceDIte, a₀, blk, q]
      · simp only [hj, ↓reduceDIte, a₀]
    have hSetEq :
        {ω | epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω = a} =
          {ω : Ω | a₀ = a} := by
      ext ω; simp only [Set.mem_ofPred_eq, hActEq ω]
    rw [hSetEq]
    exact NullMeasurableSet.const _
  · let S_j : Fin (K_seq t) → Set Ω := fun j ↦
      if hj : j.1 < Kb then
        ⋃ k₀ ∈ (feasibleConfigFinset M Kb).filter (fun k₀ : Fin M → ℕ ↦
          ∃ hkSum : ∑ m : Fin M, k₀ m = Kb,
            roundRobinProfile (orderedActionProfile k₀ hkSum) Tx (v - estSlots)
              ⟨j.1, hj⟩ = a j),
          {ω | chooseOptimalConfig (N := N)
            (broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off))
              ⟨j.1, hj⟩ (mEp + 1) ω)
            (hK_seq (t₀ + off)) = k₀}
      else
        {ω : Ω | (⟨0, by omega⟩ : Fin M) = a j}
    have hFactor :
        {ω | epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω = a} =
          ⋂ j : Fin (K_seq t), S_j j := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [funext_iff]
      refine forall_congr' (fun j ↦ ?_)
      rw [epochBroadcastDynamicAction_def]
      dsimp only
      change (if hj : j.1 < Kb then
          let jB : Fin Kb := ⟨j.1, hj⟩
          if hv' : v < estSlots then
            let q' : Fin (activeEstBlocks Kb M N).length :=
              ⟨v / S0,
                (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv')⟩
            let blk' := (activeEstBlocks Kb M N)[q'.1]
            estimationGroupActionProfile hM (Nat.succ_pos _)
              ((Nat.succ_le_of_lt blk'.1.2).trans (Nat.min_le_right N Kb)) blk'.2.1 blk'.2.2 jB
          else
            let μHat := broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω
            let kHat := chooseOptimalConfig (N := N) μHat (hK_seq (t₀ + off))
            have hkSum : ∑ m : Fin M, kHat m = Kb :=
              (isOptimalConfig_chooseOptimalConfig (N := N) μHat
                (hK_seq (t₀ + off))).isFeasibleConfig.sum_eq
            roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) jB
        else ⟨0, by omega⟩) = a j ↔ ω ∈ S_j j
      by_cases hj : j.1 < Kb
      · simp only [hj, hv, ↓reduceDIte, S_j, Set.mem_iUnion, Set.mem_ofPred_eq,
          Finset.mem_filter, mem_feasibleConfigFinset_iff]
        let kHat := chooseOptimalConfig (N := N)
          (broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off)) ⟨j.1, hj⟩ (mEp + 1) ω)
          (hK_seq (t₀ + off))
        have hkFeas : IsFeasibleConfig Kb kHat :=
          (isOptimalConfig_chooseOptimalConfig (N := N) _ (hK_seq (t₀ + off))).isFeasibleConfig
        constructor
        · intro hAj; exact ⟨kHat, ⟨hkFeas, ⟨hkFeas.sum_eq, hAj⟩⟩, rfl⟩
        · rintro ⟨k₀, ⟨_, ⟨hk₀Sum, hAj⟩⟩, hEqK⟩; cases hEqK; exact hAj
      · simp only [hj, ↓reduceDIte, S_j, Set.mem_ofPred_eq]
    rw [hFactor]
    refine NullMeasurableSet.iInter (fun j ↦ ?_)
    dsimp only [S_j]
    split_ifs with hj
    · refine Finset.nullMeasurableSet_biUnion _ (fun k₀ _ ↦ ?_)
      exact nullMeasurableSet_chooseOptimalConfig_eq (hK_seq (t₀ + off)) _
        (fun m n _ _ ↦ aemeasurable_broadcastEmpiricalMean Y hMeas K_seq t₀ S0 Kb
          (hK_seq (t₀ + off)) ⟨j.1, hj⟩ (mEp + 1) m n) k₀
    · exact NullMeasurableSet.const _

/-- Instantaneous stochastic reward `epochBroadcastDynamicReward` is `AEMeasurable` under `P`. -/
lemma aemeasurable_epochBroadcastDynamicReward
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) :
    AEMeasurable (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j) P := by
  classical
  have hDecomp : epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j =
      fun ω ↦ ∑ a : Fin (K_seq t) → Fin M,
        ({ω' | epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω' = a}).indicator
          (Y t (Fin.castLE (hK_seq t) j) (a j) (channelOccupancy a (a j))) ω := by
    ext ω
    rw [Finset.sum_eq_single (epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω)]
    · simp [epochBroadcastDynamicReward_def]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun (hEq : _ = b) ↦ hb (Eq.symm hEq)) _
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hDecomp]
  refine Finset.aemeasurable_fun_sum Finset.univ (fun a _ ↦ ?_)
  set s := {ω | epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω = a}
  have hs := nullMeasurableSet_epochBroadcastDynamicAction_eq Y hMeas K_seq hK_seq τNat S0 Tx
    hM hS0 t a
  have hInd : AEMeasurable
      ((toMeasurable P s).indicator
        (Y t (Fin.castLE (hK_seq t) j) (a j) (channelOccupancy a (a j)))) P :=
    (hMeas t (Fin.castLE (hK_seq t) j) (a j) (channelOccupancy a (a j))).indicator
      (measurableSet_toMeasurable P s)
  refine hInd.congr ?_
  filter_upwards [NullMeasurableSet.toMeasurable_ae_eq hs] with ω hω
  have hiff : ω ∈ toMeasurable P s ↔ ω ∈ s := hω
  change ((toMeasurable P s).indicator _) ω = (s.indicator _) ω
  by_cases h : ω ∈ s
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-! ### Per-Slot Dominance and Causal Dynamic Regret Non-Negativity -/

private lemma epochBroadcastDynamicAction_historyFactor
    {Ω₁ Ω₂ : Type*} {M N : ℕ}
    (Y₁ : ℕ → Fin (M * N) → Fin M → ℕ → Ω₁ → ℝ)
    (Y₂ : ℕ → Fin (M * N) → Fin M → ℕ → Ω₂ → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hHist : ∀ (s : ℕ) (j : Fin (M * N)) (m : Fin M) (n : Fin N),
      s < t → Y₁ s j m (n.1 + 1) ω₁ = Y₂ s j m (n.1 + 1) ω₂) :
    epochBroadcastDynamicAction Y₁ K_seq hK_seq τNat S0 Tx hM hS0 t ω₁ =
      epochBroadcastDynamicAction Y₂ K_seq hK_seq τNat S0 Tx hM hS0 t ω₂ := by
  ext j
  rw [epochBroadcastDynamicAction_def, epochBroadcastDynamicAction_def]
  dsimp only
  split_ifs with hj hv
  · rfl
  · set t₀ := superEpochOffsetNat τNat (completedSuperEpochs τNat t)
    set u := t - t₀
    set mEp := completedBroadcastEpochs K_seq M N S0 t₀ u
    set off := broadcastEpochOffset K_seq M N S0 t₀ mEp
    set Kb := K_seq (t₀ + off)
    let jB : Fin Kb := ⟨j.1, hj⟩
    have hEmpEq : broadcastEmpiricalMean Y₁ K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω₁ =
        broadcastEmpiricalMean Y₂ K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω₂ := by
      ext m n
      rw [broadcastEmpiricalMean_def, broadcastEmpiricalMean_def]
      split_ifs with hn
      · rw [empiricalMeanReward_def, empiricalMeanReward_def]
        congr 1
        refine Finset.sum_congr rfl (fun s hs ↦ ?_)
        have hlt := broadcastSampleSlot_lt_of_allocation K_seq hS0
          (superEpochOffsetNat_completedSuperEpochs_le τNat t) hv jB m
          ⟨n - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hn.1 Nat.one_pos) hn.2⟩ s
          (Finset.mem_range.mp hs)
        have hnN : n - 1 < N := by have := hn.2.trans (Nat.min_le_left N Kb); omega
        simpa [Nat.sub_add_cancel hn.1] using
          hHist _ (Fin.castLE (hK_seq (t₀ + off)) jB) m ⟨n - 1, hnN⟩ hlt
      · rfl
    rw [hEmpEq]
  · rfl

/-- **Per-slot expected reward upper bound** for `epochBroadcastDynamicReward`: at every slot
$t \in \mathbb{N}$, the expected total user reward never exceeds `systemReward μ kStar_t`. -/
theorem sum_integral_epochBroadcastDynamicReward_le_systemReward
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N : ℕ} (τNat S0 Tx : ℕ)
    (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    {t : ℕ} {kStar_t : Fin M → ℕ} (hkStar_t : IsOptimalConfig (K_seq t) μ kStar_t)
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin (M * N)) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean_t : ∀ (j : Fin (M * N)) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    ∑ j : Fin (K_seq t),
        ∫ ω, epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P ≤
      systemReward μ kStar_t := by
  classical
  let Y' : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ := fun s j m n ↦
    if 1 ≤ n ∧ n ≤ N then (hMeas s j m n).mk (Y s j m n) else Y s j m n
  have hMeasY' : ∀ (s : ℕ) (j : Fin (M * N)) (m : Fin M) (n : ℕ),
      1 ≤ n → n ≤ N → Measurable (Y' s j m n) := by
    intro s j m n hn1 hnN
    have hc : 1 ≤ n ∧ n ≤ N := ⟨hn1, hnN⟩
    simpa [Y', hc] using (hMeas s j m n).measurable_mk
  have haeY' : ∀ (s : ℕ) (j : Fin (M * N)) (m : Fin M) (n : Fin N),
      (fun ω ↦ Y s j m (n.1 + 1) ω) =ᵐ[P] (fun ω ↦ Y' s j m (n.1 + 1) ω) := by
    intro s j m n
    have hc : 1 ≤ n.1 + 1 ∧ n.1 + 1 ≤ N := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n.2⟩
    simpa [Y', hc] using (hMeas s j m (n.1 + 1)).ae_eq_mk
  let F' : ℕ → Ω → Fin (M * N) → Fin M → Fin N → ℝ :=
    fun s ω j m n ↦ Y' s j m (n.1 + 1) ω
  have hF'_meas : ∀ s, Measurable (F' s) := fun s ↦
    Measurable.of_eval (fun j : Fin (M * N) ↦ Measurable.of_eval (fun m : Fin M ↦
      Measurable.of_eval (fun n : Fin N ↦
        hMeasY' s j m (n.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt n.2))))
  have hIndep' : ProbabilityTheory.iIndepFun F' P := by
    refine (ProbabilityTheory.iIndepFun_congr ?_).mp hIndep
    intro s
    have hAll : ∀ᵐ ω ∂P, ∀ (j : Fin (M * N)) (m : Fin M) (n : Fin N),
        Y s j m (n.1 + 1) ω = Y' s j m (n.1 + 1) ω := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m; rw [ae_all_iff]; exact haeY' s j m
    filter_upwards [hAll] with ω hω
    ext j m n
    exact hω j m n
  let Hist := Finset.range t → Fin (M * N) → Fin M → Fin N → ℝ
  let extendHist : ℕ → Fin (M * N) → Fin M → ℕ → Hist → ℝ :=
    fun s j m n h ↦
      if hs : s < t then
        if hn : 1 ≤ n ∧ n ≤ N then h ⟨s, Finset.mem_range.mpr hs⟩ j m ⟨n - 1, by omega⟩
        else 0
      else 0
  let φ : Hist → Fin (K_seq t) → Fin M :=
    fun h ↦ epochBroadcastDynamicAction extendHist K_seq hK_seq τNat S0 Tx hM hS0 t h
  let gHist : Ω → Hist := fun ω i ↦ F' i.1 ω
  have hgHist_meas : Measurable gHist :=
    Measurable.of_eval (fun i : Finset.range t ↦ hF'_meas i.1)
  have hExtendMeas : ∀ s' j' m' n', AEMeasurable (extendHist s' j' m' n') (P.map gHist) := by
    intro s' j' m' n'
    by_cases hs : s' < t
    · by_cases hn : 1 ≤ n' ∧ n' ≤ N
      · have hEq : extendHist s' j' m' n' =
            fun h : Hist ↦ h ⟨s', Finset.mem_range.mpr hs⟩ j' m' ⟨n' - 1, by omega⟩ := by
          ext h; simp [extendHist, hs, hn]
        rw [hEq]
        exact ((measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
            (measurable_pi_apply _)))).aemeasurable
      · have hEq : extendHist s' j' m' n' = fun _ ↦ 0 := by ext h; simp [extendHist, hs, hn]
        rw [hEq]; exact aemeasurable_const
    · have hEq : extendHist s' j' m' n' = fun _ ↦ 0 := by ext h; simp [extendHist, hs]
      rw [hEq]; exact aemeasurable_const
  have hFibNull : ∀ a : Fin (K_seq t) → Fin M,
      NullMeasurableSet {h : Hist | φ h = a} (P.map gHist) :=
    fun a ↦ nullMeasurableSet_epochBroadcastDynamicAction_eq extendHist hExtendMeas
      K_seq hK_seq τNat S0 Tx hM hS0 t a
  let act' : Ω → Fin (K_seq t) → Fin M :=
    fun ω ↦ epochBroadcastDynamicAction Y' K_seq hK_seq τNat S0 Tx hM hS0 t ω
  have hact'_factor : act' = φ ∘ gHist := by
    funext ω
    exact epochBroadcastDynamicAction_historyFactor Y' extendHist
      K_seq hK_seq τNat S0 Tx hM hS0 t (ω₁ := ω) (ω₂ := gHist ω)
      (fun s j' m' n' hs ↦ by
        have hc : 1 ≤ n'.1 + 1 ∧ n'.1 + 1 ≤ N := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n'.2⟩
        simp [extendHist, gHist, F', hs, hc])
  have hact_ae :
      (fun ω ↦ epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω) =ᵐ[P] act' := by
    have hHistAE : ∀ᵐ ω ∂P, ∀ i : Finset.range t, ∀ (j : Fin (M * N)) (m : Fin M) (n : Fin N),
        Y i.1 j m (n.1 + 1) ω = Y' i.1 j m (n.1 + 1) ω := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m
      rw [ae_all_iff]; exact haeY' i.1 j m
    filter_upwards [hHistAE] with ω hω
    exact epochBroadcastDynamicAction_historyFactor Y Y' K_seq hK_seq τNat S0 Tx hM hS0 t
      (fun s j m n hs ↦ hω ⟨s, Finset.mem_range.mpr hs⟩ j m n)
  have hIndepHist : gHist ⟂ᵢ[P] F' t := by
    have hDisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
    have hFin := hIndep'.indepFun_finset (Finset.range t) {t} hDisj hF'_meas
    let ψ : (({t} : Finset ℕ) → Fin (M * N) → Fin M → Fin N → ℝ) →
        Fin (M * N) → Fin M → Fin N → ℝ :=
      fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
    have hψ_meas : Measurable ψ := measurable_pi_apply _
    have hComp := hFin.comp measurable_id hψ_meas
    simpa [Function.comp_def, gHist, ψ] using hComp
  let S_meas : (Fin (K_seq t) → Fin M) → Set Hist :=
    fun a ↦ toMeasurable (P.map gHist) {h | φ h = a}
  have hS_meas : ∀ a, MeasurableSet (S_meas a) := fun a ↦ measurableSet_toMeasurable _ _
  have hPre_ae : ∀ a : Fin (K_seq t) → Fin M,
      (gHist ⁻¹' S_meas a : Set Ω) =ᵐ[P] {ω | act' ω = a} := by
    intro a
    have hae_map : S_meas a =ᵐ[P.map gHist] {h : Hist | φ h = a} :=
      NullMeasurableSet.toMeasurable_ae_eq (hFibNull a)
    have hae_pull : (gHist ⁻¹' S_meas a : Set Ω) =ᵐ[P] gHist ⁻¹' {h : Hist | φ h = a} :=
      ae_of_ae_map hgHist_meas.aemeasurable hae_map
    have hPreEq : gHist ⁻¹' {h : Hist | φ h = a} = {ω | act' ω = a} := by
      ext ω; simp [hact'_factor, Function.comp_apply]
    rwa [hPreEq] at hae_pull
  have hUserInt : ∀ j : Fin (K_seq t),
      ∫ ω, epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P ≤
        ∑ a : Fin (K_seq t) → Fin M,
          P.real (gHist ⁻¹' S_meas a) * μ (a j) (channelOccupancy a (a j)) := by
    intro j
    let jMN : Fin (M * N) := Fin.castLE (hK_seq t) j
    have hDecompAE : epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j =ᵐ[P]
        fun ω ↦ ∑ a : Fin (K_seq t) → Fin M,
          (gHist ⁻¹' S_meas a).indicator (Y t jMN (a j) (channelOccupancy a (a j))) ω := by
      have hAllPre : ∀ᵐ ω ∂P, ∀ a : Fin (K_seq t) → Fin M,
          (ω ∈ gHist ⁻¹' S_meas a ↔ act' ω = a) := by
        rw [ae_all_iff]
        intro a
        filter_upwards [hPre_ae a] with ω hω
        exact hω
      filter_upwards [hact_ae, hAllPre] with ω hω hiff
      rw [Finset.sum_eq_single (act' ω)]
      · have hm : ω ∈ gHist ⁻¹' S_meas (act' ω) := (hiff (act' ω)).mpr rfl
        simp [epochBroadcastDynamicReward_def, jMN, hω, hm]
      · intro b _ hb
        have hnm : ω ∉ gHist ⁻¹' S_meas b := fun hm ↦ hb ((hiff b).mp hm).symm
        exact Set.indicator_of_notMem hnm _
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hIntTerm : ∀ a : Fin (K_seq t) → Fin M,
        Integrable ((gHist ⁻¹' S_meas a).indicator
          (Y t jMN (a j) (channelOccupancy a (a j)))) P := by
      intro a
      have hSetMeas : MeasurableSet (gHist ⁻¹' S_meas a) := hgHist_meas (hS_meas a)
      exact integrable_of_aemeasurable_mem_Icc_bc
        ((hMeas t jMN (a j) (channelOccupancy a (a j))).indicator hSetMeas)
        (fun ω ↦ by
          by_cases h : ω ∈ gHist ⁻¹' S_meas a
          · simpa [h] using hBdd t jMN (a j) (channelOccupancy a (a j)) ω
          · simp [h])
    rw [integral_congr_ae hDecompAE,
      integral_finset_sum_apply_bc Finset.univ _ (fun a _ ↦ hIntTerm a)]
    refine Finset.sum_le_sum (fun a _ ↦ ?_)
    set occ := channelOccupancy a (a j)
    have hocc1 : 1 ≤ occ := by
      change 1 ≤ channelOccupancy a (a j)
      rw [channelOccupancy_def]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hSetMeas : MeasurableSet (gHist ⁻¹' S_meas a) := hgHist_meas (hS_meas a)
    by_cases hoccN : occ ≤ N
    · let nFin : Fin N := ⟨occ - 1, by omega⟩
      have hIndA : ((gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ))) ⟂ᵢ[P]
          (fun ω ↦ Y' t jMN (a j) occ ω) := by
        let f₁ : Hist → ℝ := (S_meas a).indicator (fun _ ↦ (1 : ℝ))
        let f₂ : (Fin (M * N) → Fin M → Fin N → ℝ) → ℝ := fun g ↦ g jMN (a j) nFin
        have hf₁ : Measurable f₁ := measurable_const.indicator (hS_meas a)
        have hf₂ : Measurable f₂ :=
          (measurable_pi_apply nFin).comp
            ((measurable_pi_apply (a j)).comp (measurable_pi_apply jMN))
        have hComp := hIndepHist.comp hf₁ hf₂
        have hEq1 : f₁ ∘ gHist = (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
          ext ω
          by_cases h : gHist ω ∈ S_meas a
          · have h' : ω ∈ gHist ⁻¹' S_meas a := h
            simp [f₁, Function.comp_apply, h, h']
          · have h' : ω ∉ gHist ⁻¹' S_meas a := h
            simp [f₁, Function.comp_apply, h, h']
        have hEq2 : f₂ ∘ F' t = fun ω ↦ Y' t jMN (a j) occ ω := by
          ext ω; simp [f₂, F', nFin, Nat.sub_add_cancel hocc1]
        rwa [hEq1, hEq2] at hComp
      have hProdAE : ((gHist ⁻¹' S_meas a).indicator (Y t jMN (a j) occ)) =ᵐ[P]
          fun ω ↦ (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω *
            Y' t jMN (a j) occ ω := by
        filter_upwards [haeY' t jMN (a j) nFin] with ω hω
        have hYeq : Y t jMN (a j) occ ω = Y' t jMN (a j) occ ω := by
          simpa [nFin, Nat.sub_add_cancel hocc1] using hω
        by_cases h : ω ∈ gHist ⁻¹' S_meas a <;> simp [h, hYeq]
      rw [integral_congr_ae hProdAE,
        hIndA.integral_fun_mul_eq_mul_integral
          (measurable_const.indicator hSetMeas).aestronglyMeasurable
          (hMeasY' t jMN (a j) occ hocc1 hoccN).aestronglyMeasurable]
      have hIntInd : ∫ ω, (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P =
          P.real (gHist ⁻¹' S_meas a) := by
        rw [integral_indicator_const _ hSetMeas, smul_eq_mul, mul_one]
      have hIntY' : ∫ ω, Y' t jMN (a j) occ ω ∂P = μ (a j) occ := by
        have hY_ae : Y' t jMN (a j) occ =ᵐ[P] Y t jMN (a j) occ := by
          filter_upwards [haeY' t jMN (a j) nFin] with ω hω
          simpa [nFin, Nat.sub_add_cancel hocc1] using hω.symm
        rw [integral_congr_ae hY_ae, hMean_t jMN (a j) occ hocc1]
      rw [hIntInd, hIntY']
    · have hoccGe : N + 1 ≤ occ := by omega
      have hμ0 : μ (a j) occ = 0 := hμ.eq_zero_of_ge (a j) hoccGe
      have hIntY : Integrable (Y t jMN (a j) occ) P :=
        integrable_of_aemeasurable_mem_Icc_bc (hMeas t jMN (a j) occ) (hBdd t jMN (a j) occ)
      have hLe : ∀ ω, (gHist ⁻¹' S_meas a).indicator (Y t jMN (a j) occ) ω ≤
          Y t jMN (a j) occ ω := by
        intro ω
        by_cases h : ω ∈ gHist ⁻¹' S_meas a
        · simp [h]
        · simpa [h] using (hBdd t jMN (a j) occ ω).1
      calc ∫ ω, (gHist ⁻¹' S_meas a).indicator (Y t jMN (a j) occ) ω ∂P
          ≤ ∫ ω, Y t jMN (a j) occ ω ∂P :=
            integral_mono_ae (hIntTerm a) hIntY (Filter.Eventually.of_forall hLe)
        _ = μ (a j) occ := hMean_t jMN (a j) occ hocc1
        _ = P.real (gHist ⁻¹' S_meas a) * μ (a j) occ := by rw [hμ0, mul_zero]
  have hSumProb : ∑ a : Fin (K_seq t) → Fin M, P.real (gHist ⁻¹' S_meas a) = 1 := by
    have hAllPre : ∀ᵐ ω ∂P, ∀ a : Fin (K_seq t) → Fin M,
        (ω ∈ gHist ⁻¹' S_meas a ↔ act' ω = a) := by
      rw [ae_all_iff]
      intro a
      filter_upwards [hPre_ae a] with ω hω
      exact hω
    have hSumOneAE : (fun ω ↦ ∑ a : Fin (K_seq t) → Fin M,
        (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAllPre] with ω hiff
      rw [Finset.sum_eq_single (act' ω)]
      · have hm : ω ∈ gHist ⁻¹' S_meas (act' ω) := (hiff (act' ω)).mpr rfl
        simp [hm]
      · intro b _ hb
        have hnm : ω ∉ gHist ⁻¹' S_meas b := fun hm ↦ hb ((hiff b).mp hm).symm
        exact Set.indicator_of_notMem hnm _
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hIntInd : ∀ a : Fin (K_seq t) → Fin M,
        Integrable ((gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
      fun a ↦ (integrable_const (1 : ℝ)).indicator (hgHist_meas (hS_meas a))
    have hIntEq := integral_congr_ae hSumOneAE
    rw [integral_finset_sum_apply_bc Finset.univ _ (fun a _ ↦ hIntInd a),
      integral_const, probReal_univ, one_smul] at hIntEq
    rw [← hIntEq]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [integral_indicator_const _ (hgHist_meas (hS_meas a)), smul_eq_mul, mul_one]
  calc ∑ j : Fin (K_seq t),
          ∫ ω, epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω ∂P
      ≤ ∑ j : Fin (K_seq t), ∑ a : Fin (K_seq t) → Fin M,
          P.real (gHist ⁻¹' S_meas a) * μ (a j) (channelOccupancy a (a j)) :=
        Finset.sum_le_sum (fun j _ ↦ hUserInt j)
    _ = ∑ a : Fin (K_seq t) → Fin M,
          P.real (gHist ⁻¹' S_meas a) *
            (∑ j : Fin (K_seq t), μ (a j) (channelOccupancy a (a j))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        rw [Finset.mul_sum]
    _ = ∑ a : Fin (K_seq t) → Fin M,
          P.real (gHist ⁻¹' S_meas a) * systemReward μ (channelOccupancy a) := by
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        rw [sum_user_mean_reward_eq_systemReward]
    _ ≤ ∑ a : Fin (K_seq t) → Fin M, P.real (gHist ⁻¹' S_meas a) * systemReward μ kStar_t := by
        refine Finset.sum_le_sum (fun a _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (hkStar_t.systemReward_le (isFeasibleConfig_channelOccupancy a)) measureReal_nonneg
    _ = (∑ a : Fin (K_seq t) → Fin M, P.real (gHist ⁻¹' S_meas a)) * systemReward μ kStar_t := by
        rw [← Finset.sum_mul]
    _ = systemReward μ kStar_t := by rw [hSumProb, one_mul]

/-- **Dynamic interval expected regret non-negativity**
$0 \le \mathrm{dynamicStochasticIntervalRegret}$ for `epochBroadcastDynamicReward` over any finite
slot set $S \subseteq \mathbb{N}$. -/
theorem dynamicStochasticIntervalRegret_epochBroadcastDynamicReward_nonneg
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
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) := by
  rw [dynamicStochasticIntervalRegret_def]
  refine Finset.sum_nonneg (fun t ht ↦ sub_nonneg.mpr ?_)
  exact sum_integral_epochBroadcastDynamicReward_le_systemReward P τNat S0 Tx hM hS0 hμ K_seq
    hK_seq (hkStar_seq t) Y hIndep hMeas hBdd (hMean t ht)

/-- **Dynamic expected system regret non-negativity**
$0 \le \mathrm{dynamicStochasticExpectedRegret}$ for `epochBroadcastDynamicReward` over any horizon
$T \in \mathbb{N}$. -/
theorem dynamicStochasticExpectedRegret_epochBroadcastDynamicReward_nonneg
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
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) := by
  rw [dynamicStochasticExpectedRegret_def]
  exact dynamicStochasticIntervalRegret_epochBroadcastDynamicReward_nonneg P τNat S0 Tx
    (Finset.range T) hM hS0 hμ hK_seq hkStar_seq Y hIndep hMeas hBdd
    (fun t ht ↦ hMean t (Finset.mem_range.mp ht))

/-! ### Stationary Super-Epoch Reduction and End-to-End Theorem 2 for Epoch-Broadcast Algorithm 4 -/

/-- **Stationary super-epoch regret reduction for epoch-broadcast Algorithm 4**: on any stationary
super-epoch $i \ge 1$ where $K_t = K_{\mathrm{sup}}(i)$, `epochBroadcastDynamicReward` coincides
with `dynamicPolicyReward` and therefore satisfies the same Theorem 1 reduction bound. -/
theorem stationarySuperEpoch_epochBroadcastDynamicReward_regret_le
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
        (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      ((M : ℝ) * (N : ℝ)) ^ 3 *
        ((S0 : ℝ) * Real.logb 2 (superEpochDuration (τNat : ℝ) i) + 4 / (Real.exp 1 - 2)) := by
  have hRegEq : dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i)
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) =
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i)
      (dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0) := by
    rw [dynamicStochasticIntervalRegret_def, dynamicStochasticIntervalRegret_def]
    refine Finset.sum_congr rfl (fun t ht ↦ ?_)
    congr 1
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    exact integral_congr_ae (Eventually.of_forall (fun ω ↦
      epochBroadcastDynamicReward_eq_dynamicPolicyReward_of_stationary Y hK_seq τNat S0 Tx i hi hτ
        hM hS0 hK_stat ht j ω))
  rw [hRegEq]
  exact stationarySuperEpoch_dynamicPolicyReward_regret_le P S0 Tx τNat i hi hτ hM hN hS0 hμ hK_seq
    hkStar_seq hK_stat hkStar_i hUnique_i hJ_i hGap_i hSample_i Y hIndep hMeas hBdd hMean

private lemma sum_stationary_logb2_le_bc (M N : ℕ) {τ S0 T : ℝ} {r : ℕ}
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

/-- **End-to-end Theorem 2 for `epochBroadcastDynamicReward` over $r$ completed super-epochs**
(`Finset.range (superEpochOffsetNat τNat r)` when `superEpochOffsetNat τNat r ≤ T`). -/
theorem theorem2_epochBroadcast_dynamicStochasticIntervalRegret_le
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
        (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) κT := by
  set rPol := epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0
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
      exact stationarySuperEpoch_epochBroadcastDynamicReward_regret_le P S0 Tx τNat i hi1 hτ
        hM hN hS0 hμ hK_seq hkStar_seq (hK_stat i hi) (hkStar_sup i hi) (hUnique i hi)
        (hJ i hi) (hGap i hi) (hSample i hi) Y hIndep hMeas hBdd (fun t ht ↦ hMean t (by
          have hmem : t ∈ Finset.range (superEpochOffsetNat τNat r) := by
            rw [← biUnion_superEpochSlotsSet]
            exact Finset.mem_biUnion.mpr ⟨i, hi_Icc, ht⟩
          exact Finset.mem_range.mp hmem))
    refine (Finset.sum_le_sum hPerSup).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ ↦ ?_)).trans
      (sum_stationary_logb2_le_bc M N hr (Nat.one_le_cast.mpr hτ) (Nat.cast_nonneg S0) hT_cum)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
    have hτ1 : (1 : ℝ) ≤ (τNat : ℝ) := Nat.one_le_cast.mpr hτ
    have hlog0 : 0 ≤ Real.logb 2 (superEpochDuration (τNat : ℝ) i) :=
      Real.logb_nonneg (by norm_num) (by rw [superEpochDuration_def]; nlinarith)
    have hexp := exp_one_sub_two_pos
    positivity
  have hChange := sum_changingSuperEpoch_stochasticRegret_le_sqrt P τNat r hτ hT_cum hμ hEr hκ
    (rAct := rPol) (fun _ _ t _ ↦ hK_seq t) (fun _ _ t _ ↦ (hkStar_seq t).isFeasibleConfig)
    (fun _ _ t _ j ↦ integral_nonneg (fun ω ↦
      (epochBroadcastDynamicReward_mem_Icc Y hBdd K_seq hK_seq τNat S0 Tx hM hS0 t j ω).1))
  exact add_le_add hStat hChange

/-- **End-to-end Theorem 2 for `epochBroadcastDynamicReward` at any horizon $T$** satisfying
$\tau_{\mathrm{Nat}} \sum_{i=1}^r i \le T \le \tau_{\mathrm{Nat}} \sum_{i=1}^{r+1} i$. -/
theorem theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon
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
        (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) κT +
        (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) := by
  set A := superEpochOffsetNat τNat r
  set rPol := epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0
  have hSplit : Finset.range T = Finset.range A ∪ Finset.Ico A T := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hDisj : Disjoint (Finset.range A) (Finset.Ico A T) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [dynamicStochasticExpectedRegret_def, hSplit,
    dynamicStochasticIntervalRegret_union P μ K_seq kStar_seq hDisj rPol]
  have hMain := theorem2_epochBroadcast_dynamicStochasticIntervalRegret_le P S0 Tx τNat r T
    hr hτ hM hN hS0 hT_low hμ hK_seq hkStar_seq hEr hκ hK_stat hkStar_sup hUnique hJ hGap hSample
    Y hIndep hMeas hBdd hMean
  have hTailSlot := dynamicStochasticIntervalRegret_le_mul_cap_mul_card P hμ
    (S := Finset.Ico A T) (r := rPol)
    (fun t _ ↦ hK_seq t) (fun t _ ↦ (hkStar_seq t).isFeasibleConfig)
    (fun t _ j ↦ integral_nonneg (fun ω ↦
      (epochBroadcastDynamicReward_mem_Icc Y hBdd K_seq hK_seq τNat S0 Tx hM hS0 t j ω).1))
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

/-! ### Asymptotic Order and Sub-Linearity for Epoch-Broadcast Algorithm 4 -/

private lemma tendsto_sqrt_two_mul_div_atTop_zero_bc :
    Tendsto (fun T : ℝ ↦ Real.sqrt (2 * T) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ Real.sqrt 2 * T ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt 2)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) + -1 by norm_num, Real.rpow_add hT, Real.rpow_neg_one,
    ← Real.sqrt_eq_rpow T, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma tendsto_sqrt_mul_log_two_mul_div_atTop_zero_bc :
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

private lemma tendsto_log_two_mul_div_atTop_zero_bc :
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

private lemma tendsto_rpow_mul_sqrt_two_mul_div_atTop_zero_bc {ζ : ℝ} (hζ : ζ < 1 / 2) :
    Tendsto (fun T : ℝ ↦ T ^ ζ * Real.sqrt (2 * T) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ Real.sqrt 2 * T ^ (-(1 / 2 - ζ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - ζ by linarith)).const_mul (Real.sqrt 2)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow T,
    show -(1 / 2 - ζ) = ζ + 1 / 2 + -1 by ring, Real.rpow_add hT, Real.rpow_add hT,
    Real.rpow_neg_one, div_eq_mul_inv]
  ring

/-- **End-to-end asymptotic order** $O(T^{1/2}\log T + \kappa_T T^{1/2})$ directly for
`epochBroadcastDynamicReward` over integer horizons $T \to \infty$ (`ref.tex`, lines 219 and
247). -/
theorem epochBroadcast_stochasticExpectedRegret_isBigO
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
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0)) =O[atTop]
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
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) :=
    dynamicStochasticExpectedRegret_epochBroadcastDynamicReward_nonneg P τNat S0 Tx T hM hS0
      hμ hK_seq hkStar_seq Y hIndep hMeas hBdd (fun t _ ↦ hMean t)
  let r := completedSuperEpochs τNat T
  have hUpper : dynamicStochasticExpectedRegret P μ K_seq kStar_seq T
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) ≤
    dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) (T : ℝ) (κ T) +
      (M : ℝ) * (N : ℝ) * (Real.sqrt (2 * (T : ℝ)) + 1) * (τNat : ℝ) :=
    theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon P S0 Tx τNat r T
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
          (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0)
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

/-- **End-to-end sub-linear expected dynamic regret**
$\lim_{T \to \infty} \frac{1}{T}\mathbb{E}[R(T)] = 0$ directly for `epochBroadcastDynamicReward`
whenever changing super-epoch counts obey $|\mathcal{E}_r| \le C_\kappa T^\zeta$ with
$\zeta < 1 / 2$ (`ref.tex`, lines 193, 219, and 247). -/
theorem tendsto_epochBroadcast_regret_div_atTop_zero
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
      (epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0) / (T : ℝ)) atTop (𝓝 0) := by
  have hCκ_nonneg : 0 ≤ Cκ := by
    obtain ⟨T0, hT0⟩ := (hκ.and (eventually_ge_atTop 1)).exists
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hT0.1)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT0.2) ζ)
  set MN3 : ℝ := ((M : ℝ) * (N : ℝ)) ^ 3
  set C2 : ℝ := (S0 : ℝ) * Real.logb 2 (τNat : ℝ) + 4 / (Real.exp 1 - 2)
  have hMain : Tendsto (fun T : ℝ ↦
      dynamicRegretBoundTwoSidedLog2 M N (τNat : ℝ) (S0 : ℝ) T (Cκ * T ^ ζ) / T) atTop (𝓝 0) := by
    have hStat : Tendsto (fun T : ℝ ↦
        (MN3 * (Real.sqrt (2 * T) * C2 +
          (Real.sqrt (2 * T) + 1) * (S0 : ℝ) * Real.logb 2 (2 * T) / 2)) / T) atTop (𝓝 0) := by
      have h1 := tendsto_sqrt_two_mul_div_atTop_zero_bc.const_mul (MN3 * C2)
      have h2 := tendsto_sqrt_mul_log_two_mul_div_atTop_zero_bc.const_mul
        (MN3 * (S0 : ℝ) / (2 * Real.log 2))
      have h3 := tendsto_log_two_mul_div_atTop_zero_bc.const_mul
        (MN3 * (S0 : ℝ) / (2 * Real.log 2))
      have hComb : Tendsto (fun T : ℝ ↦
          MN3 * C2 * (Real.sqrt (2 * T) / T) +
            (MN3 * (S0 : ℝ) / (2 * Real.log 2) * (Real.sqrt (2 * T) * Real.log (2 * T) / T) +
              MN3 * (S0 : ℝ) / (2 * Real.log 2) * (Real.log (2 * T) / T))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using h1.add (h2.add h3)
      refine hComb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      rw [Real.logb]; ring
    have hChg := (tendsto_rpow_mul_sqrt_two_mul_div_atTop_zero_bc hζ).const_mul
      ((M : ℝ) * (N : ℝ) * Cκ * (τNat : ℝ))
    have hComb : Tendsto (fun T : ℝ ↦
        (MN3 * (Real.sqrt (2 * T) * C2 +
          (Real.sqrt (2 * T) + 1) * (S0 : ℝ) * Real.logb 2 (2 * T) / 2)) / T +
          (M : ℝ) * (N : ℝ) * Cκ * (τNat : ℝ) * (T ^ ζ * Real.sqrt (2 * T) / T))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hStat.add hChg
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [dynamicRegretBoundTwoSidedLog2_def]; dsimp [MN3, C2]; ring
  have hTailTend : Tendsto (fun T : ℝ ↦
      ((M : ℝ) * (N : ℝ) * (Real.sqrt (2 * T) + 1) * (τNat : ℝ)) / T) atTop (𝓝 0) := by
    have h1 := (tendsto_sqrt_two_mul_div_atTop_zero_bc.add tendsto_inv_atTop_zero).const_mul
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
      (dynamicStochasticExpectedRegret_epochBroadcastDynamicReward_nonneg P τNat S0 Tx T hM hS0
        hμ hK_seq hkStar_seq Y hIndep hMeas hBdd (fun t _ ↦ hMean t))
      (Nat.cast_nonneg T))) ?_
  filter_upwards [hκ, eventually_ge_atTop τNat] with T hκT hT_ge
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hτ hT_ge)
  let r := completedSuperEpochs τNat T
  exact div_le_div_of_nonneg_right
    (theorem2_epochBroadcast_dynamicStochasticExpectedRegret_any_horizon P S0 Tx τNat r T
      (one_le_completedSuperEpochs hτ hT_ge) hτ hM hN hS0
      (superEpochOffsetNat_completedSuperEpochs_le τNat T)
      (lt_superEpochOffsetNat_completedSuperEpochs_succ hτ T).le
      hμ hK_seq hkStar_seq (hEr r) hκT (hK_stat r)
      (fun i _ hi ↦ hkStar_sup i hi) (fun i _ hi ↦ hUnique i hi) (fun i _ hi ↦ hJ i hi)
      (fun i _ hi ↦ hGap i hi) (fun i _ hi ↦ hSample i hi)
      Y hIndep hMeas hBdd (fun t _ ↦ hMean t))
    hT_pos.le

end Papers.arxiv_2101_04388
