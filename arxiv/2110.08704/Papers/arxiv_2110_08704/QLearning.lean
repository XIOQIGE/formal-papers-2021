module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Zhang, Shamik Sarkar, Arupjyoti
   Bhuyan, Sneha Kumar Kasera, Mingyue Ji, "A Q-Learning-based Approach for Distributed Beam
   Scheduling in mmWave Networks", arXiv:2110.08704 (v1), https://arxiv.org/abs/2110.08704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Probability.Quantile
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2110_08704.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributed Tabular Q-Learning for Beam Scheduling and Power Allocation

This module formalizes under standard Lean axioms the distributed Q-learning beam scheduling and
transmit-power allocation scheme for non-cooperative millimeter-wave (mmWave) cellular networks:
uniform action-space power quantization and Lipschitz payoff discretization bounds,
percentile-based interference state quantization and exact state equiprobability, per-slot rewards
and infinite-horizon discounted returns with Cesàro/Abelian average-payoff consistency, tabular
$\epsilon$-greedy action selection and Q-table updates across a scheduling block, stationary
Markov decision process (MDP) Q-Bellman contraction and Robbins–Monro synchronous Q-iteration
convergence, and per-base-station storage and per-slot execution complexity bounds.

## Main declarations

* Power quantization: `quantizedPower`, `quantizedPower_last`, `quantizedPower_succ_sub`,
  `exists_quantizedPower_abs_sub_le`, `abs_bsPayoff_update_sub_le`,
  `exists_quantizedPower_bsPayoff_abs_sub_le`.
* Interference quantization: `percentileThreshold`, `monotone_percentileThreshold`,
  `disjoint_Ioc_percentileThreshold`, `measureReal_Ioc_percentileThreshold_eq_inv`,
  `quantizeInterference`, `quantizeInterference_of_mem_Ioc`,
  `measureReal_preimage_quantizeInterference_eq_inv`.
* Rewards & returns: `slotReward`, `slotReward_eq_mul_bsPayoff`, `avgSlotReward`,
  `isMaxOn_avgSlotReward_iff_avgBSPayoff`, `discountedReturn`, `discountedReturn_eq_add_mul_succ`,
  `tendsto_one_sub_mul_discountedReturn_nhdsLT_one`.
* Tabular Q-learning & MDP convergence: `optimisticInitQ`, `maxActionQ`, `greedyAction`,
  `epsGreedyPMF`, `beamActive`, `qLearningUpdate`, `runBlockQLearning`, `qBellmanOp`,
  `contractingWith_qBellmanOp`, `optimalQTable`, `maxActionQ_optimalQTable_eq_optValue`,
  `policyValue_greedyAction_optimalQTable_eq_optValue`, `syncQIter`,
  `tendsto_syncQIter_optimalQTable`.
* Complexity bounds: `bsStorageEntries`, `sum_bsStorageEntries_eq`, `bsStorageEntries_eq_div`,
  `slotExecOps`, `slotExecOps_le_three_mul_max`.

## Source correspondence

* `arXiv:2110.08704v1`, Section III-A (`Q-learning Preliminary`): discounted return $G^{(t)}$
  (`discountedReturn`), $\epsilon$-greedy exploration (`epsGreedyPMF`), tabular Q-update
  `\label{eq: QL update 1}` (`qLearningUpdate`), stationary optimal action-state fixed point and
  Robbins–Monro step-size convergence (`qBellmanOp`, `optimalQTable`,
  `tendsto_syncQIter_optimalQTable`).
* `arXiv:2110.08704v1`, Section III-C (`Proposed Beam Scheduling and Power Allocation`): uniform
  power quantization (`quantizedPower`),
  percentile-based interference quantization and `\label{fig: interf. hist}`
  (`percentileThreshold`, `quantizeInterference`, `measureReal_Ioc_percentileThreshold_eq_inv`,
  `measureReal_preimage_quantizeInterference_eq_inv`), slot reward
  `\label{eq: BS i reward each slot}` (`slotReward`), discounted return
  `\label{eq: BS i QL expected greward}` and $\gamma \to 1^-$ average-payoff consistency
  (`tendsto_one_sub_mul_discountedReturn_nhdsLT_one`, `isMaxOn_avgSlotReward_iff_avgBSPayoff`), and
  block execution `\label{algorithm:1}` (`optimisticInitQ`, `beamActive`, `runBlockQLearning`).
* `arXiv:2110.08704v1`, Section III-C, Remarks 1–2: optimistic all-ones initialization
  (`optimisticInitQ`), storage and per-slot execution complexity (`bsStorageEntries`,
  `bsStorageEntries_eq_div`, `slotExecOps`, `slotExecOps_le_three_mul_max`), and large-$P_q$
  discretization error vanishing (`exists_quantizedPower_bsPayoff_abs_sub_le`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_08704

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Uniform Transmit-Power Quantization and Payoff Discretization Bounds -/

section PowerQuantization

/-- Uniformly quantized transmit-power level $p^a = a \cdot p^{\max} / (P_q - 1)$ indexed by
0-based discrete action `a : Fin P_q` across `[0, pMax]`. -/
noncomputable def quantizedPower (pMax : ℝ) (P_q : ℕ) (a : Fin P_q) : ℝ :=
  (a.val : ℝ) * (pMax / ((P_q : ℝ) - 1))

/-- Unfolding equation for `quantizedPower`. -/
theorem quantizedPower_def (pMax : ℝ) (P_q : ℕ) (a : Fin P_q) :
    quantizedPower pMax P_q a = (a.val : ℝ) * (pMax / ((P_q : ℝ) - 1)) := rfl

/-- The lowest discrete power index (`a.val = 0`, 1-based level $j = 1$) assigns zero power. -/
@[simp, grind =]
theorem quantizedPower_zero {pMax : ℝ} {P_q : ℕ} {a : Fin P_q} (ha : a.val = 0) :
    quantizedPower pMax P_q a = 0 := by rw [quantizedPower_def, ha, Nat.cast_zero, zero_mul]

/-- When peak power `pMax` is zero, every quantized power level vanishes. -/
@[simp, grind =]
theorem quantizedPower_zero_pMax (P_q : ℕ) (a : Fin P_q) :
    quantizedPower 0 P_q a = 0 := by simp [quantizedPower_def]

private lemma sub_one_pos_of_two_le {P_q : ℕ} (hP : 2 ≤ P_q) : (0 : ℝ) < (P_q : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (P_q : ℝ) := by exact_mod_cast hP
  linarith

/-- For $P_q \ge 2$, the highest discrete index `P_q - 1` (level $j = P_q$) equals `pMax`. -/
theorem quantizedPower_last {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) :
    quantizedPower pMax P_q ⟨P_q - 1, by omega⟩ = pMax := by
  rw [quantizedPower_def, Nat.cast_sub (by omega), Nat.cast_one]
  exact mul_div_cancel₀ pMax (sub_one_pos_of_two_le hP).ne'

/-- Every quantized power level is nonnegative when $P_q \ge 2$ and $p^{\max} \ge 0$. -/
theorem quantizedPower_nonneg {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 ≤ pMax)
    (a : Fin P_q) : 0 ≤ quantizedPower pMax P_q a :=
  mul_nonneg (Nat.cast_nonneg a.val) (div_nonneg hp (sub_one_pos_of_two_le hP).le)

/-- Every quantized power level is bounded above by `pMax` when $P_q \ge 2$ and $p^{\max} \ge 0$. -/
theorem quantizedPower_le_pMax {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 ≤ pMax)
    (a : Fin P_q) : quantizedPower pMax P_q a ≤ pMax := by
  rw [quantizedPower_def]
  have hpos := sub_one_pos_of_two_le hP
  have ha_le : (a.val : ℝ) ≤ (P_q : ℝ) - 1 := by
    have hcast : (a.val : ℝ) + 1 ≤ (P_q : ℝ) := by exact_mod_cast a.isLt
    linarith
  calc (a.val : ℝ) * (pMax / ((P_q : ℝ) - 1))
      ≤ ((P_q : ℝ) - 1) * (pMax / ((P_q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right ha_le (div_nonneg hp hpos.le)
    _ = pMax := mul_div_cancel₀ pMax hpos.ne'

/-- For $P_q \ge 2$ and $p^{\max} \ge 0$, every quantized power level belongs to `[0, pMax]`. -/
theorem quantizedPower_mem_Icc {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 ≤ pMax)
    (a : Fin P_q) : quantizedPower pMax P_q a ∈ Set.Icc 0 pMax :=
  ⟨quantizedPower_nonneg hP hp a, quantizedPower_le_pMax hP hp a⟩

/-- Uniformly quantized power is monotone nondecreasing when $P_q \ge 2$ and $p^{\max} \ge 0$. -/
theorem monotone_quantizedPower {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 ≤ pMax) :
    Monotone (quantizedPower pMax P_q) := fun _ _ hle ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (div_nonneg hp (sub_one_pos_of_two_le hP).le)

/-- Uniformly quantized power is strictly increasing when $P_q \ge 2$ and $p^{\max} > 0$. -/
theorem strictMono_quantizedPower {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 < pMax) :
    StrictMono (quantizedPower pMax P_q) := fun _ _ hlt ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (div_pos hp (sub_one_pos_of_two_le hP))

/-- Consecutive quantized power levels are separated by the constant step $p^{\max} / (P_q - 1)$. -/
theorem quantizedPower_succ_sub (pMax : ℝ) {P_q k : ℕ} (hk : k + 1 < P_q) :
    quantizedPower pMax P_q ⟨k + 1, hk⟩ -
        quantizedPower pMax P_q ⟨k, Nat.lt_of_succ_lt hk⟩ = pMax / ((P_q : ℝ) - 1) := by
  rw [quantizedPower_def, quantizedPower_def]; push_cast; ring

/-- Uniform grid approximation bound: for $P_q \ge 2$, $p^{\max} \ge 0$, and `x ∈ [0, pMax]`,
some discrete level `a : Fin P_q` lies within half a grid step $p^{\max} / (2 (P_q - 1))$ of
`x`. -/
theorem exists_quantizedPower_abs_sub_le {pMax x : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q)
    (hp : 0 ≤ pMax) (hx : x ∈ Set.Icc 0 pMax) :
    ∃ a : Fin P_q, |x - quantizedPower pMax P_q a| ≤ pMax / (2 * ((P_q : ℝ) - 1)) := by
  have hden : (0 : ℝ) < (P_q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (P_q : ℝ) := by exact_mod_cast hP
    linarith
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact ⟨⟨0, by omega⟩, by simp [le_antisymm hx.2 hx.1]⟩
  · let Δ : ℝ := pMax / ((P_q : ℝ) - 1)
    have hΔ : 0 < Δ := div_pos hp_pos hden
    let u : ℝ := x / Δ + 1 / 2
    have hu_nn : 0 ≤ u := add_nonneg (div_nonneg hx.1 hΔ.le) (by norm_num)
    have hxΔ_le : x / Δ ≤ (P_q : ℝ) - 1 := by
      have hpΔ : pMax / Δ = (P_q : ℝ) - 1 := by dsimp [Δ]; field_simp [hp_pos.ne', hden.ne']
      exact (div_le_div_of_nonneg_right hx.2 hΔ.le).trans_eq hpΔ
    refine ⟨⟨⌊u⌋₊, (Nat.floor_lt hu_nn).mpr (by dsimp [u]; linarith)⟩, ?_⟩
    have h1 : (⌊u⌋₊ : ℝ) - x / Δ ≤ 1 / 2 := by
      have hu1 := Nat.floor_le hu_nn; dsimp [u] at hu1; linarith
    have h2 : x / Δ - (⌊u⌋₊ : ℝ) ≤ 1 / 2 := by
      have hu2 := Nat.lt_floor_add_one u; dsimp [u] at hu2; linarith
    have h3 : ((⌊u⌋₊ : ℝ) - x / Δ) * Δ = (⌊u⌋₊ : ℝ) * Δ - x := by
      rw [sub_mul, div_mul_cancel₀ x hΔ.ne']
    have h4 : (x / Δ - (⌊u⌋₊ : ℝ)) * Δ = x - (⌊u⌋₊ : ℝ) * Δ := by
      rw [sub_mul, div_mul_cancel₀ x hΔ.ne']
    have hhalf : Δ / 2 = pMax / (2 * ((P_q : ℝ) - 1)) := by
      dsimp [Δ]; rw [div_div, mul_comm ((P_q : ℝ) - 1) 2]
    rw [quantizedPower_def, ← hhalf]
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 hΔ.le],
      by nlinarith [mul_le_mul_of_nonneg_right h2 hΔ.le]⟩

private lemma abs_log_one_add_mul_sub_le {g x y : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x * g) - Real.log (1 + y * g)| ≤ g * |x - y| := by
  have helper : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      Real.log (1 + v * g) - Real.log (1 + u * g) ≤ g * (v - u) := by
    intro u v hu huv
    have h1u : 0 < 1 + u * g := by nlinarith
    have h1v : 0 < 1 + v * g := by nlinarith
    rw [← Real.log_div h1v.ne' h1u.ne']
    calc Real.log ((1 + v * g) / (1 + u * g))
        ≤ (1 + v * g) / (1 + u * g) - 1 := Real.log_le_sub_one_of_pos (div_pos h1v h1u)
      _ = g * (v - u) / (1 + u * g) := by field_simp [h1u.ne']; ring
      _ ≤ g * (v - u) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg hg (sub_nonneg.mpr huv)) zero_lt_one (by nlinarith)
      _ = g * (v - u) := div_one _
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by nlinarith) (by nlinarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact helper hy hyx
  · rw [abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by nlinarith) (by nlinarith))),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact helper hx hxy

/-- Global Lipschitz bound on `[0, ∞)` for base station `i`'s payoff with respect to its own
transmit power under `Function.update`, with constant $|\alpha_i| W g_{j_i, i} + |\beta_i|$. -/
theorem abs_bsPayoff_update_sub_le {B U : Type*} [Fintype B] [DecidableEq B]
    {α β : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ} {x y : ℝ}
    (hW : 0 ≤ W) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hσ : 0 < noisePow)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |bsPayoff α β W sched linkGain noisePow i (Function.update p i x) -
        bsPayoff α β W sched linkGain noisePow i (Function.update p i y)| ≤
      (|α i| * W * equivChannelGain p linkGain noisePow (sched i) i + |β i|) * |x - y| := by
  let g := equivChannelGain p linkGain noisePow (sched i) i
  have hg_nn : 0 ≤ g := equivChannelGain_nonneg hp hg hσ (sched i) i
  rw [bsPayoff_update_self, bsPayoff_update_self]
  have hdiff : (α i * W * Real.log (1 + x * g) - β i * x) -
      (α i * W * Real.log (1 + y * g) - β i * y) =
      (α i * W) * (Real.log (1 + x * g) - Real.log (1 + y * g)) + (-β i) * (x - y) := by ring
  rw [hdiff]
  calc |(α i * W) * (Real.log (1 + x * g) - Real.log (1 + y * g)) + (-β i) * (x - y)|
      ≤ |(α i * W) * (Real.log (1 + x * g) - Real.log (1 + y * g))| + |(-β i) * (x - y)| :=
        abs_add_le _ _
    _ = |α i| * W * |Real.log (1 + x * g) - Real.log (1 + y * g)| + |β i| * |x - y| := by
        rw [abs_mul, abs_mul (α i) W, abs_of_nonneg hW, abs_mul (-β i), abs_neg]
    _ ≤ |α i| * W * (g * |x - y|) + |β i| * |x - y| := by
        gcongr; exact abs_log_one_add_mul_sub_le hg_nn hx hy
    _ = (|α i| * W * g + |β i|) * |x - y| := by ring

/-- Payoff discretization error bound: for any feasible continuous transmit power
`x ∈ [0, pMax i]` and $P_q \ge 2$, some discrete action `a : Fin P_q` achieves BS payoff within
$(|\alpha_i| W g_{j_i, i} + |\beta_i|) p_i^{\max} / (2 (P_q - 1))$ of the continuous payoff at
`x`, vanishing at rate $O(1 / P_q)$ as $P_q \to \infty$. -/
theorem exists_quantizedPower_bsPayoff_abs_sub_le {B U : Type*} [Fintype B] [DecidableEq B]
    {α β : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p pMax : B → ℝ} {P_q : ℕ} {x : ℝ}
    (hP : 2 ≤ P_q) (hW : 0 ≤ W) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hσ : 0 < noisePow) (hx : x ∈ Set.Icc 0 (pMax i)) :
    ∃ a : Fin P_q,
      |bsPayoff α β W sched linkGain noisePow i (Function.update p i x) -
          bsPayoff α β W sched linkGain noisePow i
            (Function.update p i (quantizedPower (pMax i) P_q a))| ≤
        (|α i| * W * equivChannelGain p linkGain noisePow (sched i) i + |β i|) *
          pMax i / (2 * ((P_q : ℝ) - 1)) := by
  have hpMax : 0 ≤ pMax i := hx.1.trans hx.2
  obtain ⟨a, ha⟩ := exists_quantizedPower_abs_sub_le hP hpMax hx
  have hL_nn : 0 ≤ |α i| * W * equivChannelGain p linkGain noisePow (sched i) i + |β i| :=
    add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hW)
      (equivChannelGain_nonneg hp hg hσ (sched i) i)) (abs_nonneg _)
  refine ⟨a, ?_⟩
  calc |bsPayoff α β W sched linkGain noisePow i (Function.update p i x) -
          bsPayoff α β W sched linkGain noisePow i
            (Function.update p i (quantizedPower (pMax i) P_q a))|
      ≤ (|α i| * W * equivChannelGain p linkGain noisePow (sched i) i + |β i|) *
          |x - quantizedPower (pMax i) P_q a| :=
        abs_bsPayoff_update_sub_le hW hp hg hσ hx.1 (quantizedPower_nonneg hP hpMax a)
    _ ≤ (|α i| * W * equivChannelGain p linkGain noisePow (sched i) i + |β i|) *
          (pMax i / (2 * ((P_q : ℝ) - 1))) := mul_le_mul_of_nonneg_left ha hL_nn
    _ = _ := (mul_div_assoc _ _ _).symm

end PowerQuantization

/-! ### Percentile-Based Interference State Quantization and Exact Equiprobability -/

section InterferenceQuantization

/-- Percentile threshold grid $I_k$ ($k \in \{0, \dots, I_q\}$) of a received-interference
distribution `μ` over `[iMin, iMax]`, with endpoints $I_0 = I^{\min}$, $I_{I_q} = I^{\max}$, and
interior thresholds $I_k = F_\mu^{-1}(k / I_q)$. -/
noncomputable def percentileThreshold (μ : MeasureTheory.Measure ℝ) (iMin iMax : ℝ)
    (I_q : ℕ) (k : Fin (I_q + 1)) : ℝ :=
  if k.val = 0 then iMin else if k.val = I_q then iMax else μ.quantile ((k.val : ℝ) / (I_q : ℝ))

/-- Unfolding equation for `percentileThreshold`. -/
theorem percentileThreshold_def (μ : MeasureTheory.Measure ℝ) (iMin iMax : ℝ)
    (I_q : ℕ) (k : Fin (I_q + 1)) :
    percentileThreshold μ iMin iMax I_q k =
      if k.val = 0 then iMin
      else if k.val = I_q then iMax else μ.quantile ((k.val : ℝ) / (I_q : ℝ)) := rfl

/-- The lower boundary threshold `k = 0` equals `iMin`. -/
@[simp, grind =]
theorem percentileThreshold_zero (μ : MeasureTheory.Measure ℝ) (iMin iMax : ℝ) (I_q : ℕ) :
    percentileThreshold μ iMin iMax I_q 0 = iMin := rfl

/-- For `I_q ≠ 0`, the upper boundary threshold `Fin.last I_q` equals `iMax`. -/
@[simp, grind =]
theorem percentileThreshold_last (μ : MeasureTheory.Measure ℝ) (iMin iMax : ℝ)
    {I_q : ℕ} [NeZero I_q] :
    percentileThreshold μ iMin iMax I_q (Fin.last I_q) = iMax := by
  rw [percentileThreshold_def]; simp [Fin.val_last, NeZero.ne I_q]

/-- At strictly interior indices `0 < k < I_q`, `percentileThreshold` equals
`μ.quantile (k / I_q)`. -/
theorem percentileThreshold_of_pos_of_lt (μ : MeasureTheory.Measure ℝ) (iMin iMax : ℝ)
    {I_q : ℕ} {k : Fin (I_q + 1)} (hk0 : 0 < k.val) (hkI : k.val < I_q) :
    percentileThreshold μ iMin iMax I_q k = μ.quantile ((k.val : ℝ) / (I_q : ℝ)) := by
  rw [percentileThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hkI.ne]

private lemma ae_mem_Icc_of_measure_eq_one {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] {iMin iMax : ℝ}
    (hsupp : μ (Set.Icc iMin iMax) = 1) : ∀ᵐ x ∂μ, x ∈ Set.Icc iMin iMax := by
  rw [ae_iff]; change μ (Set.Icc iMin iMax)ᶜ = 0
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp

/-- Every percentile threshold lies in `[iMin, iMax]` when `μ` is supported on `[iMin, iMax]`. -/
theorem percentileThreshold_mem_Icc {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] {iMin iMax : ℝ} {I_q : ℕ}
    (hi : iMin ≤ iMax) (hsupp : μ (Set.Icc iMin iMax) = 1) (k : Fin (I_q + 1)) :
    percentileThreshold μ iMin iMax I_q k ∈ Set.Icc iMin iMax := by
  rw [percentileThreshold_def]
  split_ifs with hk0 hkI
  · exact ⟨le_rfl, hi⟩
  · exact ⟨hi, le_rfl⟩
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hk_lt : k.val < I_q := by omega
    have hI_pos : (0 : ℝ) < (I_q : ℝ) := Nat.cast_pos.mpr (hk_pos.trans hk_lt)
    exact Set.ordConnected_Icc.quantile_mem (ae_mem_Icc_of_measure_eq_one hsupp)
      (div_pos (Nat.cast_pos.mpr hk_pos) hI_pos) ((div_lt_one hI_pos).mpr (Nat.cast_lt.mpr hk_lt))

/-- Monotonicity of `percentileThreshold` when `μ` is supported on `[iMin, iMax]`. -/
theorem monotone_percentileThreshold {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] {iMin iMax : ℝ} {I_q : ℕ}
    (hi : iMin ≤ iMax) (hsupp : μ (Set.Icc iMin iMax) = 1) :
    Monotone (percentileThreshold μ iMin iMax I_q) := by
  intro j k hjk
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · by_cases hj0 : j.val = 0
    · rw [percentileThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
      exact (percentileThreshold_mem_Icc hi hsupp k).1
    · by_cases hkI : k.val = I_q
      · have hk_eq : percentileThreshold μ iMin iMax I_q k = iMax := by
          rw [percentileThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_left_iff.mpr fun h ↦ absurd hkI h]
        rw [hk_eq]
        exact (percentileThreshold_mem_Icc hi hsupp j).2
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hk_lt : k.val < I_q := by omega
        have hj_lt : j.val < I_q := by omega
        have hI_pos : (0 : ℝ) < (I_q : ℝ) := Nat.cast_pos.mpr (hj_pos.trans hj_lt)
        rw [percentileThreshold_of_pos_of_lt μ iMin iMax hj_pos hj_lt,
          percentileThreshold_of_pos_of_lt μ iMin iMax (by omega) hk_lt]
        exact μ.monotoneOn_quantile
          ⟨div_pos (Nat.cast_pos.mpr hj_pos) hI_pos,
            (div_lt_one hI_pos).mpr (Nat.cast_lt.mpr hj_lt)⟩
          ⟨div_pos (Nat.cast_pos.mpr (by omega)) hI_pos,
            (div_lt_one hI_pos).mpr (Nat.cast_lt.mpr hk_lt)⟩
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hI_pos.le)

/-- Half-open quantization cells of any monotone threshold grid are pairwise disjoint. -/
theorem disjoint_Ioc_of_monotone {I_q : ℕ} {thresholds : Fin (I_q + 1) → ℝ}
    (hmono : Monotone thresholds) {s s' : Fin I_q} (hne : s ≠ s') :
    Disjoint (Set.Ioc (thresholds s.castSucc) (thresholds s.succ))
      (Set.Ioc (thresholds s'.castSucc) (thresholds s'.succ)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hx.2.trans (hmono (by rw [Fin.le_def]; exact hlt))) hx'.1
  · exact not_lt_of_ge (hx'.2.trans (hmono (by rw [Fin.le_def]; exact hgt))) hx.1

/-- Distinct quantized interference states have disjoint percentile intervals `(I_s, I_{s+1}]`. -/
theorem disjoint_Ioc_percentileThreshold {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] {iMin iMax : ℝ} {I_q : ℕ}
    (hi : iMin ≤ iMax) (hsupp : μ (Set.Icc iMin iMax) = 1) {s s' : Fin I_q} (hne : s ≠ s') :
    Disjoint
      (Set.Ioc (percentileThreshold μ iMin iMax I_q s.castSucc)
        (percentileThreshold μ iMin iMax I_q s.succ))
      (Set.Ioc (percentileThreshold μ iMin iMax I_q s'.castSucc)
        (percentileThreshold μ iMin iMax I_q s'.succ)) :=
  disjoint_Ioc_of_monotone (monotone_percentileThreshold hi hsupp) hne

/-- For an atomless probability measure `μ` supported on `[iMin, iMax]`, `cdf μ` evaluated at
`percentileThreshold μ iMin iMax I_q k` equals `k / I_q`. -/
theorem cdf_percentileThreshold {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ]
    {iMin iMax : ℝ} {I_q : ℕ} [NeZero I_q]
    (hsupp : μ (Set.Icc iMin iMax) = 1) (k : Fin (I_q + 1)) :
    ProbabilityTheory.cdf μ (percentileThreshold μ iMin iMax I_q k) =
      (k.val : ℝ) / (I_q : ℝ) := by
  have hae := ae_mem_Icc_of_measure_eq_one hsupp
  rw [percentileThreshold_def]
  split_ifs with hk0 hkI
  · rw [hk0, Nat.cast_zero, zero_div]
    refine μ.cdf_eq_zero_of_measure_Iio_eq_zero ?_
    have hcompl : μ (Set.Icc iMin iMax)ᶜ = 0 :=
      (prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp
    exact measure_mono_null (t := (Set.Icc iMin iMax)ᶜ)
      (fun x hx hmem ↦ not_le_of_gt hx hmem.1) hcompl
  · rw [hkI, div_self (Nat.cast_ne_zero.mpr (NeZero.ne I_q))]
    exact μ.cdf_eq_one_of_ae_le (hae.mono fun _ hx ↦ hx.2)
  · have hI_pos : (0 : ℝ) < (I_q : ℝ) := Nat.cast_pos.mpr (NeZero.pos I_q)
    exact μ.cdf_quantile_of_noAtoms
      (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hI_pos)
      ((div_lt_one hI_pos).mpr (Nat.cast_lt.mpr (by omega)))

/-- Exact equiprobability of percentile quantization intervals: for every atomless probability
measure `μ` supported on `[iMin, iMax]` with `iMin ≤ iMax`, every cell `(I_s, I_{s+1}]` has
probability `1 / I_q`. -/
theorem measureReal_Ioc_percentileThreshold_eq_inv {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ]
    {iMin iMax : ℝ} {I_q : ℕ} (hi : iMin ≤ iMax) (hsupp : μ (Set.Icc iMin iMax) = 1)
    (s : Fin I_q) :
    μ.real (Set.Ioc (percentileThreshold μ iMin iMax I_q s.castSucc)
      (percentileThreshold μ iMin iMax I_q s.succ)) = (I_q : ℝ)⁻¹ := by
  have : NeZero I_q := ⟨s.pos.ne'⟩
  have hle : percentileThreshold μ iMin iMax I_q s.castSucc ≤
      percentileThreshold μ iMin iMax I_q s.succ :=
    monotone_percentileThreshold hi hsupp (Fin.castSucc_le_succ s)
  rw [μ.measureReal_Ioc_eq_cdf_sub hle, cdf_percentileThreshold hsupp s.succ,
    cdf_percentileThreshold hsupp s.castSucc, Fin.val_succ, Fin.val_castSucc]
  have hI_ne : (I_q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.pos.ne'
  push_cast; field_simp [hI_ne]; ring

/-- Discrete interference-state observation mapper: returns state `s : Fin I_q` when `x` falls
in `(thresholds s.castSucc, thresholds s.succ]`, clamping `x ≤ thresholds 0` to `0` and
`x > thresholds (Fin.last I_q)` to `I_q - 1`. -/
noncomputable def quantizeInterference {I_q : ℕ} [NeZero I_q]
    (thresholds : Fin (I_q + 1) → ℝ) (x : ℝ) : Fin I_q := by
  classical
  exact if x ≤ thresholds 0 then 0
    else if h : ∃ s : Fin I_q, x ∈ Set.Ioc (thresholds s.castSucc) (thresholds s.succ) then
      h.choose
    else ⟨I_q - 1, Nat.sub_lt (NeZero.pos I_q) zero_lt_one⟩

/-- Unfolding characterization of `quantizeInterference`. -/
theorem quantizeInterference_def {I_q : ℕ} [NeZero I_q]
    (thresholds : Fin (I_q + 1) → ℝ) (x : ℝ) :
    quantizeInterference thresholds x = by
      classical
      exact if x ≤ thresholds 0 then 0
        else if h : ∃ s : Fin I_q, x ∈ Set.Ioc (thresholds s.castSucc) (thresholds s.succ) then
          h.choose
        else ⟨I_q - 1, Nat.sub_lt (NeZero.pos I_q) zero_lt_one⟩ := rfl

/-- Values at or below `thresholds 0` clamp to state `0`. -/
@[simp, grind =]
theorem quantizeInterference_of_le_zero {I_q : ℕ} [NeZero I_q]
    (thresholds : Fin (I_q + 1) → ℝ) {x : ℝ} (hx : x ≤ thresholds 0) :
    quantizeInterference thresholds x = 0 := by
  classical
  rw [quantizeInterference_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- For monotone `thresholds`, values strictly above `thresholds (Fin.last I_q)` clamp to
`I_q - 1`. -/
theorem quantizeInterference_of_last_lt {I_q : ℕ} [NeZero I_q]
    {thresholds : Fin (I_q + 1) → ℝ} (hmono : Monotone thresholds) {x : ℝ}
    (hx : thresholds (Fin.last I_q) < x) :
    quantizeInterference thresholds x = ⟨I_q - 1, Nat.sub_lt (NeZero.pos I_q) zero_lt_one⟩ := by
  classical
  have hnot_le : ¬ x ≤ thresholds 0 :=
    not_le_of_gt ((hmono (Fin.zero_le (Fin.last I_q))).trans_lt hx)
  have hnot_ex : ¬ ∃ s : Fin I_q, x ∈ Set.Ioc (thresholds s.castSucc) (thresholds s.succ) := by
    rintro ⟨s, hs⟩
    exact not_lt_of_ge (hs.2.trans (hmono (Fin.le_last s.succ))) hx
  rw [quantizeInterference_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le,
    dite_eq_right_of_eq_false (eq_false hnot_ex)]

/-- Unique cell decoding: for monotone `thresholds`, membership of `x` in
`(thresholds s.castSucc, thresholds s.succ]` implies `quantizeInterference thresholds x = s`. -/
theorem quantizeInterference_of_mem_Ioc {I_q : ℕ} [NeZero I_q]
    {thresholds : Fin (I_q + 1) → ℝ} (hmono : Monotone thresholds) {s : Fin I_q} {x : ℝ}
    (hx : x ∈ Set.Ioc (thresholds s.castSucc) (thresholds s.succ)) :
    quantizeInterference thresholds x = s := by
  classical
  have hnot_le : ¬ x ≤ thresholds 0 :=
    not_le_of_gt ((hmono (Fin.zero_le s.castSucc)).trans_lt hx.1)
  have hex : ∃ s' : Fin I_q, x ∈ Set.Ioc (thresholds s'.castSucc) (thresholds s'.succ) := ⟨s, hx⟩
  rw [quantizeInterference_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le,
    dite_eq_left_of_eq_true (eq_true hex)]
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_Ioc_of_monotone hmono hne) hex.choose_spec hx

private lemma iUnion_Ioc_eq_Ioc_of_monotone :
    ∀ {n : ℕ} {thresholds : Fin (n + 1) → ℝ}, Monotone thresholds →
      (⋃ s : Fin n, Set.Ioc (thresholds s.castSucc) (thresholds s.succ)) =
        Set.Ioc (thresholds 0) (thresholds (Fin.last n))
  | 0, thresholds, _ => by simp [Fin.last]
  | n + 1, thresholds, hmono => by
    have hprev := iUnion_Ioc_eq_Ioc_of_monotone (n := n)
      (thresholds := fun k ↦ thresholds k.castSucc)
      (fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab))
    have hsplit : (⋃ s : Fin (n + 1), Set.Ioc (thresholds s.castSucc) (thresholds s.succ)) =
        (⋃ s : Fin n, Set.Ioc (thresholds s.castSucc.castSucc) (thresholds s.castSucc.succ)) ∪
          Set.Ioc (thresholds (Fin.last n).castSucc) (thresholds (Fin.last n).succ) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨s, hs⟩
        by_cases hlast : s = Fin.last n
        · subst hlast; exact Or.inr hs
        · have hlt : s.val < n :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) (Fin.val_ne_of_ne hlast)
          let k : Fin n := ⟨s.val, hlt⟩
          have hk : k.castSucc = s := Fin.ext rfl
          exact Or.inl ⟨k, hk ▸ hs⟩
      · rintro (⟨k, hk⟩ | h)
        · exact ⟨k.castSucc, hk⟩
        · exact ⟨Fin.last n, h⟩
    have hstep : ∀ k : Fin n, thresholds k.succ.castSucc = thresholds k.castSucc.succ := fun _ ↦ rfl
    have hprev' :
        (⋃ s : Fin n, Set.Ioc (thresholds s.castSucc.castSucc) (thresholds s.castSucc.succ)) =
          Set.Ioc (thresholds 0) (thresholds (Fin.last n).castSucc) := by
      simpa [hstep] using hprev
    rw [hsplit, hprev', Fin.succ_last]
    exact Set.Ioc_union_Ioc_eq_Ioc
      (hmono (Fin.zero_le (Fin.last n).castSucc)) (hmono (Fin.le_last (Fin.last n).castSucc))

/-- Exact state-visit equiprobability under `quantizeInterference`: for an atomless probability
measure `μ` supported on `[iMin, iMax]` with `iMin ≤ iMax`, every discrete state `s : Fin I_q`
has preimage probability `1 / I_q`. -/
theorem measureReal_preimage_quantizeInterference_eq_inv {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ]
    {iMin iMax : ℝ} {I_q : ℕ} [NeZero I_q]
    (hi : iMin ≤ iMax) (hsupp : μ (Set.Icc iMin iMax) = 1) (s : Fin I_q) :
    μ.real (quantizeInterference (percentileThreshold μ iMin iMax I_q) ⁻¹' {s}) =
      (I_q : ℝ)⁻¹ := by
  let T := percentileThreshold μ iMin iMax I_q
  have hmono : Monotone T := monotone_percentileThreshold hi hsupp
  have hIoc_union : (⋃ s' : Fin I_q, Set.Ioc (T s'.castSucc) (T s'.succ)) = Set.Ioc iMin iMax := by
    simpa [T, percentileThreshold_zero, percentileThreshold_last] using
      iUnion_Ioc_eq_Ioc_of_monotone hmono
  have hcompl_Icc : μ (Set.Icc iMin iMax)ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp
  have hcompl_Ioc : μ (Set.Ioc iMin iMax)ᶜ = 0 := by
    have hsub : (Set.Ioc iMin iMax)ᶜ ⊆ (Set.Icc iMin iMax)ᶜ ∪ {iMin} := by
      intro x hx
      by_cases hmem : x ∈ Set.Icc iMin iMax
      · right
        exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt fun h ↦ hx ⟨h, hmem.2⟩) hmem.1)
      · exact Or.inl hmem
    exact measure_mono_null hsub (measure_union_null hcompl_Icc (measure_singleton iMin))
  have hae_eq :
      (quantizeInterference T ⁻¹' {s} : Set ℝ) =ᵐ[μ] Set.Ioc (T s.castSucc) (T s.succ) := by
    filter_upwards [ae_iff.mpr hcompl_Ioc] with x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hq
      rw [← hIoc_union, Set.mem_iUnion] at hx
      obtain ⟨s', hs'⟩ := hx
      rwa [← hq, quantizeInterference_of_mem_Ioc hmono hs']
    · exact quantizeInterference_of_mem_Ioc hmono
  rw [measureReal_congr hae_eq]
  exact measureReal_Ioc_percentileThreshold_eq_inv hi hsupp s

end InterferenceQuantization

/-! ### Slot Reward, Discounted Return, and Average-Payoff Consistency -/

section RewardAndReturn

variable {B U : Type*} [Fintype B]

/-- Immediate slot reward $r_i = \alpha_i (T_s W \log(1 + \mathrm{SINR}_{j_i, i})) -
\beta_i (T_s p_i)$ received by base station `i` in a slot of duration `T_s`. -/
noncomputable def slotReward (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) : ℝ :=
  α i * (T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) - β i * (T_s * p i)

/-- Unfolding equation for `slotReward`. -/
theorem slotReward_def (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    slotReward α β T_s W sched linkGain noisePow i p =
      α i * (T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
        β i * (T_s * p i) := rfl

/-- Immediate slot reward equals slot duration `T_s` times per-second `bsPayoff`. -/
theorem slotReward_eq_mul_bsPayoff (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    slotReward α β T_s W sched linkGain noisePow i p =
      T_s * bsPayoff α β W sched linkGain noisePow i p := by
  rw [slotReward_def, mul_bsPayoff_eq]

@[simp, grind =]
theorem slotReward_zero_slotDuration (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    slotReward α β 0 W sched linkGain noisePow i p = 0 := by
  rw [slotReward_eq_mul_bsPayoff, zero_mul]

@[simp, grind =]
theorem slotReward_one_slotDuration (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    slotReward α β 1 W sched linkGain noisePow i p =
      bsPayoff α β W sched linkGain noisePow i p := by rw [slotReward_eq_mul_bsPayoff, one_mul]

@[simp, grind =]
theorem slotReward_zero_power (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) :
    slotReward α β T_s W sched linkGain noisePow i 0 = 0 := by
  rw [slotReward_eq_mul_bsPayoff, bsPayoff_zero_power, mul_zero]

/-- Finite-horizon time-averaged slot reward $\frac{1}{T} \sum_{t=0}^{T-1} r_i^{(t)}$ of base
station `i` over `T` slots. -/
noncomputable def avgSlotReward (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, slotReward α β T_s W sched linkGain noisePow i (pSeq t)) / (T : ℝ)

/-- Unfolding equation for `avgSlotReward`. -/
theorem avgSlotReward_def (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) :
    avgSlotReward α β T_s W sched linkGain noisePow pSeq i T =
      (∑ t ∈ Finset.range T, slotReward α β T_s W sched linkGain noisePow i (pSeq t)) /
        (T : ℝ) := rfl

@[simp, grind =]
theorem avgSlotReward_zero_horizon (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) :
    avgSlotReward α β T_s W sched linkGain noisePow pSeq i 0 = 0 := by simp [avgSlotReward_def]

/-- Finite-horizon average slot reward equals `T_s` times `avgBSPayoff`. -/
theorem avgSlotReward_eq_mul_avgBSPayoff (α β : B → ℝ) (T_s W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) :
    avgSlotReward α β T_s W sched linkGain noisePow pSeq i T =
      T_s * avgBSPayoff α β W sched linkGain noisePow pSeq i T := by
  rw [avgSlotReward_def, avgBSPayoff_def]
  simp_rw [slotReward_eq_mul_bsPayoff, ← Finset.mul_sum, mul_div_assoc]

/-- For $T_s > 0$, maximizing finite-horizon average slot reward over any trajectory constraint set
`S` is equivalent to maximizing `avgBSPayoff`. -/
theorem isMaxOn_avgSlotReward_iff_avgBSPayoff {α β : B → ℝ} {T_s W : ℝ}
    (hTs : 0 < T_s) (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (S : Set (ℕ → B → ℝ)) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) :
    IsMaxOn (fun q ↦ avgSlotReward α β T_s W sched linkGain noisePow q i T) S pSeq ↔
      IsMaxOn (fun q ↦ avgBSPayoff α β W sched linkGain noisePow q i T) S pSeq := by
  simp only [isMaxOn_iff, avgSlotReward_eq_mul_avgBSPayoff, mul_le_mul_iff_right₀ hTs]

/-- Infinite-horizon discounted return $G^{(t)} = \sum_{k=0}^\infty \gamma^k r^{(t + k + 1)}$
starting after time step `t` with discount factor `γ`. -/
noncomputable def discountedReturn (γ : ℝ) (r : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' k : ℕ, γ ^ k * r (t + k + 1)

/-- Unfolding equation for `discountedReturn`. -/
theorem discountedReturn_def (γ : ℝ) (r : ℕ → ℝ) (t : ℕ) :
    discountedReturn γ r t = ∑' k : ℕ, γ ^ k * r (t + k + 1) := rfl

/-- At zero discount factor $\gamma = 0$, `discountedReturn` reduces to `r (t + 1)`. -/
@[simp, grind =]
theorem discountedReturn_zero_discount (r : ℕ → ℝ) (t : ℕ) :
    discountedReturn 0 r t = r (t + 1) := by
  rw [discountedReturn_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- The identically zero reward stream has zero discounted return. -/
@[simp, grind =]
theorem discountedReturn_zero_reward (γ : ℝ) (t : ℕ) : discountedReturn γ 0 t = 0 := by
  simp [discountedReturn_def]

/-- Discounted return of a constant reward `c` for $\gamma \in [0, 1)$ equals $c / (1 - \gamma)$. -/
theorem discountedReturn_const {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (t : ℕ) :
    discountedReturn γ (fun _ ↦ c) t = c / (1 - γ) := by
  rw [discountedReturn_def, tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]

/-- Summability of the discounted reward series whenever `r` is bounded and $\gamma \in [0, 1)$. -/
theorem summable_discountedReturn_of_bdd {γ M : ℝ} {r : ℕ → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : ∀ n, |r n| ≤ M) (t : ℕ) :
    Summable (fun k : ℕ ↦ γ ^ k * r (t + k + 1)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  exact mul_le_mul_of_nonneg_left (hr (t + k + 1)) (pow_nonneg hγ₀ k)

/-- Uniform envelope $|G^{(t)}| \le M / (1 - \gamma)$ for bounded rewards $|r(n)| \le M$. -/
theorem abs_discountedReturn_le {γ M : ℝ} {r : ℕ → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : ∀ n, |r n| ≤ M) (t : ℕ) :
    |discountedReturn γ r t| ≤ M / (1 - γ) := by
  rw [discountedReturn_def, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, γ ^ k * r (t + k + 1)‖
      ≤ ∑' k : ℕ, ‖γ ^ k * r (t + k + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_discountedReturn_of_bdd hγ₀ hγ₁ hr t).norm
    _ ≤ ∑' k : ℕ, γ ^ k * M := by
        refine ((summable_discountedReturn_of_bdd hγ₀ hγ₁ hr t).norm).tsum_le_tsum
          (fun k ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
        exact mul_le_mul_of_nonneg_left (hr (t + k + 1)) (pow_nonneg hγ₀ k)
    _ = M / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]

/-- Recursive Bellman shift $G^{(t)} = r^{(t+1)} + \gamma G^{(t+1)}$ for bounded rewards. -/
theorem discountedReturn_eq_add_mul_succ {γ M : ℝ} {r : ℕ → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hr : ∀ n, |r n| ≤ M) (t : ℕ) :
    discountedReturn γ r t = r (t + 1) + γ * discountedReturn γ r (t + 1) := by
  rw [discountedReturn_def, discountedReturn_def,
    (summable_discountedReturn_of_bdd hγ₀ hγ₁ hr t).tsum_eq_zero_add]
  have hshift : (fun k : ℕ ↦ γ ^ (k + 1) * r (t + (k + 1) + 1)) =
      fun k : ℕ ↦ γ * (γ ^ k * r (t + 1 + k + 1)) := by
    ext k; have hidx : t + (k + 1) + 1 = t + 1 + k + 1 := by omega
    rw [hidx, pow_succ', mul_assoc]
  rw [pow_zero, one_mul, add_zero, hshift, tsum_mul_left]

private lemma sum_pow_mul_eq_one_sub_mul_add {b : ℕ → ℝ} (γ : ℝ) : ∀ N : ℕ,
    ∑ k ∈ Finset.range N, γ ^ k * b k =
      (1 - γ) * (∑ k ∈ Finset.range N, γ ^ k * ∑ j ∈ Finset.range (k + 1), b j) +
        γ ^ N * ∑ j ∈ Finset.range N, b j
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ N, Finset.sum_range_succ b N,
      sum_pow_mul_eq_one_sub_mul_add γ N]; ring

private lemma summable_pow_mul_partialSum_of_bdd {γ B : ℝ} {b : ℕ → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hb : ∀ k, |b k| ≤ B) :
    Summable (fun k : ℕ ↦ γ ^ k * ∑ j ∈ Finset.range (k + 1), b j) := by
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ₀]
  have hmaj : Summable (fun k : ℕ ↦ B * (((k : ℝ) + 1) * γ ^ k)) :=
    (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.add
      (summable_geometric_of_lt_one hγ₀ hγ₁)).mul_left B).congr fun k ↦ by ring
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  have hpart : |∑ j ∈ Finset.range (k + 1), b j| ≤ ((k : ℕ) + 1 : ℝ) * B := by
    calc |∑ j ∈ Finset.range (k + 1), b j|
        ≤ ∑ j ∈ Finset.range (k + 1), |b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), B := Finset.sum_le_sum fun j _ ↦ hb j
      _ = ((k : ℕ) + 1 : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  calc γ ^ k * |∑ j ∈ Finset.range (k + 1), b j|
      ≤ γ ^ k * (((k : ℝ) + 1) * B) := mul_le_mul_of_nonneg_left hpart (pow_nonneg hγ₀ k)
    _ = B * (((k : ℝ) + 1) * γ ^ k) := by ring

private lemma tsum_succ_mul_geometric_of_lt_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * γ ^ k = 1 / (1 - γ) ^ 2 := by
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ₀]
  have hadd : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * γ ^ k)
      (γ / (1 - γ) ^ 2 + (1 - γ)⁻¹) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_lt_one hγ₀ hγ₁)).congr_fun fun k ↦ by push_cast; ring
  rw [hadd.tsum_eq]; field_simp [sub_ne_zero.mpr hγ₁.ne']; ring

/-- Abelian Cesàro consistency between discounted returns and long-term average rewards: if `r` is
bounded and $\frac{1}{N} \sum_{k=0}^{N-1} r(t + k + 1) \to \bar{r}$, then
$(1 - \gamma) G^{(t)} \to \bar{r}$ as $\gamma \to 1^-$. -/
theorem tendsto_one_sub_mul_discountedReturn_nhdsLT_one {M rBar : ℝ} {r : ℕ → ℝ} {t : ℕ}
    (hr : ∀ n, |r n| ≤ M)
    (hcesaro : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, r (t + k + 1)) / (N : ℝ))
      atTop (𝓝 rBar)) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * discountedReturn γ r t) (𝓝[<] 1) (𝓝 rBar) := by
  let b : ℕ → ℝ := fun k ↦ r (t + k + 1) - rBar
  let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, b j
  let B : ℝ := M + |rBar|
  have hb : ∀ k, |b k| ≤ B := fun k ↦ (abs_sub _ _).trans (add_le_add (hr _) le_rfl)
  have hS_zero : Tendsto (fun k : ℕ ↦ S (k + 1) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsub := (hcesaro.comp (tendsto_add_atTop_nat 1)).sub_const rBar
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    dsimp [S, b]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ rBar hk_ne]
  have habp : ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
      (1 - γ) * discountedReturn γ r t - rBar = (1 - γ) ^ 2 * ∑' k : ℕ, γ ^ k * S (k + 1) := by
    intro γ hγ₀ hγ₁
    have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ₀]
    have hsum_r := summable_discountedReturn_of_bdd hγ₀ hγ₁ hr t
    have hsum_c : Summable (fun k : ℕ ↦ γ ^ k * rBar) :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right rBar
    have hsum_b : Summable (fun k : ℕ ↦ γ ^ k * b k) :=
      (hsum_r.sub hsum_c).congr fun k ↦ by dsimp [b]; ring
    have hsum_S : Summable (fun k : ℕ ↦ γ ^ k * S (k + 1)) :=
      summable_pow_mul_partialSum_of_bdd hγ₀ hγ₁ hb
    have htail_zero : Tendsto (fun N : ℕ ↦ γ ^ N * S N) atTop (𝓝 0) := by
      have hN_zero : Tendsto (fun N : ℕ ↦ B * ((N : ℝ) * γ ^ N)) atTop (𝓝 0) := by
        simpa using
          ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero).const_mul B
      refine squeeze_zero_norm (fun N ↦ ?_) hN_zero
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
      have hSN : |S N| ≤ (N : ℝ) * B := by
        calc |S N| ≤ ∑ j ∈ Finset.range N, |b j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range N, B := Finset.sum_le_sum fun j _ ↦ hb j
          _ = (N : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
      calc γ ^ N * |S N| ≤ γ ^ N * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left hSN (pow_nonneg hγ₀ N)
        _ = B * ((N : ℝ) * γ ^ N) := by ring
    have heq_tsum : ∑' k : ℕ, γ ^ k * b k = (1 - γ) * ∑' k : ℕ, γ ^ k * S (k + 1) := by
      have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, γ ^ k * b k)
          atTop (𝓝 (∑' k : ℕ, γ ^ k * b k)) := hsum_b.hasSum.tendsto_sum_nat
      have hlim_rhs := (hsum_S.hasSum.tendsto_sum_nat.const_mul (1 - γ)).add htail_zero
      have hcongr : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, γ ^ k * b k) =
          fun N : ℕ ↦ (1 - γ) * (∑ k ∈ Finset.range N, γ ^ k * S (k + 1)) + γ ^ N * S N := by
        ext N; exact sum_pow_mul_eq_one_sub_mul_add γ N
      rw [hcongr] at hlim_lhs
      simpa using tendsto_nhds_unique hlim_lhs hlim_rhs
    have hb_eval : ∑' k : ℕ, γ ^ k * b k = discountedReturn γ r t - rBar / (1 - γ) := by
      have hsub_fn :
          (fun k : ℕ ↦ γ ^ k * b k) = fun k : ℕ ↦ γ ^ k * r (t + k + 1) - γ ^ k * rBar := by
        ext k; dsimp [b]; ring
      rw [hsub_fn, hsum_r.tsum_sub hsum_c, ← discountedReturn_def, tsum_mul_right,
        tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]
    calc (1 - γ) * discountedReturn γ r t - rBar
        = (1 - γ) * (discountedReturn γ r t - rBar / (1 - γ)) := by
            field_simp [sub_ne_zero.mpr hγ₁.ne']
      _ = (1 - γ) * ∑' k : ℕ, γ ^ k * b k := by rw [hb_eval]
      _ = (1 - γ) ^ 2 * ∑' k : ℕ, γ ^ k * S (k + 1) := by rw [heq_tsum]; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hS_zero (ε / 2) hε2
  let C_K : ℝ := ∑ k ∈ Finset.range K, |S (k + 1)|
  have hhead_lim : Tendsto (fun γ : ℝ ↦ (1 - γ) ^ 2 * C_K) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ ↦ (1 - γ) ^ 2 * C_K) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hhead_lim.eventually (gt_mem_nhds hε2)] with γ hγ hhead
  have hγ₀ : 0 ≤ γ := hγ.1.le
  have hγ₁ : γ < 1 := hγ.2
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [Real.dist_eq, habp hγ₀ hγ₁, abs_mul, abs_of_pos (sq_pos_of_pos h1γ_pos)]
  have hsum_S := summable_pow_mul_partialSum_of_bdd hγ₀ hγ₁ hb
  rw [← hsum_S.sum_add_tsum_nat_add K]
  have hhead_bound : |∑ k ∈ Finset.range K, γ ^ k * S (k + 1)| ≤ C_K := by
    calc |∑ k ∈ Finset.range K, γ ^ k * S (k + 1)|
        ≤ ∑ k ∈ Finset.range K, |γ ^ k * S (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, |S (k + 1)| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hγ₀ hγ₁.le)
  have hsum_succ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * γ ^ k) := by
    have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ₀]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.add
      (summable_geometric_of_lt_one hγ₀ hγ₁)).congr fun k ↦ by push_cast; ring
  have htail_bound : |∑' m : ℕ, γ ^ (m + K) * S (m + K + 1)| ≤ (ε / 2) / (1 - γ) ^ 2 := by
    have htail_sum := (summable_nat_add_iff K).mpr hsum_S
    have htail_maj := ((summable_nat_add_iff K).mpr hsum_succ).mul_left (ε / 2)
    calc |∑' m : ℕ, γ ^ (m + K) * S (m + K + 1)|
        ≤ ∑' m : ℕ, ‖γ ^ (m + K) * S (m + K + 1)‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' m : ℕ, (ε / 2) * (((m + K + 1 : ℕ) : ℝ) * γ ^ (m + K)) := by
          refine htail_sum.norm.tsum_le_tsum (fun m ↦ ?_) htail_maj
          have hKm_pos : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have hSm : |S (m + K + 1)| ≤ (ε / 2) * ((m + K + 1 : ℕ) : ℝ) := by
            have hdiv := (hK (m + K) (Nat.le_add_left K m)).le
            rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hKm_pos, div_le_iff₀ hKm_pos] at hdiv
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ (m + K))]
          calc γ ^ (m + K) * |S (m + K + 1)|
              ≤ γ ^ (m + K) * ((ε / 2) * ((m + K + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hSm (pow_nonneg hγ₀ (m + K))
            _ = (ε / 2) * (((m + K + 1 : ℕ) : ℝ) * γ ^ (m + K)) := by ring
      _ = (ε / 2) * ∑' m : ℕ, ((m + K + 1 : ℕ) : ℝ) * γ ^ (m + K) := tsum_mul_left
      _ ≤ (ε / 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * γ ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ hε2.le
          rw [← hsum_succ.sum_add_tsum_nat_add K]
          linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range K) ↦
            mul_nonneg (Nat.cast_nonneg (k + 1)) (pow_nonneg hγ₀ k))]
      _ = (ε / 2) / (1 - γ) ^ 2 := by rw [tsum_succ_mul_geometric_of_lt_one hγ₀ hγ₁, mul_one_div]
  calc (1 - γ) ^ 2 *
        |(∑ k ∈ Finset.range K, γ ^ k * S (k + 1)) + ∑' m : ℕ, γ ^ (m + K) * S (m + K + 1)|
      ≤ (1 - γ) ^ 2 *
          (|∑ k ∈ Finset.range K, γ ^ k * S (k + 1)| + |∑' m : ℕ, γ ^ (m + K) * S (m + K + 1)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ ≤ (1 - γ) ^ 2 * (C_K + (ε / 2) / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hhead_bound htail_bound) (sq_nonneg _)
    _ = (1 - γ) ^ 2 * C_K + ε / 2 := by rw [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos h1γ_pos).ne']
    _ < ε := by linarith

end RewardAndReturn

/-! ### Tabular Q-Learning Update, Epsilon-Greedy Exploration, and MDP Fixed Point -/

section TabularQLearning

/-- All-ones optimistic initial Q-table $Q(a, s) = 1$ for all `(a, s) ∈ Fin P_q × Fin I_q`. -/
def optimisticInitQ (P_q I_q : ℕ) : Fin P_q → Fin I_q → ℝ := fun _ _ ↦ 1

/-- Unfolding equation for `optimisticInitQ`. -/
theorem optimisticInitQ_def (P_q I_q : ℕ) : optimisticInitQ P_q I_q = fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem optimisticInitQ_apply (P_q I_q : ℕ) (a : Fin P_q) (s : Fin I_q) :
    optimisticInitQ P_q I_q a s = 1 := rfl

/-- Maximum action-value $\max_{a \in \mathcal{A}} Q(a, s)$ at state `s` over `Fin P_q`. -/
noncomputable def maxActionQ {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q a s)

/-- Unfolding equation for `maxActionQ`. -/
theorem maxActionQ_def {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) :
    maxActionQ Q s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q a s) := rfl

/-- Every action value `Q a s` is bounded above by `maxActionQ Q s`. -/
theorem le_maxActionQ {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (a : Fin P_q) (s : Fin I_q) :
    Q a s ≤ maxActionQ Q s := Finset.le_sup' (fun b ↦ Q b s) (Finset.mem_univ a)

/-- Upper-bound universal property of `maxActionQ`. -/
@[simp, grind =]
theorem maxActionQ_le_iff {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) (c : ℝ) :
    maxActionQ Q s ≤ c ↔ ∀ a : Fin P_q, Q a s ≤ c := by
  rw [maxActionQ_def, Finset.sup'_le_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_true_left]

@[simp, grind =]
theorem maxActionQ_optimisticInitQ {P_q I_q : ℕ} [NeZero P_q] (s : Fin I_q) :
    maxActionQ (optimisticInitQ P_q I_q) s = 1 :=
  le_antisymm ((maxActionQ_le_iff _ _ _).mpr fun _ ↦ le_rfl)
    (le_maxActionQ (optimisticInitQ P_q I_q) 0 s)

/-- On the finite nonempty action space `Fin P_q`, the maximum `maxActionQ Q s` is attained. -/
theorem exists_eq_maxActionQ {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) : ∃ a : Fin P_q, Q a s = maxActionQ Q s :=
  let ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q a s)
  ⟨a, ha.symm⟩

/-- Pointwise non-expansiveness of `maxActionQ` at state `s`. -/
theorem abs_maxActionQ_sub_le {P_q I_q : ℕ} [NeZero P_q]
    (Q₁ Q₂ : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) :
    |maxActionQ Q₁ s - maxActionQ Q₂ s| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |Q₁ a s - Q₂ a s|) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |Q₁ a s - Q₂ a s|)
  have h1 : maxActionQ Q₁ s ≤ maxActionQ Q₂ s + M := (maxActionQ_le_iff _ _ _).mpr fun a ↦ by
    have hd : |Q₁ a s - Q₂ a s| ≤ M :=
      Finset.le_sup' (fun b ↦ |Q₁ b s - Q₂ b s|) (Finset.mem_univ a)
    linarith [le_abs_self (Q₁ a s - Q₂ a s), le_maxActionQ Q₂ a s]
  have h2 : maxActionQ Q₂ s ≤ maxActionQ Q₁ s + M := (maxActionQ_le_iff _ _ _).mpr fun a ↦ by
    have hd : |Q₁ a s - Q₂ a s| ≤ M :=
      Finset.le_sup' (fun b ↦ |Q₁ b s - Q₂ b s|) (Finset.mem_univ a)
    rw [abs_sub_comm] at hd
    linarith [le_abs_self (Q₂ a s - Q₁ a s), le_maxActionQ Q₁ a s]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Supremum-norm non-expansiveness `|maxActionQ Q₁ s - maxActionQ Q₂ s| ≤ ‖Q₁ - Q₂‖`. -/
theorem abs_maxActionQ_sub_le_norm {P_q I_q : ℕ} [NeZero P_q]
    (Q₁ Q₂ : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) :
    |maxActionQ Q₁ s - maxActionQ Q₂ s| ≤ ‖Q₁ - Q₂‖ := by
  refine (abs_maxActionQ_sub_le Q₁ Q₂ s).trans (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
  simpa [Real.norm_eq_abs] using
    (norm_le_pi_norm ((Q₁ - Q₂) a) s).trans (norm_le_pi_norm (Q₁ - Q₂) a)

/-- Canonical greedy action selector $\hat{a}(s) \in \arg\max_{a \in \mathrm{Fin}\,P_q} Q(a, s)$. -/
noncomputable def greedyAction {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) : Fin P_q := (exists_eq_maxActionQ Q s).choose

/-- Unfolding equation for `greedyAction`. -/
theorem greedyAction_def {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) :
    greedyAction Q s = (exists_eq_maxActionQ Q s).choose := rfl

/-- Evaluating `Q` at `greedyAction Q s` attains `maxActionQ Q s`. -/
theorem Q_greedyAction_eq_maxActionQ {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (s : Fin I_q) :
    Q (greedyAction Q s) s = maxActionQ Q s := (exists_eq_maxActionQ Q s).choose_spec

/-- Every discrete power action has action-value at most that of `greedyAction Q s`. -/
theorem le_Q_greedyAction {P_q I_q : ℕ} [NeZero P_q]
    (Q : Fin P_q → Fin I_q → ℝ) (a : Fin P_q) (s : Fin I_q) : Q a s ≤ Q (greedyAction Q s) s := by
  rw [Q_greedyAction_eq_maxActionQ Q s]; exact le_maxActionQ Q a s

lemma sum_epsGreedyWeights_eq_one {P_q : ℕ} [NeZero P_q]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy : Fin P_q) :
    ∑ a : Fin P_q, ENNReal.ofReal ((if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ)) = 1 := by
  have hP_pos : (0 : ℝ) < (P_q : ℝ) := Nat.cast_pos.mpr (NeZero.pos P_q)
  have hnn : ∀ a : Fin P_q, 0 ≤ (if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ) := by
    intro a; split_ifs <;> positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ aGreedy]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ ε hP_pos.ne', sub_add_cancel, ENNReal.ofReal_one]

/-- Epsilon-greedy discrete action-selection distribution over `Fin P_q`: chooses `aGreedy` with
probability `1 - ε` and draws uniformly over `Fin P_q` with exploration rate `ε ∈ [0, 1]`. -/
noncomputable def epsGreedyPMF {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy : Fin P_q) : PMF (Fin P_q) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal ((if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ)))
    (sum_epsGreedyWeights_eq_one hε₀ hε₁ aGreedy)

/-- Unfolding equation for `epsGreedyPMF`. -/
theorem epsGreedyPMF_def {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy : Fin P_q) :
    epsGreedyPMF ε hε₀ hε₁ aGreedy =
      PMF.ofFintype
        (fun a ↦ ENNReal.ofReal ((if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ)))
        (sum_epsGreedyWeights_eq_one hε₀ hε₁ aGreedy) := rfl

@[simp, grind =]
theorem epsGreedyPMF_apply {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy a : Fin P_q) :
    epsGreedyPMF ε hε₀ hε₁ aGreedy a =
      ENNReal.ofReal ((if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ)) := rfl

theorem epsGreedyPMF_toReal_apply {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy a : Fin P_q) :
    (epsGreedyPMF ε hε₀ hε₁ aGreedy a).toReal =
      (if a = aGreedy then 1 - ε else 0) + ε / (P_q : ℝ) := by
  rw [epsGreedyPMF_apply, ENNReal.toReal_ofReal]
  have hdiv : 0 ≤ ε / (P_q : ℝ) := div_nonneg hε₀ (Nat.cast_nonneg P_q)
  split_ifs <;> linarith

/-- Under `epsGreedyPMF`, the greedy action `aGreedy` has selection probability
$1 - \epsilon + \epsilon / P_q$. -/
theorem epsGreedyPMF_toReal_self {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (aGreedy : Fin P_q) :
    (epsGreedyPMF ε hε₀ hε₁ aGreedy aGreedy).toReal = 1 - ε + ε / (P_q : ℝ) := by
  rw [epsGreedyPMF_toReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Under `epsGreedyPMF`, every non-greedy action `a ≠ aGreedy` has probability $\epsilon / P_q$. -/
theorem epsGreedyPMF_toReal_of_ne {P_q : ℕ} [NeZero P_q]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {aGreedy a : Fin P_q} (ha : a ≠ aGreedy) :
    (epsGreedyPMF ε hε₀ hε₁ aGreedy a).toReal = ε / (P_q : ℝ) := by
  rw [epsGreedyPMF_toReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_add]

/-- Whenever $\epsilon > 0$, `epsGreedyPMF` assigns strictly positive mass to every action. -/
theorem epsGreedyPMF_apply_pos {P_q : ℕ} [NeZero P_q]
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (aGreedy a : Fin P_q) :
    0 < epsGreedyPMF ε hε.le hε₁ aGreedy a := by
  rw [epsGreedyPMF_apply, ENNReal.ofReal_pos]
  have hdiv : 0 < ε / (P_q : ℝ) := div_pos hε (Nat.cast_pos.mpr (NeZero.pos P_q))
  split_ifs <;> linarith

/-- Pure greedy specialization at $\epsilon = 0$: `epsGreedyPMF` equals `PMF.pure aGreedy`. -/
@[simp, grind =]
theorem epsGreedyPMF_zero {P_q : ℕ} [NeZero P_q] (aGreedy : Fin P_q) :
    epsGreedyPMF 0 le_rfl zero_le_one aGreedy = PMF.pure aGreedy := by
  ext a; rw [epsGreedyPMF_apply, PMF.pure_apply]; by_cases ha : a = aGreedy <;> simp [ha]

/-- Pure uniform-exploration specialization at $\epsilon = 1$: every action has probability
$1 / P_q$. -/
theorem epsGreedyPMF_one_toReal_apply {P_q : ℕ} [NeZero P_q] (aGreedy a : Fin P_q) :
    (epsGreedyPMF 1 zero_le_one le_rfl aGreedy a).toReal = (P_q : ℝ)⁻¹ := by
  rw [epsGreedyPMF_toReal_apply]; split_ifs <;> simp [one_div]

/-- Directional beam-generation predicate: a base station generates a beam towards its scheduled
user equipment if and only if its transmit power `p` is nonzero. -/
def beamActive (p : ℝ) : Prop := p ≠ 0

/-- Unfolding characterization of `beamActive`. -/
theorem beamActive_def (p : ℝ) : beamActive p ↔ p ≠ 0 := Iff.rfl

@[simp, grind =]
theorem beamActive_iff (p : ℝ) : beamActive p ↔ p ≠ 0 := Iff.rfl

theorem not_beamActive_zero : ¬ beamActive 0 := not_not.mpr rfl

/-- Under uniform power quantization with $P_q \ge 2$ and $p^{\max} > 0$, a beam is generated if
and only if the selected discrete action `a` is nonzero. -/
theorem beamActive_quantizedPower_iff {pMax : ℝ} {P_q : ℕ} (hP : 2 ≤ P_q) (hp : 0 < pMax)
    (a : Fin P_q) : beamActive (quantizedPower pMax P_q a) ↔ a.val ≠ 0 := by
  have hden : (0 : ℝ) < (P_q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (P_q : ℝ) := by exact_mod_cast hP
    linarith
  rw [beamActive_iff, quantizedPower_def, mul_ne_zero_iff, and_iff_left (div_pos hp hden).ne',
    Nat.cast_ne_zero]

/-- Single-step off-policy tabular Q-learning update: updates `(a_t, s_t)` toward
$r_t + \gamma \max_a Q(a, s_{\mathrm{next}})$ with learning rate `lr`, leaving all other pairs
unchanged. -/
noncomputable def qLearningUpdate {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a_t : Fin P_q) (s_t : Fin I_q) (r_t : ℝ)
    (s_next : Fin I_q) : Fin P_q → Fin I_q → ℝ := fun a s ↦
  if a = a_t ∧ s = s_t then (1 - lr) * Q a_t s_t + lr * (r_t + γ * maxActionQ Q s_next) else Q a s

/-- Unfolding equation for `qLearningUpdate`. -/
theorem qLearningUpdate_def {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a_t : Fin P_q) (s_t : Fin I_q) (r_t : ℝ)
    (s_next : Fin I_q) :
    qLearningUpdate lr γ Q a_t s_t r_t s_next = fun a s ↦
      if a = a_t ∧ s = s_t then (1 - lr) * Q a_t s_t + lr * (r_t + γ * maxActionQ Q s_next)
      else Q a s := rfl

/-- At `(a_t, s_t)`, `qLearningUpdate` computes `(1 - lr) * Q a_t s_t + lr * (r_t + γ * max Q)`. -/
@[simp, grind =]
theorem qLearningUpdate_self {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a_t : Fin P_q) (s_t : Fin I_q) (r_t : ℝ)
    (s_next : Fin I_q) :
    qLearningUpdate lr γ Q a_t s_t r_t s_next a_t s_t =
      (1 - lr) * Q a_t s_t + lr * (r_t + γ * maxActionQ Q s_next) := by simp [qLearningUpdate_def]

/-- At any `(a, s) ≠ (a_t, s_t)`, `qLearningUpdate` leaves `Q a s` unchanged. -/
@[simp, grind =]
theorem qLearningUpdate_of_ne {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) {a_t a : Fin P_q} {s_t s : Fin I_q} (r_t : ℝ)
    (s_next : Fin I_q) (hne : (a, s) ≠ (a_t, s_t)) :
    qLearningUpdate lr γ Q a_t s_t r_t s_next a s = Q a s := by
  rw [qLearningUpdate_def]
  change (if a = a_t ∧ s = s_t then _ else Q a s) = Q a s
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨rfl, rfl⟩; exact absurd rfl hne

/-- At zero learning rate `lr = 0`, `qLearningUpdate` acts as the identity on `Q`. -/
@[simp, grind =]
theorem qLearningUpdate_zero_lr {P_q I_q : ℕ} [NeZero P_q] (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a_t : Fin P_q) (s_t : Fin I_q) (r_t : ℝ) (s_next : Fin I_q) :
    qLearningUpdate 0 γ Q a_t s_t r_t s_next = Q := by
  ext a s; by_cases h : (a, s) = (a_t, s_t)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- At unit learning rate `lr = 1`, `qLearningUpdate` overwrites `Q a_t s_t` with the target. -/
theorem qLearningUpdate_one_lr_self {P_q I_q : ℕ} [NeZero P_q] (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a_t : Fin P_q) (s_t : Fin I_q) (r_t : ℝ) (s_next : Fin I_q) :
    qLearningUpdate 1 γ Q a_t s_t r_t s_next a_t s_t = r_t + γ * maxActionQ Q s_next := by simp

/-- Envelope preservation of `qLearningUpdate`: for `lr ∈ [0, 1]`, `γ ∈ [0, 1)`, and `|r_t| ≤ M`,
any Q-table bounded in magnitude by `M / (1 - γ)` remains so after an update. -/
theorem abs_qLearningUpdate_le {P_q I_q : ℕ} [NeZero P_q] {lr γ M : ℝ}
    {Q : Fin P_q → Fin I_q → ℝ} (hlr₀ : 0 ≤ lr) (hlr₁ : lr ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r_t : ℝ} (hr : |r_t| ≤ M)
    (hQ : ∀ a s, |Q a s| ≤ M / (1 - γ))
    (a_t : Fin P_q) (s_t s_next : Fin I_q) (a : Fin P_q) (s : Fin I_q) :
    |qLearningUpdate lr γ Q a_t s_t r_t s_next a s| ≤ M / (1 - γ) := by
  by_cases h : (a, s) = (a_t, s_t)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [qLearningUpdate_self]
    have hmax : |maxActionQ Q s_next| ≤ M / (1 - γ) := by
      obtain ⟨aBest, haBest⟩ := exists_eq_maxActionQ Q s_next; rw [← haBest]; exact hQ aBest s_next
    have htarg : |r_t + γ * maxActionQ Q s_next| ≤ M / (1 - γ) := by
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
      calc |r_t + γ * maxActionQ Q s_next| ≤ |r_t| + |γ * maxActionQ Q s_next| := abs_add_le _ _
        _ = |r_t| + γ * |maxActionQ Q s_next| := by rw [abs_mul, abs_of_nonneg hγ₀]
        _ ≤ M + γ * (M / (1 - γ)) := add_le_add hr (mul_le_mul_of_nonneg_left hmax hγ₀)
        _ = M / (1 - γ) := by field_simp [h1γ.ne']; ring
    calc |(1 - lr) * Q a s + lr * (r_t + γ * maxActionQ Q s_next)|
        ≤ |(1 - lr) * Q a s| + |lr * (r_t + γ * maxActionQ Q s_next)| := abs_add_le _ _
      _ = (1 - lr) * |Q a s| + lr * |r_t + γ * maxActionQ Q s_next| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlr₁), abs_of_nonneg hlr₀]
      _ ≤ (1 - lr) * (M / (1 - γ)) + lr * (M / (1 - γ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hQ a s) (sub_nonneg.mpr hlr₁))
            (mul_le_mul_of_nonneg_left htarg hlr₀)
      _ = M / (1 - γ) := by ring
  · rw [qLearningUpdate_of_ne lr γ Q r_t s_next h]; exact hQ a s

/-- Block-level Q-learning execution iterating `qLearningUpdate` over a block of `N_b` slots from
initial Q-table `Q₀` along trajectory `(aSeq, sSeq, rSeq)`. -/
noncomputable def runBlockQLearning {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q₀ : Fin P_q → Fin I_q → ℝ) (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q)
    (rSeq : ℕ → ℝ) (N_b : ℕ) : Fin P_q → Fin I_q → ℝ :=
  (List.range N_b).foldl
    (fun Q t ↦ qLearningUpdate lr γ Q (aSeq t) (sSeq t) (rSeq t) (sSeq (t + 1))) Q₀

/-- Unfolding equation for `runBlockQLearning`. -/
theorem runBlockQLearning_def {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q₀ : Fin P_q → Fin I_q → ℝ) (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q)
    (rSeq : ℕ → ℝ) (N_b : ℕ) :
    runBlockQLearning lr γ Q₀ aSeq sSeq rSeq N_b =
      (List.range N_b).foldl
        (fun Q t ↦ qLearningUpdate lr γ Q (aSeq t) (sSeq t) (rSeq t) (sSeq (t + 1))) Q₀ := rfl

@[simp, grind =]
theorem runBlockQLearning_zero {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q₀ : Fin P_q → Fin I_q → ℝ) (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q) (rSeq : ℕ → ℝ) :
    runBlockQLearning lr γ Q₀ aSeq sSeq rSeq 0 = Q₀ := rfl

@[simp, grind =]
theorem runBlockQLearning_succ {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q₀ : Fin P_q → Fin I_q → ℝ) (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q)
    (rSeq : ℕ → ℝ) (t : ℕ) :
    runBlockQLearning lr γ Q₀ aSeq sSeq rSeq (t + 1) =
      qLearningUpdate lr γ (runBlockQLearning lr γ Q₀ aSeq sSeq rSeq t)
        (aSeq t) (sSeq t) (rSeq t) (sSeq (t + 1)) := by
  simp [runBlockQLearning_def, List.range_succ]

/-- Unvisited `(a, s)` pairs retain their initial Q-value across `N_b` block iterations. -/
theorem runBlockQLearning_of_forall_ne {P_q I_q : ℕ} [NeZero P_q] (lr γ : ℝ)
    (Q₀ : Fin P_q → Fin I_q → ℝ) (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q)
    (rSeq : ℕ → ℝ) {N_b : ℕ} {a : Fin P_q} {s : Fin I_q}
    (hunvisited : ∀ t < N_b, (a, s) ≠ (aSeq t, sSeq t)) :
    runBlockQLearning lr γ Q₀ aSeq sSeq rSeq N_b a s = Q₀ a s := by
  induction N_b with
  | zero => rfl
  | succ t ih =>
    rw [runBlockQLearning_succ, qLearningUpdate_of_ne _ _ _ _ _ (hunvisited t (Nat.lt_succ_self t))]
    exact ih fun k hk ↦ hunvisited k (Nat.lt_succ_of_lt hk)

/-- Block-level Q-table envelope preservation across `N_b` slots of `runBlockQLearning`. -/
theorem abs_runBlockQLearning_le {P_q I_q : ℕ} [NeZero P_q] {lr γ M : ℝ}
    (hlr₀ : 0 ≤ lr) (hlr₁ : lr ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q₀ : Fin P_q → Fin I_q → ℝ} (hQ₀ : ∀ a s, |Q₀ a s| ≤ M / (1 - γ))
    (aSeq : ℕ → Fin P_q) (sSeq : ℕ → Fin I_q) {rSeq : ℕ → ℝ} (hr : ∀ t, |rSeq t| ≤ M)
    (N_b : ℕ) (a : Fin P_q) (s : Fin I_q) :
    |runBlockQLearning lr γ Q₀ aSeq sSeq rSeq N_b a s| ≤ M / (1 - γ) := by
  induction N_b generalizing a s with
  | zero => exact hQ₀ a s
  | succ t ih =>
    rw [runBlockQLearning_succ]; exact abs_qLearningUpdate_le hlr₀ hlr₁ hγ₀ hγ₁ (hr t) ih _ _ _ a s

/-- Stationary finite-MDP action-state Bellman operator
$(F Q)(a, s) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max_{a'} Q(a', s')$. -/
noncomputable def qBellmanOp {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) : Fin P_q → Fin I_q → ℝ :=
  fun a s ↦ r s a + γ * ∑ s' : Fin I_q, (P s a s').toReal * maxActionQ Q s'

/-- Unfolding equation for `qBellmanOp`. -/
theorem qBellmanOp_def {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) :
    qBellmanOp P r γ Q =
      fun a s ↦ r s a + γ * ∑ s' : Fin I_q, (P s a s').toReal * maxActionQ Q s' := rfl

@[simp, grind =]
theorem qBellmanOp_apply {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a : Fin P_q) (s : Fin I_q) :
    qBellmanOp P r γ Q a s = r s a + γ * ∑ s' : Fin I_q, (P s a s').toReal * maxActionQ Q s' := rfl

@[simp, grind =]
theorem qBellmanOp_zero_discount {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) : qBellmanOp P r 0 Q = fun a s ↦ r s a := by ext a s; simp

/-- Averaging `qLearningUpdate` at `(a, s)` against `P s a` yields the expected Q-Bellman
convex update `(1 - lr) * Q a s + lr * qBellmanOp P r γ Q a s`. -/
theorem sum_toReal_qLearningUpdate_self_eq {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (lr γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a : Fin P_q) (s : Fin I_q) :
    ∑ s' : Fin I_q, (P s a s').toReal * qLearningUpdate lr γ Q a s (r s a) s' a s =
      (1 - lr) * Q a s + lr * qBellmanOp P r γ Q a s := by
  simp only [qLearningUpdate_self, qBellmanOp_apply]
  have hlin : (fun s' : Fin I_q ↦
      (P s a s').toReal * ((1 - lr) * Q a s + lr * (r s a + γ * maxActionQ Q s'))) =
      fun s' : Fin I_q ↦
        (P s a s').toReal * ((1 - lr) * Q a s + lr * r s a) +
          (lr * γ) * ((P s a s').toReal * maxActionQ Q s') := by ext s'; ring
  rw [hlin, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum]
  ring

/-- Bridge between `qBellmanOp` and `ProbabilityTheory.bellmanActionVal`. -/
theorem qBellmanOp_eq_bellmanActionVal {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) (a : Fin P_q) (s : Fin I_q) :
    qBellmanOp P r γ Q a s = ProbabilityTheory.bellmanActionVal P r γ (maxActionQ Q) s a := by
  rw [qBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def]

/-- Intertwining identity between `maxActionQ`, `qBellmanOp`, and
`ProbabilityTheory.optBellmanOp`. -/
theorem maxActionQ_qBellmanOp_eq_optBellmanOp {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ) (γ : ℝ)
    (Q : Fin P_q → Fin I_q → ℝ) :
    maxActionQ (qBellmanOp P r γ Q) = ProbabilityTheory.optBellmanOp P r γ (maxActionQ Q) := by
  ext s
  rw [maxActionQ_def, ProbabilityTheory.optBellmanOp_apply]
  simp_rw [qBellmanOp_eq_bellmanActionVal]

/-- Supremum-norm Lipschitz bound `‖qBellmanOp P r γ Q₁ - qBellmanOp P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖`
for $\gamma \ge 0$. -/
theorem norm_qBellmanOp_sub_le {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : Fin P_q → Fin I_q → ℝ) :
    ‖qBellmanOp P r γ Q₁ - qBellmanOp P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun a ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, qBellmanOp_apply, qBellmanOp_apply]
  have hsub : (r s a + γ * ∑ s' : Fin I_q, (P s a s').toReal * maxActionQ Q₁ s') -
      (r s a + γ * ∑ s' : Fin I_q, (P s a s').toReal * maxActionQ Q₂ s') =
      γ * ∑ s' : Fin I_q, (P s a s').toReal * (maxActionQ Q₁ s' - maxActionQ Q₂ s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
  rw [hsub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc |∑ s' : Fin I_q, (P s a s').toReal * (maxActionQ Q₁ s' - maxActionQ Q₂ s')|
      ≤ ∑ s' : Fin I_q, |(P s a s').toReal * (maxActionQ Q₁ s' - maxActionQ Q₂ s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : Fin I_q, (P s a s').toReal * |maxActionQ Q₁ s' - maxActionQ Q₂ s'| :=
        Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ‖Q₁ - Q₂‖ :=
        (P s a).sum_toReal_mul_le Finset.univ (norm_nonneg (Q₁ - Q₂)) fun s' _ ↦
          abs_maxActionQ_sub_le_norm Q₁ Q₂ s'

/-- For $\gamma \in [0, 1)$, `qBellmanOp P r γ` is a $\gamma$-contraction on Q-tables. -/
theorem contractingWith_qBellmanOp {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qBellmanOp P r γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (qBellmanOp P r γ Q₁) (qBellmanOp P r γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_qBellmanOp_sub_le P r hγ₀ Q₁ Q₂

/-- Unique optimal action-state value table $q_*(a, s)$ of `qBellmanOp` for $\gamma \in [0, 1)$. -/
noncomputable def optimalQTable {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Fin P_q → Fin I_q → ℝ :=
  (contractingWith_qBellmanOp P r hγ₀ hγ₁).fixedPoint (qBellmanOp P r γ)

/-- Unfolding equation for `optimalQTable`. -/
theorem optimalQTable_def {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optimalQTable P r hγ₀ hγ₁ =
      (contractingWith_qBellmanOp P r hγ₀ hγ₁).fixedPoint (qBellmanOp P r γ) := rfl

/-- Bellman optimality fixed-point equation $F q_* = q_*$ for `optimalQTable`. -/
@[simp, grind =]
theorem qBellmanOp_optimalQTable {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    qBellmanOp P r γ (optimalQTable P r hγ₀ hγ₁) = optimalQTable P r hγ₀ hγ₁ :=
  (contractingWith_qBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optimalQTable` among fixed points of `qBellmanOp`. -/
theorem optimalQTable_unique {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : Fin P_q → Fin I_q → ℝ}
    (hQ : qBellmanOp P r γ Q = Q) : Q = optimalQTable P r hγ₀ hγ₁ :=
  (contractingWith_qBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hQ

/-- Maximizing `optimalQTable` over discrete actions recovers `ProbabilityTheory.optValue`. -/
theorem maxActionQ_optimalQTable_eq_optValue {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    maxActionQ (optimalQTable P r hγ₀ hγ₁) = ProbabilityTheory.optValue P r hγ₀ hγ₁ := by
  apply ProbabilityTheory.optValue_unique P r hγ₀ hγ₁
  rw [← maxActionQ_qBellmanOp_eq_optBellmanOp, qBellmanOp_optimalQTable]

/-- Selecting `greedyAction` on `optimalQTable` attains `ProbabilityTheory.optValue`. -/
theorem policyValue_greedyAction_optimalQTable_eq_optValue {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.policyValue P r hγ₀ hγ₁ (greedyAction (optimalQTable P r hγ₀ hγ₁)) =
      ProbabilityTheory.optValue P r hγ₀ hγ₁ := by
  apply ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P r hγ₀ hγ₁
  rw [ProbabilityTheory.isGreedyPolicy_iff_forall]
  intro s a
  have heval : ∀ b : Fin P_q,
      ProbabilityTheory.bellmanActionVal P r γ (ProbabilityTheory.optValue P r hγ₀ hγ₁) s b =
        optimalQTable P r hγ₀ hγ₁ b s := fun b ↦ by
    rw [← maxActionQ_optimalQTable_eq_optValue P r hγ₀ hγ₁, ← qBellmanOp_eq_bellmanActionVal,
      qBellmanOp_optimalQTable]
  rw [heval a, heval (greedyAction (optimalQTable P r hγ₀ hγ₁) s)]
  exact le_Q_greedyAction (optimalQTable P r hγ₀ hγ₁) a s

/-- Synchronous expected Q-iteration with step-size schedule `lr : ℕ → ℝ`. -/
noncomputable def syncQIter {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    (lr : ℕ → ℝ) (γ : ℝ) (Q₀ : Fin P_q → Fin I_q → ℝ) (T : ℕ) : Fin P_q → Fin I_q → ℝ :=
  (List.range T).foldl
    (fun Q t ↦ fun a s ↦ (1 - lr t) * Q a s + lr t * qBellmanOp P r γ Q a s) Q₀

/-- Unfolding equation for `syncQIter`. -/
theorem syncQIter_def {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    (lr : ℕ → ℝ) (γ : ℝ) (Q₀ : Fin P_q → Fin I_q → ℝ) (T : ℕ) :
    syncQIter P r lr γ Q₀ T =
      (List.range T).foldl
        (fun Q t ↦ fun a s ↦ (1 - lr t) * Q a s + lr t * qBellmanOp P r γ Q a s) Q₀ := rfl

@[simp, grind =]
theorem syncQIter_zero {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    (lr : ℕ → ℝ) (γ : ℝ) (Q₀ : Fin P_q → Fin I_q → ℝ) :
    syncQIter P r lr γ Q₀ 0 = Q₀ := rfl

@[simp, grind =]
theorem syncQIter_succ {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    (lr : ℕ → ℝ) (γ : ℝ) (Q₀ : Fin P_q → Fin I_q → ℝ) (t : ℕ) :
    syncQIter P r lr γ Q₀ (t + 1) = fun a s ↦
      (1 - lr t) * syncQIter P r lr γ Q₀ t a s +
        lr t * qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s := by
  simp [syncQIter_def, List.range_succ]

/-- Asymptotic convergence of synchronous Q-iteration to `optimalQTable` for any initial table
`Q₀` (including `optimisticInitQ`) under $\gamma \in [0, 1)$, Robbins–Monro step sizes `lr`, and
`lr t ≤ 1`. -/
theorem tendsto_syncQIter_optimalQTable {P_q I_q : ℕ} [NeZero P_q]
    (P : Fin I_q → Fin P_q → PMF (Fin I_q)) (r : Fin I_q → Fin P_q → ℝ)
    {lr : ℕ → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlr : ProbabilityTheory.IsRobbinsMonroStepSize lr) (hlr_le : ∀ t, lr t ≤ 1)
    (Q₀ : Fin P_q → Fin I_q → ℝ) :
    Tendsto (syncQIter P r lr γ Q₀) atTop (𝓝 (optimalQTable P r hγ₀ hγ₁)) := by
  let Qstar := optimalQTable P r hγ₀ hγ₁
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hα_rm := hlr.const_mul h1γ_pos
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation
    (u := fun t ↦ ‖syncQIter P r lr γ Q₀ t - Qstar‖) (α := fun t ↦ (1 - γ) * lr t)
    (β := fun _ ↦ 0) (γ := fun _ ↦ 0)
    (fun _ ↦ norm_nonneg _) hα_rm.nonneg (fun _ ↦ le_rfl) hα_rm.not_summable
    (Eventually.of_forall fun t ↦ by nlinarith [hlr.nonneg t, hlr_le t])
    tendsto_const_nhds summable_zero (Eventually.of_forall fun t ↦ ?_)
  rw [mul_zero, add_zero, add_zero]
  have hnn : 0 ≤ (1 - (1 - γ) * lr t) * ‖syncQIter P r lr γ Q₀ t - Qstar‖ :=
    mul_nonneg (by nlinarith [hlr.nonneg t, hlr_le t]) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hnn).mpr fun a ↦ (pi_norm_le_iff_of_nonneg hnn).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, syncQIter_succ]
  have hQstar : Qstar a s = (1 - lr t) * Qstar a s + lr t * qBellmanOp P r γ Qstar a s := by
    rw [qBellmanOp_optimalQTable]; ring
  have hdiff :
      ((1 - lr t) * syncQIter P r lr γ Q₀ t a s +
          lr t * qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s) - Qstar a s =
        (1 - lr t) * (syncQIter P r lr γ Q₀ t a s - Qstar a s) +
          lr t * (qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s -
            qBellmanOp P r γ Qstar a s) := by
    conv_lhs => rw [hQstar]
    ring
  have herr₁ : |syncQIter P r lr γ Q₀ t a s - Qstar a s| ≤ ‖syncQIter P r lr γ Q₀ t - Qstar‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((syncQIter P r lr γ Q₀ t - Qstar) a) s).trans
      (norm_le_pi_norm (syncQIter P r lr γ Q₀ t - Qstar) a)
  have herr₂ : |qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s - qBellmanOp P r γ Qstar a s| ≤
      γ * ‖syncQIter P r lr γ Q₀ t - Qstar‖ := by
    let D := qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) - qBellmanOp P r γ Qstar
    have hnorm : ‖D‖ ≤ γ * ‖syncQIter P r lr γ Q₀ t - Qstar‖ :=
      norm_qBellmanOp_sub_le P r hγ₀ (syncQIter P r lr γ Q₀ t) Qstar
    simpa [D, Real.norm_eq_abs] using
      ((norm_le_pi_norm (D a) s).trans (norm_le_pi_norm D a)).trans hnorm
  rw [hdiff]
  calc |(1 - lr t) * (syncQIter P r lr γ Q₀ t a s - Qstar a s) +
          lr t * (qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s - qBellmanOp P r γ Qstar a s)|
      ≤ |(1 - lr t) * (syncQIter P r lr γ Q₀ t a s - Qstar a s)| +
          |lr t * (qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s - qBellmanOp P r γ Qstar a s)| :=
        abs_add_le _ _
    _ = (1 - lr t) * |syncQIter P r lr γ Q₀ t a s - Qstar a s| +
          lr t * |qBellmanOp P r γ (syncQIter P r lr γ Q₀ t) a s - qBellmanOp P r γ Qstar a s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlr_le t)),
          abs_of_nonneg (hlr.nonneg t)]
    _ ≤ (1 - lr t) * ‖syncQIter P r lr γ Q₀ t - Qstar‖ +
          lr t * (γ * ‖syncQIter P r lr γ Q₀ t - Qstar‖) :=
        add_le_add (mul_le_mul_of_nonneg_left herr₁ (sub_nonneg.mpr (hlr_le t)))
          (mul_le_mul_of_nonneg_left herr₂ (hlr.nonneg t))
    _ = (1 - (1 - γ) * lr t) * ‖syncQIter P r lr γ Q₀ t - Qstar‖ := by ring

end TabularQLearning

/-! ### Storage and Per-Slot Execution Complexity -/

section Complexity

/-- Total scalar Q-table entries $|\mathcal{K}_i| P_q I_q$ stored by base station `i`. -/
noncomputable def bsStorageEntries {B U : Type*} [Fintype U]
    (servingBS : U → B) (P_q I_q : ℕ) (i : B) : ℕ :=
  (associatedUEs servingBS i).card * P_q * I_q

/-- Unfolding equation for `bsStorageEntries`. -/
theorem bsStorageEntries_def {B U : Type*} [Fintype U]
    (servingBS : U → B) (P_q I_q : ℕ) (i : B) :
    bsStorageEntries servingBS P_q I_q i = (associatedUEs servingBS i).card * P_q * I_q := rfl

@[simp, grind =]
theorem bsStorageEntries_zero_powers {B U : Type*} [Fintype U]
    (servingBS : U → B) (I_q : ℕ) (i : B) : bsStorageEntries servingBS 0 I_q i = 0 := by
  simp [bsStorageEntries_def]

@[simp, grind =]
theorem bsStorageEntries_zero_states {B U : Type*} [Fintype U]
    (servingBS : U → B) (P_q : ℕ) (i : B) : bsStorageEntries servingBS P_q 0 i = 0 := by
  simp [bsStorageEntries_def]

/-- Total Q-table entries stored across the network equals `K * P_q * I_q`. -/
theorem sum_bsStorageEntries_eq {B U : Type*} [Fintype B] [Fintype U]
    (servingBS : U → B) (P_q I_q : ℕ) :
    ∑ i : B, bsStorageEntries servingBS P_q I_q i = Fintype.card U * P_q * I_q := by
  simp_rw [bsStorageEntries_def, mul_assoc, ← Finset.sum_mul, sum_card_associatedUEs]

/-- Balanced-association per-BS storage identity: under uniform UE count, each base station
stores `Fintype.card U * P_q * I_q / Fintype.card B` entries. -/
theorem bsStorageEntries_eq_div {B U : Type*} [Fintype B] [Fintype U] [Nonempty B]
    {servingBS : U → B} {c : ℕ} (hc : ∀ i : B, (associatedUEs servingBS i).card = c)
    (P_q I_q : ℕ) (i : B) :
    bsStorageEntries servingBS P_q I_q i = Fintype.card U * P_q * I_q / Fintype.card B := by
  obtain ⟨hcard, -⟩ := card_associatedUEs_eq_div_of_const hc
  rw [bsStorageEntries_def, hc i, hcard]
  have hmul : Fintype.card B * c * P_q * I_q = c * P_q * I_q * Fintype.card B := by ring
  rw [hmul, Nat.mul_div_cancel _ Fintype.card_pos]

/-- Per-slot execution operation count `I_q + P_q + 1` of a single base station. -/
def slotExecOps (P_q I_q : ℕ) : ℕ := I_q + P_q + 1

/-- Unfolding equation for `slotExecOps`. -/
theorem slotExecOps_def (P_q I_q : ℕ) : slotExecOps P_q I_q = I_q + P_q + 1 := rfl

@[simp, grind =] theorem slotExecOps_zero_zero : slotExecOps 0 0 = 1 := rfl

/-- `max P_q I_q` is a lower bound on `slotExecOps P_q I_q`. -/
theorem max_le_slotExecOps (P_q I_q : ℕ) : max P_q I_q ≤ slotExecOps P_q I_q := by
  rw [slotExecOps_def]; omega

/-- Linear $O(\max(P_q, I_q))$ per-slot execution complexity bound: whenever
`1 ≤ max P_q I_q`, `slotExecOps P_q I_q ≤ 3 * max P_q I_q` independent of UE count. -/
theorem slotExecOps_le_three_mul_max {P_q I_q : ℕ} (h : 1 ≤ max P_q I_q) :
    slotExecOps P_q I_q ≤ 3 * max P_q I_q := by
  rw [slotExecOps_def]; have h1 := le_max_left P_q I_q; have h2 := le_max_right P_q I_q; omega

end Complexity

end Papers.arxiv_2110_08704
