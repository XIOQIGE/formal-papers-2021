module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheyda Zarandi, Hina Tabassum, "Delay
   Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems", arXiv:2101.03405
   (v1), https://arxiv.org/abs/2101.03405. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.ConvexSurrogates
public import PaperLib.Optimization.Fractional.RatioQuadTransform
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_03405.AugmentedLagrangian
public import Papers.arxiv_2101_03405.Convexification
public import Papers.arxiv_2101_03405.Decomposition
public import Papers.arxiv_2101_03405.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Algorithm 1 Auxiliary Optimality, MM Descent, and Alternating Convergence

Formalization of Step 3's closed-form auxiliary slack variable updates, Majorization-Minimization
(MM) descent for the convexified `P2` subproblem, and global alternating-minimization descent and
convergence for Algorithm 1 in Sheyda Zarandi and Hina Tabassum (*Delay
Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems*, `arXiv:2101.03405v1`).

## Main declarations

- **Closed-form auxiliary variable optimality**: `rateSurrogate_le_aux`,
  `isMaxOn_rateSurrogate_aux`, and `isMinOn_p2QuadSurrogate_aux`.
- **Inner MM descent and convergence for `P2`**: `powerWeightedDelay_ge_of_nonneg`,
  `p2_mm_step_le`, `p2_mm_antitone`, `p2_mm_tendsto`, and `exists_p2_mm_witness`.
- **Outer alternating optimization between `P1` and `P2` (Algorithm 1)**:
  `outer_alternating_step_le`, `outer_alternating_antitone`, `outer_alternating_tendsto`,
  `exists_augLag_and_alternating_witness`, and `exists_active_outer_alternating_witness`.

## Source correspondence

Formalizes Section IV (Step 3 slack-variable update and Algorithm 1) of
`minor_revision_paper.tex` (`arXiv:2101.03405v1`).

## Formalization notes

Step 3 / Algorithm 1 line 8 states `z_{u,n} = \sqrt{p^*_{u,n} h_{u,m_u,n}} / (I_{u,n} + \sigma^2)`
without recording the domain restriction `0 < net.rateSurrogateArg P Z u n` needed for
`MECNetwork.rateSurrogate` majorization; `isMaxOn_rateSurrogate_aux` proves global optimality on
that positive-argument domain.
-/

@[expose] public section

namespace Papers.arxiv_2101_03405

/-! ### Step 3 closed-form auxiliary variable optimality -/

section Step3AuxiliaryOptimality

variable {M N K U : ℕ}

/-- Pointwise optimality of `net.rateSurrogateAux P`: on `{Z | 0 < net.rateSurrogateArg P Z u n}`
for `0 ≤ P`, `net.rateSurrogateAux P` maximizes `net.rateSurrogate P · u n`. -/
theorem rateSurrogate_le_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N)
    (hArg : 0 < net.rateSurrogateArg P Z u n) :
    net.rateSurrogate P Z u n ≤ net.rateSurrogate P (net.rateSurrogateAux P) u n := by
  rw [rateSurrogate_rateSurrogateAux hNet hP u n]
  exact rateSurrogate_le hNet hP Z u n hArg

/-- Exact per-coordinate global optimality of `z* = net.rateSurrogateAux P u n` maximizing
`z ↦ Optimization.logSinrSurrogate net.bandwidth (h_{u,m_u,n} p_{u,n}) (I_{u,n}(P) + \sigma^2) z`
over the positive-SINR-argument domain `{z | 0 < 1 + quadMaxSurrogate ... z}`. -/
theorem isMaxOn_rateSurrogate_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) :
    IsMaxOn
      (fun z : ℝ ↦ Optimization.logSinrSurrogate net.bandwidth
        (net.channelGain u (net.assignedServer u) n * P u n)
        (net.powerInterference P u n + net.noisePower) z)
      {z : ℝ | 0 < 1 + Optimization.quadMaxSurrogate
        (net.channelGain u (net.assignedServer u) n * P u n)
        (net.powerInterference P u n + net.noisePower) z}
      (net.rateSurrogateAux P u n) := by
  rw [isMaxOn_iff]
  intro z hz
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  rw [rateSurrogateAux_apply, Optimization.logSinrSurrogate_quadMaxAux hs hd]
  exact Optimization.logSinrSurrogate_le hNet.bandwidth_pos.le hs hd hz

/-- Exact positive-domain global optimality of `t* = net.p2QuadAux P` minimizing
`t ↦ net.p2QuadSurrogate y P F t` over `{t : Fin U → ℝ | ∀ u, 0 < t u}`. -/
theorem isMinOn_p2QuadSurrogate_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (F : Fin U → Fin M → ℝ)
    (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    IsMinOn (fun t : Fin U → ℝ ↦ net.p2QuadSurrogate y P F t)
      {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u} (net.p2QuadAux P) := by
  rw [isMinOn_iff]
  intro t ht
  rw [p2QuadSurrogate_p2QuadAux net y P F hRate]
  exact powerWeightedDelay_le_p2QuadSurrogate hNet hy P F ht (fun u _ ↦ hRate u)

end Step3AuxiliaryOptimality

/-! ### Inner MM descent and outer alternating optimization convergence -/

section Algorithm1Convergence

variable {M N K U : ℕ}

/-- Lower bound on `MECNetwork.powerWeightedDelay` for `0 ≤ y.edgeFrac`, `0 ≤ P`, and `0 ≤ F`. -/
theorem powerWeightedDelay_ge_of_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    {F : Fin U → Fin M → ℝ} (hF : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ F u j) :
    - ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k ≤
      net.powerWeightedDelay y P F := by
  rw [powerWeightedDelay_def]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  have hBits : 0 ≤ net.offloadedBits y u := by
    rw [offloadedBits_apply]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hy u j) (hNet.taskSize_pos u).le
  have hComm : 0 ≤ net.offloadedBits y u / net.powerUserRate P u :=
    div_nonneg hBits (powerUserRate_nonneg hNet hP u)
  have hHo : 0 ≤ net.handoffDelaySum y u := by
    rw [handoffDelaySum_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hy u j) (hNet.handoffDelay_nonneg (net.assignedServer u) j)
  have hComp : 0 ≤ net.offloadCompDelay F y u := by
    rw [offloadCompDelay_apply]
    exact Finset.sum_nonneg fun j _ ↦
      div_nonneg
        (mul_nonneg (mul_nonneg (hy u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le)
        (hF u j)
  have hW : 0 ≤ net.sliceWeight k := (hNet.sliceWeight_pos k).le
  nlinarith

/-- Single-step Majorization-Minimization (MM) descent for the `P2` two-stage delay surrogate
`MECNetwork.delaySurrogate`. -/
theorem p2_mm_step_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    {pf₀ pf₁ : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)}
    (hpf₀ : pf₀ ∈ C) (hpf₁ : pf₁ ∈ C)
    (hArg₁ : ∀ u n, 0 < net.rateSurrogateArg pf₁.1 (net.rateSurrogateAux pf₀.1) u n)
    (hTot₁ : ∀ u, 0 < net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux pf₀.1) u)
    (hMin : IsMinOn
      (fun pf ↦ net.delaySurrogate y (net.p2QuadAux pf₀.1) (net.rateSurrogateAux pf₀.1)
        pf.1 pf.2)
      {pf ∈ C | (∀ u n, 0 < net.rateSurrogateArg pf.1 (net.rateSurrogateAux pf₀.1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate pf.1 (net.rateSurrogateAux pf₀.1) u}
      pf₁) :
    net.powerWeightedDelay y pf₁.1 pf₁.2 ≤ net.powerWeightedDelay y pf₀.1 pf₀.2 := by
  let t₀ := net.p2QuadAux pf₀.1
  let Z₀ := net.rateSurrogateAux pf₀.1
  have ht₀ : ∀ u, 0 < t₀ u := fun u ↦ p2QuadAux_pos net (hC_rate pf₀ hpf₀ u)
  have hArg₀ : ∀ u n, 0 < net.rateSurrogateArg pf₀.1 Z₀ u n :=
    fun u n ↦ one_add_rateSurrogateArg_aux_pos hNet (hC_P pf₀ hpf₀) u n
  have hTot₀ : ∀ u, 0 < net.totalRateSurrogate pf₀.1 Z₀ u := fun u ↦ by
    rw [totalRateSurrogate_rateSurrogateAux hNet (hC_P pf₀ hpf₀) u]
    exact hC_rate pf₀ hpf₀ u
  have hLow : net.powerWeightedDelay y pf₁.1 pf₁.2 ≤ net.delaySurrogate y t₀ Z₀ pf₁.1 pf₁.2 :=
    powerWeightedDelay_le_delaySurrogate hNet hy (hC_P pf₁ hpf₁) pf₁.2 ht₀ Z₀ hArg₁ hTot₁
  rw [isMinOn_iff] at hMin
  have hStep := hMin pf₀ ⟨hpf₀, hArg₀, hTot₀⟩
  rw [delaySurrogate_aux_eq hNet y (hC_P pf₀ hpf₀) pf₀.2 (hC_rate pf₀ hpf₀)] at hStep
  exact hLow.trans hStep

/-- Sequence Majorization-Minimization (MM) antitonicity for the `P2` two-stage delay surrogate.
-/
theorem p2_mm_antitone {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    (pf : ℕ → (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpf : ∀ m, pf m ∈ C)
    (hArg : ∀ m u n, 0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n)
    (hTot : ∀ m u, 0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u)
    (hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1))) :
    Antitone (fun m ↦ net.powerWeightedDelay y (pf m).1 (pf m).2) :=
  antitone_nat_of_succ_le fun m ↦
    p2_mm_step_le hNet hy C hC_P hC_rate (hpf m) (hpf (m + 1)) (hArg m) (hTot m) (hMin m)

/-- Convergence of the `P2` Majorization-Minimization objective sequence to its infimum when `F`
remains entrywise nonnegative. -/
theorem p2_mm_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_F : ∀ pf ∈ C, ∀ u j, 0 ≤ pf.2 u j)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    (pf : ℕ → (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpf : ∀ m, pf m ∈ C)
    (hArg : ∀ m u n, 0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n)
    (hTot : ∀ m u, 0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u)
    (hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1))) :
    Filter.Tendsto (fun m ↦ net.powerWeightedDelay y (pf m).1 (pf m).2)
      Filter.atTop (nhds (⨅ m, net.powerWeightedDelay y (pf m).1 (pf m).2)) := by
  have hAnti := p2_mm_antitone hNet hy C hC_P hC_rate pf hpf hArg hTot hMin
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact powerWeightedDelay_ge_of_nonneg hNet hy (hC_P (pf m) (hpf m)) (hC_F (pf m) (hpf m))

/-- Single outer alternating-optimization cycle between active `P1` (`net.p1FeasibleSet alloc₀`)
and active `P2` (`net.p2FeasibleSet y₁`) on `net.problemFeasibleSet` produces nonincreasing
weighted delay deviation. -/
theorem outer_alternating_step_le (net : MECNetwork M N K U)
    {alloc₀ alloc₁ : RadioComputeAlloc M N U} {y₀ y₁ : OffloadingPlan M U}
    (h₀₀ : (alloc₀, y₀) ∈ net.problemFeasibleSet)
    (h₀₁ : (alloc₀, y₁) ∈ net.problemFeasibleSet)
    (hy₁ : IsMinOn (fun y ↦ net.weightedDelayDeviation alloc₀ y)
      (net.p1FeasibleSet alloc₀) y₁)
    (halloc₁ : IsMinOn (fun alloc ↦ net.weightedDelayDeviation alloc y₁)
      (net.p2FeasibleSet y₁) alloc₁) :
    net.weightedDelayDeviation alloc₁ y₁ ≤ net.weightedDelayDeviation alloc₀ y₁ ∧
      net.weightedDelayDeviation alloc₀ y₁ ≤ net.weightedDelayDeviation alloc₀ y₀ := by
  rw [mem_problemFeasibleSet, isProblemFeasible_iff] at h₀₀ h₀₁
  rw [isMinOn_iff] at hy₁ halloc₁
  exact ⟨halloc₁ alloc₀ ⟨h₀₁.1, h₀₁.2.2⟩, hy₁ y₀ ⟨h₀₀.2.1, h₀₀.2.2⟩⟩

/-- Outer alternating optimization between active `P1` (`net.p1FeasibleSet (alloc m)`) and active
`P2` (`net.p2FeasibleSet (y (m + 1))`) generates a monotonically nonincreasing sequence of
objective values `m ↦ net.weightedDelayDeviation (alloc m) (y m)`. -/
theorem outer_alternating_antitone (net : MECNetwork M N K U)
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (halloc_min : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) :
    Antitone (fun m ↦ net.weightedDelayDeviation (alloc m) (y m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hStep := outer_alternating_step_le net (hxy m) (hxy' m) (hy_min m) (halloc_min m)
  exact hStep.1.trans hStep.2

/-- Global convergence of outer alternating optimization (`Algorithm 1`) over the active subproblem
fibers `net.p1FeasibleSet (alloc m)` and `net.p2FeasibleSet (y (m + 1))` for any well-formed
network: the monotonically nonincreasing weighted delay deviation sequence is bounded below and
converges to its infimum. -/
theorem outer_alternating_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (halloc_min : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) :
    Filter.Tendsto (fun m ↦ net.weightedDelayDeviation (alloc m) (y m))
      Filter.atTop (nhds (⨅ m, net.weightedDelayDeviation (alloc m) (y m))) := by
  have hAnti := outer_alternating_antitone net alloc y hxy hxy' hy_min halloc_min
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm := hxy m
  rw [mem_problemFeasibleSet] at hm
  exact weightedDelayDeviation_ge_of_feasible hNet hm

end Algorithm1Convergence

/-! ### Non-vacuity witness for Augmented Lagrangian and Algorithm 1 -/

section Witness

private lemma isWellFormed_twoCell {fLoc capStor hOff pMax bwQ cpuQ : ℝ}
    (hfLoc : 0 < fLoc) (hCap : 0 < capStor) (hHo : 0 ≤ hOff)
    (hpMax : 0 ≤ pMax) (hBw : 0 ≤ bwQ) (hCpu : 0 ≤ cpuQ) :
    (⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ fLoc,
      fun _ ↦ 1, fun _ ↦ capStor, fun m j ↦ if m = j then 0 else hOff, fun _ ↦ pMax,
      fun _ ↦ bwQ, fun _ ↦ cpuQ, fun _ ↦ 1, fun _ ↦ 1⟩ : MECNetwork 2 2 2 2).IsWellFormed := by
  refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ hfLoc, fun _ ↦ by norm_num, fun _ ↦ hCap,
    fun m j ↦ ?_, fun _ ↦ hpMax, fun _ ↦ hBw, fun _ ↦ hCpu, fun _ ↦ by norm_num⟩
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hHo

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user active-offloading witness demonstrating joint
non-vacuity of `IsActiveOffloadingPair`, `AugLagMultipliers.IsNonneg`,
`augLagFun_zero_eq_delaySurrogate_of_feasible`, `augLagMultiplierUpdate_isNonneg`, and strict
objective descent in `P1` under `exists_isMinOn_p1`. -/
theorem exists_augLag_and_alternating_witness :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : RadioComputeAlloc 2 2 2)
      (y0 y1 : OffloadingPlan 2 2) (mult : AugLagMultipliers 2 2 2 2),
      net.IsWellFormed ∧
      net.IsContinuousRelaxedFeasible alloc ∧
      net.IsOffloadingFeasible y0 ∧
      net.IsOffloadingFeasible y1 ∧
      net.IsActiveOffloadingPair alloc y0 ∧
      net.IsActiveOffloadingPair alloc y1 ∧
      (∀ u, 0 < net.powerUserRate alloc.power u) ∧
      (∀ u j, 0 < alloc.cpuFreq u j) ∧
      0 < y1.edgeFrac 0 0 ∧
      (mult.IsNonneg ∧ 0 < mult.c3Mult 0) ∧
      (net.augLagMultiplierUpdate mult 2 alloc).IsNonneg ∧
      net.augLagFun y1 (net.p2QuadAux alloc.power) (net.rateSurrogateAux alloc.power) 0 2
        alloc = net.powerWeightedDelay y1 alloc.power alloc.cpuFreq ∧
      net.weightedDelayDeviation alloc y1 < net.weightedDelayDeviation alloc y0 := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
      fun _ _ ↦ 1⟩
  let y0 : OffloadingPlan 2 2 := ⟨fun _ ↦ 0, fun u j ↦ if u = j then 1 else 0⟩
  let y1 : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let mult : AugLagMultipliers 2 2 2 2 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hCard : ∀ k : Fin 2, (Finset.univ.filter fun u : Fin 2 ↦ u = k).card = 1 := by decide
  have hDec : net.IsDecoupledRadioComputeFeasible alloc := by
    rw [isDecoupledRadioComputeFeasible_iff]
    refine ⟨fun j n ↦ ?_, fun u n ↦ ?_, fun u ↦ ?_, fun u n ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun u j ↦ ?_⟩
    · fin_cases j <;> fin_cases n <;> simp [net, alloc, cellUsers_def]
    · fin_cases u <;> fin_cases n <;> simp [alloc, Optimization.isBinary_iff]
    · fin_cases u <;> simp [net, alloc]
    · fin_cases u <;> fin_cases n <;> simp [alloc, net]
    · simp [net, alloc, sliceUsers_def, hCard k]; norm_num
    · simp [net, alloc, sliceUsers_def, totalEdgeCpu_def, hCard k]
    · fin_cases u <;> fin_cases j <;> simp [alloc]
  have hCont : net.IsContinuousRelaxedFeasible alloc :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc).mp hDec
  have hy0 : net.IsOffloadingFeasible y0 := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> simp [net, y0],
      fun j ↦ by fin_cases j <;> simp [net, y0],
      fun u ↦ by fin_cases u <;> simp [y0],
      fun _ ↦ by simp [y0],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y0]⟩
  have hy1 : net.IsOffloadingFeasible y1 := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, y1],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y1],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y1],
      fun _ ↦ by norm_num [y1],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y1]⟩
  have hUserRate : ∀ u : Fin 2, net.userDataRate alloc u = 1 := by
    intro u
    have hlog : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    rw [userDataRate_apply, Fin.sum_univ_two]
    fin_cases u <;> simp [subchannelRate_apply, interCellInterference_apply, cellUsers_def,
      net, alloc, hlog]
  have hCpuPos : ∀ u j : Fin 2, 0 < alloc.cpuFreq u j := fun _ _ ↦ by norm_num [alloc]
  have hAct0 : net.IsActiveOffloadingPair alloc y0 :=
    ⟨fun u _ ↦ by rw [hUserRate u]; norm_num, fun u j _ ↦ hCpuPos u j⟩
  have hAct1 : net.IsActiveOffloadingPair alloc y1 :=
    ⟨fun u _ ↦ by rw [hUserRate u]; norm_num, fun u j _ ↦ hCpuPos u j⟩
  have hMult : mult.IsNonneg := by simp [isNonneg_iff, mult]
  have hMultPos : 0 < mult.c3Mult 0 := by norm_num [mult]
  have hEdgePos : 0 < y1.edgeFrac 0 0 := by norm_num [y1]
  have hP : ∀ u n : Fin 2, 0 ≤ alloc.power u n :=
    fun u n ↦ (hCont.2.2.2.2.1 u n).1
  have hRate : ∀ u : Fin 2, 0 < net.powerUserRate alloc.power u := fun u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet hP
      (powerSubchannelRate_pos_of_pos hNet hP (n := u) (by simp [alloc]) (by simp [net]))
  have hZeroEq : net.augLagFun y1 (net.p2QuadAux alloc.power)
      (net.rateSurrogateAux alloc.power) 0 2 alloc =
      net.powerWeightedDelay y1 alloc.power alloc.cpuFreq := by
    rw [augLagFun_zero_eq_delaySurrogate_of_feasible y1 _ _ (by norm_num) hCont,
      delaySurrogate_aux_eq hNet y1 hP alloc.cpuFreq hRate]
  have hDesc : net.weightedDelayDeviation alloc y1 < net.weightedDelayDeviation alloc y0 := by
    have hVal1 : net.weightedDelayDeviation alloc y1 = 1 := by
      rw [weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]
      simp [net, y1, alloc, totalUserDelay_apply, localDelay_apply, edgeDelay_apply,
        commDelay_apply, offloadedBits_apply, handoffDelaySum_apply, offloadCompDelay_apply]
      norm_num
    have hVal0 : net.weightedDelayDeviation alloc y0 = 2 := by
      rw [weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]
      simp [net, y0, alloc, totalUserDelay_apply, localDelay_apply, edgeDelay_apply,
        commDelay_apply, offloadedBits_apply, handoffDelaySum_apply, offloadCompDelay_apply]
      norm_num
    linarith
  exact ⟨net, alloc, y0, y1, mult, hNet, hCont, hy0, hy1, hAct0, hAct1, hRate, hCpuPos,
    hEdgePos, ⟨hMult, hMultPos⟩, augLagMultiplierUpdate_isNonneg net mult 2 alloc, hZeroEq, hDesc⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user active-offloading witness demonstrating joint
non-vacuity of `outer_alternating_step_le`, `outer_alternating_antitone`, and
`outer_alternating_tendsto` on `net.p1FeasibleSet` and `net.p2FeasibleSet`, with strictly positive
edge offloading and strict descent across both the `P1` and `P2` steps. -/
theorem exists_active_outer_alternating_witness :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : ℕ → RadioComputeAlloc 2 2 2)
      (y : ℕ → OffloadingPlan 2 2),
      net.IsWellFormed ∧
      (∀ m, (alloc m, y m) ∈ net.problemFeasibleSet) ∧
      (∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet) ∧
      (∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
        (net.p1FeasibleSet (alloc m)) (y (m + 1))) ∧
      (∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
        (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) ∧
      (∀ m, 0 < (y m).edgeFrac 0 0) ∧
      net.weightedDelayDeviation (alloc 0) (y 1) < net.weightedDelayDeviation (alloc 0) (y 0) ∧
      net.weightedDelayDeviation (alloc 1) (y 1) < net.weightedDelayDeviation (alloc 0) (y 1) := by
  let net : MECNetwork 2 2 2 2 :=
    ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1 / 10,
      fun _ ↦ 1, fun _ ↦ 1 / 2, fun m j ↦ if m = j then 0 else 10, fun _ ↦ 1, fun _ ↦ 1 / 4,
      fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc₀ : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0, fun _ _ ↦ 1 / 4⟩
  let alloc₁ : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
      fun u j ↦ if u = j then 1 / 2 else 0⟩
  let y₀ : OffloadingPlan 2 2 := ⟨fun _ ↦ 3 / 4, fun u j ↦ if u = j then 1 / 4 else 0⟩
  let y₁ : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let alloc : ℕ → RadioComputeAlloc 2 2 2 := fun m ↦ if m = 0 then alloc₀ else alloc₁
  let y : ℕ → OffloadingPlan 2 2 := fun m ↦ if m = 0 then y₀ else y₁
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hSliceUsers : ∀ k : Fin 2, net.sliceUsers k = {k} := fun k ↦ by
    ext u; simp [net, mem_sliceUsers_iff]
  have hCellUsers : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u; simp [net, mem_cellUsers_iff]
  have hTotCpu : net.totalEdgeCpu = 1 := by
    rw [totalEdgeCpu_def, Fin.sum_univ_two]; norm_num [net]
  have hAlloc₀ : net.IsRadioComputeFeasible alloc₀ := by
    refine MECNetwork.IsRadioComputeFeasible.of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j n; rw [hCellUsers j,
      Finset.sum_singleton]; fin_cases j <;> fin_cases n <;> simp [alloc₀]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc₀, Optimization.isBinary_iff]
    · intro u; rw [Fin.sum_univ_two]; fin_cases u <;> simp [net, alloc₀]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc₀]
    · intro k; rw [hSliceUsers k, Finset.sum_singleton, Fin.sum_univ_two]
      fin_cases k <;> norm_num [net, alloc₀]
    · intro k; rw [hSliceUsers k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]
      fin_cases k <;> norm_num [net, alloc₀]
    · intro u j; norm_num [alloc₀]
  have hAlloc₁ : net.IsRadioComputeFeasible alloc₁ := by
    refine MECNetwork.IsRadioComputeFeasible.of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j n; rw [hCellUsers j,
      Finset.sum_singleton]; fin_cases j <;> fin_cases n <;> simp [alloc₁]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc₁, Optimization.isBinary_iff]
    · intro u; rw [Fin.sum_univ_two]; fin_cases u <;> simp [net, alloc₁]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc₁]
    · intro k; rw [hSliceUsers k, Finset.sum_singleton, Fin.sum_univ_two]
      fin_cases k <;> norm_num [net, alloc₁]
    · intro k; rw [hSliceUsers k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]
      fin_cases k <;> norm_num [net, alloc₁]
    · intro u j; fin_cases u <;> fin_cases j <;> norm_num [alloc₁]
  have hy₀ : net.IsOffloadingFeasible y₀ := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, y₀],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y₀],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₀],
      fun _ ↦ by norm_num [y₀],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y₀]⟩
  have hy₁ : net.IsOffloadingFeasible y₁ := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, y₁],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y₁],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₁],
      fun _ ↦ by norm_num [y₁],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y₁]⟩
  have hRate₀ : ∀ u : Fin 2, net.userDataRate alloc₀ u = 1 := by
    intro u
    have hlog : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    rw [userDataRate_apply, Fin.sum_univ_two]
    fin_cases u <;> simp [subchannelRate_apply, net, alloc₀, hlog]
  have hRate₁ : ∀ u : Fin 2, net.userDataRate alloc₁ u = 1 := by
    intro u
    have hEq : net.userDataRate alloc₁ u = net.userDataRate alloc₀ u := by
      simp [userDataRate_apply, subchannelRate_apply, interCellInterference_apply, alloc₀, alloc₁]
    rw [hEq, hRate₀ u]
  have hAct₀₀ : net.IsActiveOffloadingPair alloc₀ y₀ := by
    refine ⟨fun u _ ↦ by rw [hRate₀ u]; norm_num, fun u j _ ↦ by norm_num [alloc₀]⟩
  have hAct₀₁ : net.IsActiveOffloadingPair alloc₀ y₁ := by
    refine ⟨fun u _ ↦ by rw [hRate₀ u]; norm_num, fun u j _ ↦ by norm_num [alloc₀]⟩
  have hAct₁₁ : net.IsActiveOffloadingPair alloc₁ y₁ := by
    refine ⟨fun u _ ↦ by rw [hRate₁ u]; norm_num, fun u j hj ↦ ?_⟩
    fin_cases u <;> fin_cases j <;> simp [y₁, alloc₁] at hj ⊢
  have hFeas : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet := by
    rintro (_ | m)
    · rw [mem_problemFeasibleSet, isProblemFeasible_iff]
      exact ⟨hAlloc₀, hy₀, hAct₀₀⟩
    · rw [mem_problemFeasibleSet, isProblemFeasible_iff]
      exact ⟨hAlloc₁, hy₁, hAct₁₁⟩
  have hFeas' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet := by
    rintro (_ | m)
    · rw [mem_problemFeasibleSet, isProblemFeasible_iff]
      exact ⟨hAlloc₀, hy₁, hAct₀₁⟩
    · rw [mem_problemFeasibleSet, isProblemFeasible_iff]
      exact ⟨hAlloc₁, hy₁, hAct₁₁⟩
  have hConst : net.p1ConstTerm = -2 := by
    rw [p1ConstTerm_def, Fin.sum_univ_two, hSliceUsers 0, hSliceUsers 1]
    norm_num [net]
  have hLocCoeff : ∀ u : Fin 2, net.p1LocalCoeff u = 10 := by
    intro u; rw [p1LocalCoeff_apply]; norm_num [net]
  have hEdgeCoeff₀ : ∀ u j : Fin 2, net.p1EdgeCoeff alloc₀ u j = if u = j then 5 else 15 := by
    intro u j
    rw [p1EdgeCoeff_apply, hRate₀ u]
    fin_cases u <;> fin_cases j <;> norm_num [net, alloc₀]
  have hEdgeCoeff₁_diag : ∀ u : Fin 2, net.p1EdgeCoeff alloc₁ u u = 3 := by
    intro u
    rw [p1EdgeCoeff_apply, hRate₁ u]
    fin_cases u <;> norm_num [net, alloc₁]
  have hVal₀₀ : net.weightedDelayDeviation alloc₀ y₀ = 31 / 2 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLocCoeff, hEdgeCoeff₀, y₀]
    norm_num
  have hVal₀₁ : net.weightedDelayDeviation alloc₀ y₁ = 13 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLocCoeff, hEdgeCoeff₀, y₁]
    norm_num
  have hVal₁₁ : net.weightedDelayDeviation alloc₁ y₁ = 11 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLocCoeff, hEdgeCoeff₁_diag, y₁]
    norm_num
  have hMinP1₀ : IsMinOn (fun y' ↦ net.weightedDelayDeviation alloc₀ y')
      (net.p1FeasibleSet alloc₀) y₁ := by
    rw [isMinOn_iff]
    intro y' hy'
    rcases hy' with ⟨hy'Feas, _⟩
    rw [isOffloadingFeasible_iff] at hy'Feas
    rw [hVal₀₁, weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    have hCap0 := hy'Feas.2.1 0
    have hCap1 := hy'Feas.2.1 1
    rw [Fin.sum_univ_two] at hCap0 hCap1
    have hSum0 := hy'Feas.2.2.1 0
    have hSum1 := hy'Feas.2.2.1 1
    rw [Fin.sum_univ_two] at hSum0 hSum1
    have hnn00 := (hy'Feas.2.2.2.2 0 0).1
    have hnn01 := (hy'Feas.2.2.2.2 0 1).1
    have hnn10 := (hy'Feas.2.2.2.2 1 0).1
    have hnn11 := (hy'Feas.2.2.2.2 1 1).1
    simp only [Fin.sum_univ_two, hLocCoeff, hEdgeCoeff₀, ↓reduceIte, Fin.reduceEq]
    dsimp only [net] at hCap0 hCap1
    linarith
  have hMinP1₁ : IsMinOn (fun y' ↦ net.weightedDelayDeviation alloc₁ y')
      (net.p1FeasibleSet alloc₁) y₁ := by
    rw [isMinOn_iff]
    intro y' hy'
    rcases hy' with ⟨hy'Feas, hy'Act⟩
    rw [isOffloadingFeasible_iff] at hy'Feas
    rw [hVal₁₁, weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    have hZero01 : y'.edgeFrac 0 1 = 0 := by
      by_contra hne
      have hpos : 0 < y'.edgeFrac 0 1 := lt_of_le_of_ne (hy'Feas.2.2.2.2 0 1).1 (Ne.symm hne)
      have hcpu := hy'Act.2 0 1 hpos
      norm_num [alloc₁] at hcpu
    have hZero10 : y'.edgeFrac 1 0 = 0 := by
      by_contra hne
      have hpos : 0 < y'.edgeFrac 1 0 := lt_of_le_of_ne (hy'Feas.2.2.2.2 1 0).1 (Ne.symm hne)
      have hcpu := hy'Act.2 1 0 hpos
      norm_num [alloc₁] at hcpu
    have hCap0 := hy'Feas.2.1 0
    have hCap1 := hy'Feas.2.1 1
    rw [Fin.sum_univ_two] at hCap0 hCap1
    have hSum0 := hy'Feas.2.2.1 0
    have hSum1 := hy'Feas.2.2.1 1
    rw [Fin.sum_univ_two] at hSum0 hSum1
    simp only [Fin.sum_univ_two, hLocCoeff, hEdgeCoeff₁_diag, hZero01, hZero10, mul_zero,
      add_zero, zero_add]
    dsimp only [net] at hCap0 hCap1
    linarith
  have hMinP1 : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)) := by
    rintro (_ | m)
    · exact hMinP1₀
    · exact hMinP1₁
  have hMinP2₁ : IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' y₁)
      (net.p2FeasibleSet y₁) alloc₁ := by
    rw [isMinOn_iff]
    intro alloc' halloc'
    rcases halloc' with ⟨hAFeas, hAAct⟩
    have hUserBound : ∀ u : Fin 2,
        11 / 2 ≤ net.sliceWeight (net.userSlice u) *
          (net.totalUserDelay alloc' y₁ u - net.delayThreshold (net.userSlice u)) := by
      intro u
      have hRatePos : 0 < net.userDataRate alloc' u := by
        refine hAAct.1 u ?_
        rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₁]
      have hCpuPos : 0 < alloc'.cpuFreq u u := by
        refine hAAct.2 u u ?_
        fin_cases u <;> norm_num [y₁]
      have hRateLe : net.userDataRate alloc' u ≤ 1 := by
        have hSubLe : ∀ n : Fin 2,
            net.subchannelRate alloc' u n ≤ alloc'.subchannel u n := by
          intro n
          rw [subchannelRate_apply]
          rcases hAFeas.2.1 u n with hx0 | hx1
          · simp [hx0]
          · have hPowLe : alloc'.power u n ≤ 1 := by
              have hC3 := (hAFeas.2.2.1 u).2
              have hTerm : alloc'.subchannel u n * alloc'.power u n ≤
                  ∑ n' : Fin 2, alloc'.subchannel u n' * alloc'.power u n' :=
                Finset.single_le_sum (fun n' _ ↦
                  mul_nonneg (hAFeas.subchannel_nonneg u n') (hAFeas.power_nonneg u n'))
                  (Finset.mem_univ n)
              rw [hx1, one_mul] at hTerm
              have hMax : net.maxPower u = 1 := rfl
              linarith
            have hIntNn : 0 ≤ net.interCellInterference alloc' u n :=
              interCellInterference_nonneg hNet hAFeas u n
            have hPowNn : 0 ≤ alloc'.power u n := hAFeas.power_nonneg u n
            have hDenGe : 1 ≤ net.noisePower + net.interCellInterference alloc' u n := by
              have hNoise : net.noisePower = 1 := rfl
              linarith
            have hFracLe :
                alloc'.subchannel u n * alloc'.power u n *
                  net.channelGain u (net.assignedServer u) n /
                  (net.noisePower + net.interCellInterference alloc' u n) ≤ 1 := by
              rw [hx1, one_mul, div_le_one (by linarith)]
              have hGain : net.channelGain u (net.assignedServer u) n = 1 := rfl
              rw [hGain, mul_one]
              linarith
            have hArgPos :
                0 < 1 + alloc'.subchannel u n * alloc'.power u n *
                  net.channelGain u (net.assignedServer u) n /
                  (net.noisePower + net.interCellInterference alloc' u n) := by
              have hNumNn : 0 ≤ alloc'.subchannel u n * alloc'.power u n *
                  net.channelGain u (net.assignedServer u) n := by
                have hGain : net.channelGain u (net.assignedServer u) n = 1 := rfl
                rw [hx1, hGain]; linarith
              positivity
            have hLogLe :
                Real.logb 2 (1 + alloc'.subchannel u n * alloc'.power u n *
                  net.channelGain u (net.assignedServer u) n /
                  (net.noisePower + net.interCellInterference alloc' u n)) ≤ 1 := by
              calc
                Real.logb 2 _ ≤ Real.logb 2 2 :=
                  Real.logb_le_logb_of_le one_lt_two hArgPos (by linarith)
                _ = 1 := Real.logb_self_eq_one one_lt_two
            have hBw : net.bandwidth = 1 := rfl
            rw [hBw, one_mul]
            exact hLogLe.trans_eq hx1.symm
        have hC6 := hAFeas.2.2.2.2.1 u
        rw [hSliceUsers u, Finset.sum_singleton] at hC6
        have hQuota : net.sliceBwQuota u * ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num [net]
        rw [hQuota] at hC6
        rw [userDataRate_apply]
        calc
          ∑ n : Fin 2, net.subchannelRate alloc' u n
              ≤ ∑ n : Fin 2, alloc'.subchannel u n := Finset.sum_le_sum fun n _ ↦ hSubLe n
          _ ≤ 1 := hC6
      have hCpuLe : alloc'.cpuFreq u u ≤ 1 / 2 := by
        have hC7 := hAFeas.2.2.2.2.2.1 u
        rw [hSliceUsers u, Finset.sum_singleton, hTotCpu] at hC7
        have hQuota : net.sliceCpuQuota u * 1 = 1 / 2 := by norm_num [net]
        rw [hQuota] at hC7
        have hSingle : alloc'.cpuFreq u u ≤ ∑ j : Fin 2, alloc'.cpuFreq u j :=
          Finset.single_le_sum (fun j _ ↦ hAFeas.cpuFreq_nonneg u j) (Finset.mem_univ u)
        exact hSingle.trans hC7
      have hLoc : net.localDelay y₁ u = 5 := by
        rw [localDelay_apply]; norm_num [net, y₁]
      have hComm : 1 / 2 ≤ net.commDelay alloc' y₁ u := by
        rw [commDelay_apply]
        have hBits : net.offloadedBits y₁ u = 1 / 2 := by
          rw [offloadedBits_apply, Fin.sum_univ_two]; fin_cases u <;> norm_num [net, y₁]
        rw [hBits, le_div_iff₀ hRatePos]
        linarith
      have hHo : net.handoffDelaySum y₁ u = 0 := by
        rw [handoffDelaySum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hju : u ≠ j := Ne.symm (by simpa [net] using hj)
        simp [y₁, hju]
      have hComp : 1 ≤ net.offloadCompDelay alloc'.cpuFreq y₁ u := by
        rw [offloadCompDelay_apply, Finset.sum_eq_single u]
        · simp only [y₁, net, ↓reduceIte, mul_one]
          rw [le_div_iff₀ hCpuPos]
          linarith
        · intro j _ hju
          simp [y₁, hju.symm]
        · intro hu
          exact (hu (Finset.mem_univ u)).elim
      have hW : net.sliceWeight (net.userSlice u) = 1 := rfl
      have hTh : net.delayThreshold (net.userSlice u) = 1 := rfl
      rw [hW, hTh, one_mul, totalUserDelay_apply, edgeDelay_apply]
      linarith
    rw [hVal₁₁, weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]
    linarith [hUserBound 0, hUserBound 1]
  have hMinP2 : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1)) := by
    intro m
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simpa only [alloc, y, hm1, ↓reduceIte] using hMinP2₁
  have hPosEdge : ∀ m, 0 < (y m).edgeFrac 0 0 := by
    intro m
    by_cases hm : m = 0
    · simp only [y, hm, ↓reduceIte]; norm_num [y₀]
    · simp only [y, hm, ↓reduceIte]; norm_num [y₁]
  have hDesc1 :
      net.weightedDelayDeviation (alloc 0) (y 1) < net.weightedDelayDeviation (alloc 0) (y 0) := by
    simp only [alloc, y, ↓reduceIte, one_ne_zero, hVal₀₁, hVal₀₀]
    norm_num
  have hDesc2 :
      net.weightedDelayDeviation (alloc 1) (y 1) < net.weightedDelayDeviation (alloc 0) (y 1) := by
    simp only [alloc, y, ↓reduceIte, one_ne_zero, hVal₁₁, hVal₀₁]
    norm_num
  exact ⟨net, alloc, y, hNet, hFeas, hFeas', hMinP1, hMinP2, hPosEdge, hDesc1, hDesc2⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness on a non-degenerate continuum feasible
box `C` directly instantiating all hypotheses of `p2_mm_step_le`, `p2_mm_antitone`, and
`p2_mm_tendsto`, with strictly positive edge offloading and strict first-step MM descent. -/
theorem exists_p2_mm_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (C : Set ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)))
      (pf : ℕ → (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      (∀ u j, 0 ≤ y.edgeFrac u j) ∧
      0 < y.edgeFrac 0 0 ∧
      C.Nontrivial ∧
      (∀ q ∈ C, ∀ u n, 0 ≤ q.1 u n) ∧
      (∀ q ∈ C, ∀ u j, 0 ≤ q.2 u j) ∧
      (∀ q ∈ C, ∀ u, 0 < net.powerUserRate q.1 u) ∧
      (∀ m, pf m ∈ C) ∧
      (∀ m u n,
        0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n) ∧
      (∀ m u,
        0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u) ∧
      (∀ m, IsMinOn
        (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
          q.1 q.2)
        {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
          ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
        (pf (m + 1))) ∧
      net.powerWeightedDelay y (pf 1).1 (pf 1).2 <
        net.powerWeightedDelay y (pf 0).1 (pf 0).2 := by
  let net : MECNetwork 2 2 2 2 :=
    ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
      fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 1, fun _ ↦ 1,
      fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let y : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let C : Set ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) :=
    {q | (∀ u n, 0 ≤ q.1 u n ∧ q.1 u n ≤ if u = n then 1 else 0) ∧
      (∀ u, 1 / 2 ≤ q.1 u u) ∧ (∀ u j, 1 / 4 ≤ q.2 u j ∧ q.2 u j ≤ 1 / 2)}
  let pf₀ : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
    (fun u n ↦ if u = n then 1 / 2 else 0, fun _ _ ↦ 1 / 4)
  let pf₁ : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
    (fun u n ↦ if u = n then 1 else 0, fun _ _ ↦ 1 / 2)
  let pf : ℕ → (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) := fun m ↦ if m = 0 then pf₀ else pf₁
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hSliceUsers : ∀ k : Fin 2, net.sliceUsers k = {k} := fun k ↦ by
    ext u; simp [net, mem_sliceUsers_iff]
  have hCellUsers : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u; simp [net, mem_cellUsers_iff]
  have hyFeas : net.IsOffloadingFeasible y := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, y],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y],
      fun _ ↦ by norm_num [y],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y]⟩
  have hyNn : ∀ u j : Fin 2, 0 ≤ y.edgeFrac u j :=
    fun u j ↦ (hyFeas.2.2.2.2 u j).1
  have hyPos : 0 < y.edgeFrac 0 0 := by norm_num [y]
  have hpf₀ : pf₀ ∈ C := by
    refine ⟨fun u n ↦ ?_, fun u ↦ by simp [pf₀], fun _ _ ↦ by norm_num [pf₀]⟩
    fin_cases u <;> fin_cases n <;> norm_num [pf₀]
  have hpf₁ : pf₁ ∈ C := by
    refine ⟨fun u n ↦ ?_, fun u ↦ by norm_num [pf₁], fun _ _ ↦ by norm_num [pf₁]⟩
    fin_cases u <;> fin_cases n <;> norm_num [pf₁]
  have hC_P : ∀ q ∈ C, ∀ u n : Fin 2, 0 ≤ q.1 u n := fun _ hq u n ↦ (hq.1 u n).1
  have hC_F : ∀ q ∈ C, ∀ u j : Fin 2, 0 ≤ q.2 u j := fun _ hq u j ↦ by linarith [(hq.2.2 u j).1]
  have hC_rate : ∀ q ∈ C, ∀ u : Fin 2, 0 < net.powerUserRate q.1 u := fun q hq u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet (hC_P q hq)
      (powerSubchannelRate_pos_of_pos hNet (hC_P q hq) (n := u)
        (by linarith [hq.2.1 u]) (by norm_num [net]))
  have hpf : ∀ m, pf m ∈ C := by
    rintro (_ | m)
    · simpa [pf] using hpf₀
    · simpa [pf] using hpf₁
  have hOffDiag : ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n → q.1 u n = 0 := by
    intro q hq u n hun
    have hle := (hq.1 u n).2
    simp only [hun, ↓reduceIte] at hle
    linarith [(hq.1 u n).1]
  have hDiagInt : ∀ q ∈ C, ∀ u : Fin 2, net.powerInterference q.1 u u = 0 := by
    intro q hq u
    rw [powerInterference_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hju : j ≠ u := by simpa [net] using hj
    rw [hCellUsers j, Finset.sum_singleton, hOffDiag q hq j u hju, zero_mul]
  have hAuxOff : ∀ p ∈ C, ∀ u n : Fin 2, u ≠ n → net.rateSurrogateAux p.1 u n = 0 := by
    intro p hp u n hun
    simp [rateSurrogateAux_apply, Optimization.quadMaxAux_def, hOffDiag p hp u n hun]
  have hAuxDiag : ∀ p ∈ C, ∀ u : Fin 2, net.rateSurrogateAux p.1 u u = √(p.1 u u) := by
    intro p hp u
    rw [rateSurrogateAux_apply, Optimization.quadMaxAux_def, hDiagInt p hp u]
    simp [net]
  have hArgOff : ∀ p ∈ C, ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n →
      net.rateSurrogateArg q.1 (net.rateSurrogateAux p.1) u n = 1 := by
    intro p hp q _ u n hun
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hAuxOff p hp u n hun]
    simp
  have hArgDiag : ∀ p ∈ C, ∀ q ∈ C, ∀ u : Fin 2,
      net.rateSurrogateArg q.1 (net.rateSurrogateAux p.1) u u =
        1 + 2 * √(p.1 u u) * √(q.1 u u) - p.1 u u := by
    intro p hp q _ u
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hAuxDiag p hp u,
      hDiagInt q ‹q ∈ C› u]
    have hsq : √(p.1 u u) ^ 2 = p.1 u u := Real.sq_sqrt (by linarith [hp.2.1 u])
    dsimp only [net]
    rw [one_mul, zero_add, mul_one, hsq]
    ring
  have hRateOff : ∀ p ∈ C, ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n →
      net.rateSurrogate q.1 (net.rateSurrogateAux p.1) u n = 0 := by
    intro p hp q hq u n hun
    rw [rateSurrogate_eq_bandwidth_mul_logb, hArgOff p hp q hq u n hun, Real.logb_one, mul_zero]
  have hArgPf1GtOne : ∀ p ∈ C, ∀ u : Fin 2,
      1 < net.rateSurrogateArg pf₁.1 (net.rateSurrogateAux p.1) u u := by
    intro p hp u
    rw [hArgDiag p hp pf₁ hpf₁ u]
    have hp1 : p.1 u u ≤ 1 := by simpa using (hp.1 u u).2
    have hq1 : pf₁.1 u u = 1 := by simp [pf₁]
    have hsp : 0 < √(p.1 u u) := Real.sqrt_pos.mpr (by linarith [hp.2.1 u])
    have hsq : √(p.1 u u) ^ 2 = p.1 u u := Real.sq_sqrt (by linarith [hp.2.1 u])
    rw [hq1, Real.sqrt_one, mul_one]
    nlinarith
  have hArg : ∀ m u n,
      0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n := by
    intro m u n
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]
    by_cases hun : u = n
    · subst hun; linarith [hArgPf1GtOne (pf m) (hpf m) u]
    · rw [hArgOff (pf m) (hpf m) pf₁ hpf₁ u n hun]; norm_num
  have hTot : ∀ m u,
      0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u := by
    intro m u
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]
    rw [totalRateSurrogate_apply, Finset.sum_eq_single u]
    · rw [rateSurrogate_eq_bandwidth_mul_logb]
      exact mul_pos hNet.bandwidth_pos (Real.logb_pos one_lt_two (hArgPf1GtOne (pf m) (hpf m) u))
    · intro n _ hnu; exact hRateOff (pf m) (hpf m) pf₁ hpf₁ u n hnu.symm
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1)) := by
    intro m
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]
    rw [isMinOn_iff]
    rintro q ⟨hqC, hqArg, hqTot⟩
    rw [delaySurrogate_def, delaySurrogate_def]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
    have hBitsNn : 0 ≤ net.offloadedBits y u := by
      rw [offloadedBits_apply]
      exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hyNn u j) (hNet.taskSize_pos u).le
    have hTotLe : net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ≤
        net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u := by
      rw [totalRateSurrogate_apply, totalRateSurrogate_apply,
        Finset.sum_eq_single u (fun n _ hnu ↦ hRateOff (pf m) (hpf m) q hqC u n hnu.symm)
          (fun hu ↦ (hu (Finset.mem_univ u)).elim),
        Finset.sum_eq_single u (fun n _ hnu ↦ hRateOff (pf m) (hpf m) pf₁ hpf₁ u n hnu.symm)
          (fun hu ↦ (hu (Finset.mem_univ u)).elim),
        rateSurrogate_eq_bandwidth_mul_logb, rateSurrogate_eq_bandwidth_mul_logb]
      refine mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (hqArg u u) ?_) hNet.bandwidth_pos.le
      rw [hArgDiag (pf m) (hpf m) q hqC u, hArgDiag (pf m) (hpf m) pf₁ hpf₁ u]
      have hqLe1 : q.1 u u ≤ pf₁.1 u u := by simpa [pf₁] using (hqC.1 u u).2
      have hSqrtLe : √(q.1 u u) ≤ √(pf₁.1 u u) := Real.sqrt_le_sqrt hqLe1
      have hsp : 0 ≤ √((pf m).1 u u) := Real.sqrt_nonneg _
      nlinarith
    have hQuadLe :
        Optimization.quadMinSurrogate 1
            (net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u)
            (net.p2QuadAux (pf m).1 u) ≤
          Optimization.quadMinSurrogate 1
            (net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u)
            (net.p2QuadAux (pf m).1 u) := by
      have htPos : 0 < net.p2QuadAux (pf m).1 u := p2QuadAux_pos net (hC_rate (pf m) (hpf m) u)
      rw [Optimization.quadMinSurrogate_def, Optimization.quadMinSurrogate_def]
      have hsq : net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ^ 2 ≤
          net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u ^ 2 :=
        sq_le_sq' (by linarith [hqTot u]) hTotLe
      have hdenPos : 0 < 4 * net.p2QuadAux (pf m).1 u *
          net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ^ 2 := by
        have hqt := hqTot u; positivity
      have hdenLe : 4 * net.p2QuadAux (pf m).1 u *
          net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ^ 2 ≤
          4 * net.p2QuadAux (pf m).1 u *
          net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith [one_div_le_one_div_of_le hdenPos hdenLe]
    have hCompLe : net.offloadCompDelay pf₁.2 y u ≤ net.offloadCompDelay q.2 y u := by
      rw [offloadCompDelay_apply, offloadCompDelay_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hNumNn : 0 ≤ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u :=
        mul_nonneg (mul_nonneg (hyNn u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le
      exact div_le_div_of_nonneg_left hNumNn (by linarith [(hqC.2.2 u j).1])
        (by simpa [pf₁] using (hqC.2.2 u j).2)
    have hMulQuad := mul_le_mul_of_nonneg_left hQuadLe hBitsNn
    linarith
  have hDesc : net.powerWeightedDelay y (pf 1).1 (pf 1).2 <
      net.powerWeightedDelay y (pf 0).1 (pf 0).2 := by
    simp only [pf, one_ne_zero, ↓reduceIte]
    have hRateEq : ∀ q ∈ C, ∀ u : Fin 2,
        net.powerUserRate q.1 u = Real.logb 2 (1 + q.1 u u) := by
      intro q hq u
      rw [powerUserRate_apply, Finset.sum_eq_single u]
      · rw [powerSubchannelRate_apply, hDiagInt q hq u]; simp [net]
      · intro n _ hnu
        rw [powerSubchannelRate_apply, hOffDiag q hq u n hnu.symm]; simp
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    have hTermLt : ∀ u : Fin 2,
        net.sliceWeight u * (net.offloadedBits y u / net.powerUserRate pf₁.1 u +
          net.handoffDelaySum y u + net.offloadCompDelay pf₁.2 y u - net.delayThreshold u) <
        net.sliceWeight u * (net.offloadedBits y u / net.powerUserRate pf₀.1 u +
          net.handoffDelaySum y u + net.offloadCompDelay pf₀.2 y u - net.delayThreshold u) := by
      intro u
      rw [hRateEq pf₁ hpf₁ u, hRateEq pf₀ hpf₀ u]
      have hR0Pos : 0 < Real.logb 2 (1 + pf₀.1 u u) := by
        apply Real.logb_pos one_lt_two; simp [pf₀]
      have hRLe : Real.logb 2 (1 + pf₀.1 u u) ≤ Real.logb 2 (1 + pf₁.1 u u) := by
        apply Real.logb_le_logb_of_le one_lt_two <;> simp [pf₀, pf₁] <;> norm_num
      have hBitsNn : 0 ≤ net.offloadedBits y u := by
        rw [offloadedBits_apply]
        exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hyNn u j) (hNet.taskSize_pos u).le
      have hCommLe : net.offloadedBits y u / Real.logb 2 (1 + pf₁.1 u u) ≤
          net.offloadedBits y u / Real.logb 2 (1 + pf₀.1 u u) :=
        div_le_div_of_nonneg_left hBitsNn hR0Pos hRLe
      have hComp0 : net.offloadCompDelay pf₀.2 y u = 2 := by
        rw [offloadCompDelay_apply, Fin.sum_univ_two]; fin_cases u <;> norm_num [net, y, pf₀]
      have hComp1 : net.offloadCompDelay pf₁.2 y u = 1 := by
        rw [offloadCompDelay_apply, Fin.sum_univ_two]; fin_cases u <;> norm_num [net, y, pf₁]
      rw [hComp0, hComp1]
      dsimp only [net]
      linarith
    rw [powerWeightedDelay_def, powerWeightedDelay_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hSliceUsers 0, hSliceUsers 1]
    simp only [Finset.sum_singleton]
    linarith [hTermLt 0, hTermLt 1]
  have hCNontriv : C.Nontrivial := ⟨pf₀, hpf₀, pf₁, hpf₁, fun h ↦ by
    have h0 : pf₀.1 0 0 = pf₁.1 0 0 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
    norm_num [pf₀, pf₁] at h0⟩
  exact ⟨net, y, C, pf, hNet, hyFeas, hyNn, hyPos, hCNontriv, hC_P, hC_F, hC_rate,
    hpf, hArg, hTot, hMin, hDesc⟩

end Witness

end Papers.arxiv_2101_03405
