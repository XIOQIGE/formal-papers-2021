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
public import Papers.arxiv_2101_03405.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexification of the Resource Allocation Subproblem

Two-stage fractional-programming convexification of the joint radio and edge computation resource
allocation subproblem (`P2`) in the sliced multi-cell MEC model of Sheyda Zarandi and Hina
Tabassum (*Delay Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems*,
`arXiv:2101.03405v1`).

## Main declarations

- **Power-domain communication and delay functions**: `MECNetwork.powerInterference`,
  `MECNetwork.powerSubchannelRate`, `MECNetwork.powerUserRate`, `MECNetwork.powerWeightedDelay`,
  together with `_def` / `_apply` lemmas, nonnegativity/positivity properties, and the exact
  identity `weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay` under the variable
  substitution `x_{u,n} p_{u,n} = p_{u,n}`.
- **Quadratic transform for communication delay**: `MECNetwork.p2QuadSurrogate`,
  `MECNetwork.p2QuadAux`, `MECNetwork.p2QuadSurrogateUnfactored`,
  `p2QuadSurrogateUnfactored_eq_p2QuadSurrogate`, `powerWeightedDelay_le_p2QuadSurrogate`,
  `p2QuadSurrogate_p2QuadAux`, and `isMinOn_powerWeightedDelay_iff_exists_isMinOn_p2QuadSurrogate`.
- **Logarithmic SINR rate surrogate and convexity**: `MECNetwork.rateSurrogateArg`,
  `MECNetwork.rateSurrogate`, `MECNetwork.totalRateSurrogate`, `MECNetwork.rateSurrogateAux`,
  `rateSurrogate_le`, `totalRateSurrogate_le`, `one_add_rateSurrogateArg_aux_pos`,
  `rateSurrogate_rateSurrogateAux`, `totalRateSurrogate_rateSurrogateAux`,
  `concaveOn_rateSurrogate`, `concaveOn_totalRateSurrogate`, and
  `convexOn_inv_sq_totalRateSurrogate`.
- **Two-stage delay surrogate and joint convexity in `(P, F)`**: `MECNetwork.delaySurrogate`,
  `p2QuadSurrogate_le_delaySurrogate`, `powerWeightedDelay_le_delaySurrogate`,
  `delaySurrogate_aux_eq`, `isMinOn_powerWeightedDelay_iff_exists_isMinOn_delaySurrogate`,
  `convexOn_delaySurrogate_power_compute`, and the concrete 2-cell non-vacuity witness
  `exists_convexification_surrogate_witness`.

## Source correspondence

Formalizes Section IV (Eq. (9), Eqs. (12)–(14), Lemma 1 and
Lemma 2) of `minor_revision_paper.tex` (`arXiv:2101.03405v1`).

## Formalization notes

1. In Section IV (Eq. (12)), Lemma 1 writes the transformed communication delay term as
   `y_{u,j} L_u \frac{1}{2 R_u(\mathbf{P})^2}`, leaving `j` unbound, omitting the auxiliary
   variable `t_u > 0` and its additive term `t_u` (from Eq. (13) with `B_u = 1`,
   `A_u = R_u(\mathbf{P})`), and omitting the local computation delay `T_u^L(\mathbf{Y})` (which
   is constant in `(\mathbf{X}, \mathbf{P}, \mathbf{F})`). `MECNetwork.p2QuadSurrogate` restores
   the factored Shen–Yu surrogate `(\sum_{j \in \mathcal{M}} y_{u,j} L_u) (t_u + 1 / (4 t_u
   R_u(\mathbf{P})^2))`, and `MECNetwork.p2QuadSurrogateUnfactored` records the equivalent
   unfactored form with numerator `B_u = \sum_{j \in \mathcal{M}} y_{u,j} L_u`.
2. In Section IV (Eq. (14)), Lemma 2 omits the subchannel bandwidth factor `B` in front
   of `\log_2(...)` relative to the rate definition in Section II, and requires strict positivity
   of the surrogate SINR argument (`0 < net.rateSurrogateArg P Z u n`) for majorization and
   concavity of `\hat{r}_{u,n}` as well as `0 < net.totalRateSurrogate P Z u` for convexity of
   `1 / R_u(\mathbf{P})^2`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03405

/-! ### Power-domain interference, rates, and subproblem objective -/

section PowerDomainModel

variable {M N K U : ℕ}

/-- Inter-cell interference `I_{u,n}(\mathbf{P})` after substituting `x_{u',n} p_{u',n} \mapsto
p_{u',n}`. -/
def MECNetwork.powerInterference (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase (net.assignedServer u),
    ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n

/-- Functional unfolding of `MECNetwork.powerInterference`. -/
lemma powerInterference_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerInterference P = fun u n ↦ ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n := rfl

/-- Pointwise evaluation of `MECNetwork.powerInterference`. -/
@[simp, grind =]
lemma powerInterference_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.powerInterference P u n = ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n := rfl

/-- Per-subchannel achievable uplink rate `r_{u,n}(\mathbf{P})` after substituting
`x_{u,n} p_{u,n} \mapsto p_{u,n}`. -/
noncomputable def MECNetwork.powerSubchannelRate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  net.bandwidth * Real.logb 2
    (1 + P u n * net.channelGain u (net.assignedServer u) n /
      (net.noisePower + net.powerInterference P u n))

/-- Functional unfolding of `MECNetwork.powerSubchannelRate`. -/
lemma powerSubchannelRate_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerSubchannelRate P = fun u n ↦ net.bandwidth * Real.logb 2
      (1 + P u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.powerInterference P u n)) := rfl

/-- Pointwise evaluation of `MECNetwork.powerSubchannelRate`. -/
@[simp, grind =]
lemma powerSubchannelRate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.powerSubchannelRate P u n = net.bandwidth * Real.logb 2
      (1 + P u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.powerInterference P u n)) := rfl

/-- Total user uplink data rate `R_u(\mathbf{P}) = \sum_{n \in \mathcal{N}} r_{u,n}(\mathbf{P})`.
-/
noncomputable def MECNetwork.powerUserRate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.powerSubchannelRate P u n

/-- Functional unfolding of `MECNetwork.powerUserRate`. -/
lemma powerUserRate_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerUserRate P = fun u ↦ ∑ n : Fin N, net.powerSubchannelRate P u n := rfl

/-- Pointwise evaluation of `MECNetwork.powerUserRate`. -/
@[simp, grind =]
lemma powerUserRate_apply (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    net.powerUserRate P u = ∑ n : Fin N, net.powerSubchannelRate P u n := rfl

/-- Subproblem objective `T(\mathbf{P}, \mathbf{F})` for fixed offloading plan `y`, omitting
the constant local computation delay `T_u^L(\mathbf{Y})`. -/
noncomputable def MECNetwork.powerWeightedDelay (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k * (net.offloadedBits y u / net.powerUserRate P u +
      net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.powerWeightedDelay`. -/
lemma powerWeightedDelay_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) :
    net.powerWeightedDelay y P F = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k * (net.offloadedBits y u / net.powerUserRate P u +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

/-- Nonnegativity of `MECNetwork.powerInterference` for entrywise nonnegative power matrices. -/
theorem powerInterference_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.powerInterference P u n := by
  rw [powerInterference_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u' _ ↦
    mul_nonneg (hP u' n) (hNet.channelGain_nonneg u' (net.assignedServer u) n)

/-- Nonnegativity of `MECNetwork.powerSubchannelRate` for entrywise nonnegative power matrices. -/
theorem powerSubchannelRate_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.powerSubchannelRate P u n := by
  rw [powerSubchannelRate_apply]
  have hNum : 0 ≤ P u n * net.channelGain u (net.assignedServer u) n :=
    mul_nonneg (hP u n) (hNet.channelGain_nonneg u (net.assignedServer u) n)
  have hDen : 0 ≤ net.noisePower + net.powerInterference P u n :=
    add_nonneg hNet.noisePower_pos.le (powerInterference_nonneg hNet hP u n)
  exact mul_nonneg hNet.bandwidth_pos.le
    (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hNum hDen)))

/-- Nonnegativity of `MECNetwork.powerUserRate` for entrywise nonnegative power matrices. -/
theorem powerUserRate_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') (u : Fin U) :
    0 ≤ net.powerUserRate P u :=
  Finset.sum_nonneg fun n _ ↦ powerSubchannelRate_nonneg hNet hP u n

/-- Positivity of `MECNetwork.powerSubchannelRate` when transmit power and direct channel gain are
strictly positive. -/
theorem powerSubchannelRate_pos_of_pos {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    {u : Fin U} {n : Fin N} (hp : 0 < P u n)
    (hh : 0 < net.channelGain u (net.assignedServer u) n) :
    0 < net.powerSubchannelRate P u n := by
  rw [powerSubchannelRate_apply]
  have hNum : 0 < P u n * net.channelGain u (net.assignedServer u) n := mul_pos hp hh
  have hDen : 0 < net.noisePower + net.powerInterference P u n :=
    add_pos_of_pos_of_nonneg hNet.noisePower_pos (powerInterference_nonneg hNet hP u n)
  exact mul_pos hNet.bandwidth_pos
    (Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (div_pos hNum hDen)))

/-- Positivity of `MECNetwork.powerUserRate` whenever at least one subchannel achieves positive
rate. -/
theorem powerUserRate_pos_of_subchannelRate_pos {net : MECNetwork M N K U}
    (hNet : net.IsWellFormed) {P : Fin U → Fin N → ℝ}
    (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') {u : Fin U} {n : Fin N}
    (hr : 0 < net.powerSubchannelRate P u n) : 0 < net.powerUserRate P u := by
  rw [powerUserRate_apply]
  exact lt_of_lt_of_le hr
    (Finset.single_le_sum (fun n' _ ↦ powerSubchannelRate_nonneg hNet hP u n') (Finset.mem_univ n))

private lemma offloadedBits_nonneg_of_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j) (u : Fin U) :
    0 ≤ net.offloadedBits y u := by
  rw [offloadedBits_apply]
  exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hy u j) (hNet.taskSize_pos u).le

/-- Exact relation between `MECNetwork.weightedDelayDeviation` and `MECNetwork.powerWeightedDelay`
whenever `alloc.subchannel u n * alloc.power u n = alloc.power u n` for all `u` and `n`. -/
theorem weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U)
    (hXP : ∀ u : Fin U, ∀ n : Fin N, alloc.subchannel u n * alloc.power u n = alloc.power u n) :
    net.weightedDelayDeviation alloc y =
      net.powerWeightedDelay y alloc.power alloc.cpuFreq +
        ∑ k : Fin K, ∑ u ∈ net.sliceUsers k, net.sliceWeight k * net.localDelay y u := by
  have hInt : ∀ u : Fin U, ∀ n : Fin N,
      net.interCellInterference alloc u n = net.powerInterference alloc.power u n := by
    intro u n
    rw [interCellInterference_apply, powerInterference_apply]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ by rw [hXP u' n]
  have hRate : ∀ u : Fin U, net.userDataRate alloc u = net.powerUserRate alloc.power u := by
    intro u
    rw [userDataRate_apply, powerUserRate_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [subchannelRate_apply, powerSubchannelRate_apply, hXP u n, hInt u n]
  rw [weightedDelayDeviation_def, powerWeightedDelay_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [totalUserDelay_apply, edgeDelay_apply, commDelay_apply, hRate u]
  ring

end PowerDomainModel

/-! ### Repaired Lemma 1: Shen–Yu quadratic transform for communication delay -/

section QuadraticTransformDelay

variable {M N K U : ℕ}

/-- Factored Shen–Yu quadratic-transform surrogate for `MECNetwork.powerWeightedDelay` using
`Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u)` for each user. -/
noncomputable def MECNetwork.p2QuadSurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.p2QuadSurrogate`. -/
lemma p2QuadSurrogate_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) :
    net.p2QuadSurrogate y P F t = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

/-- Optimal auxiliary variable `t_u^*(P) = 1 / (2 R_u(P))` minimizing
`MECNetwork.p2QuadSurrogate` over `t > 0`. -/
noncomputable def MECNetwork.p2QuadAux (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  Optimization.quadMinAux 1 (net.powerUserRate P u)

/-- Functional unfolding of `MECNetwork.p2QuadAux`. -/
lemma p2QuadAux_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.p2QuadAux P = fun u ↦ Optimization.quadMinAux 1 (net.powerUserRate P u) := rfl

/-- Pointwise evaluation of `MECNetwork.p2QuadAux`. -/
@[simp, grind =]
lemma p2QuadAux_apply (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    net.p2QuadAux P u = Optimization.quadMinAux 1 (net.powerUserRate P u) := rfl

/-- Positivity of `MECNetwork.p2QuadAux` whenever the user's uplink rate is positive. -/
theorem p2QuadAux_pos (net : MECNetwork M N K U) {P : Fin U → Fin N → ℝ} {u : Fin U}
    (hRate : 0 < net.powerUserRate P u) : 0 < net.p2QuadAux P u :=
  Optimization.quadMinAux_pos zero_lt_one hRate

/-- Unfactored Shen–Yu quadratic-transform surrogate for `MECNetwork.powerWeightedDelay` with
numerator `B_u = net.offloadedBits y u` and auxiliary vector `t'`. -/
noncomputable def MECNetwork.p2QuadSurrogateUnfactored (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t' : Fin U → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (Optimization.quadMinSurrogate (net.offloadedBits y u) (net.powerUserRate P u) (t' u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.p2QuadSurrogateUnfactored`. -/
lemma p2QuadSurrogateUnfactored_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t' : Fin U → ℝ) :
    net.p2QuadSurrogateUnfactored y P F t' = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (Optimization.quadMinSurrogate (net.offloadedBits y u) (net.powerUserRate P u) (t' u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

private lemma quadMinSurrogate_div_eq_mul {L R t : ℝ} (hL : L ≠ 0) :
    Optimization.quadMinSurrogate L R (t / L) = L * Optimization.quadMinSurrogate 1 R t := by
  simp only [Optimization.quadMinSurrogate_def]
  by_cases ht : t = 0
  · simp [ht]
  · by_cases hR : R = 0
    · simp [hR]; field_simp
    · field_simp

/-- Exact algebraic equivalence between `MECNetwork.p2QuadSurrogateUnfactored` at
`t' u = t u / net.offloadedBits y u` and `MECNetwork.p2QuadSurrogate` at `t` when
`0 < net.offloadedBits y u`. -/
theorem p2QuadSurrogateUnfactored_eq_p2QuadSurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) (hyPos : ∀ u : Fin U, 0 < net.offloadedBits y u) :
    net.p2QuadSurrogateUnfactored y P F (fun u ↦ t u / net.offloadedBits y u) =
      net.p2QuadSurrogate y P F t := by
  rw [p2QuadSurrogateUnfactored_def, p2QuadSurrogate_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [quadMinSurrogate_div_eq_mul (hyPos u).ne']

/-- Pointwise majorization of `MECNetwork.powerWeightedDelay` by `MECNetwork.p2QuadSurrogate` for
any `t > 0` whenever active offloading users receive positive uplink data rate. -/
theorem powerWeightedDelay_le_p2QuadSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ}
    (ht : ∀ u : Fin U, 0 < t u)
    (hRate : ∀ u : Fin U, 0 < net.offloadedBits y u → 0 < net.powerUserRate P u) :
    net.powerWeightedDelay y P F ≤ net.p2QuadSurrogate y P F t := by
  rw [powerWeightedDelay_def, p2QuadSurrogate_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
  have hBits : 0 ≤ net.offloadedBits y u := offloadedBits_nonneg_of_nonneg hNet hy u
  have hComm : net.offloadedBits y u / net.powerUserRate P u ≤
      net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) := by
    rcases hBits.eq_or_lt with hZero | hPos
    · rw [← hZero, zero_div, zero_mul]
    · have hR : net.powerUserRate P u ≠ 0 := (hRate u hPos).ne'
      rw [div_eq_mul_one_div, one_div]
      exact mul_le_mul_of_nonneg_left (Optimization.inv_le_quadMinSurrogate hR (ht u)) hBits
  linarith

/-- Exact attainment of `MECNetwork.powerWeightedDelay` by `MECNetwork.p2QuadSurrogate` at
`t = net.p2QuadAux P` when every user has positive uplink rate. -/
theorem p2QuadSurrogate_p2QuadAux (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    net.p2QuadSurrogate y P F (net.p2QuadAux P) = net.powerWeightedDelay y P F := by
  rw [p2QuadSurrogate_def, powerWeightedDelay_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [p2QuadAux_apply, Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u), mul_one_div]

/-- Exact global minimization equivalence: for any constraint set `C` and active subset
`C_act = {pf ∈ C | (∀ u, 0 < powerUserRate pf.1 u) ∧ ∀ u j, 0 < y.edgeFrac u j → 0 < pf.2 u j}`,
`pfStar ∈ C_act` minimizes `MECNetwork.powerWeightedDelay y` over `C_act` if and only if there
exists `tStar > 0` such that `(pfStar, tStar)` jointly minimizes `MECNetwork.p2QuadSurrogate y`
over `C_act ×ˢ {t | ∀ u, 0 < t u}`. -/
theorem isMinOn_powerWeightedDelay_iff_exists_isMinOn_p2QuadSurrogate
    {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (pfStar : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpfStar : pfStar ∈ C ∧ (∀ u : Fin U, 0 < net.powerUserRate pfStar.1 u) ∧
      ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pfStar.2 u j) :
    IsMinOn (fun pf ↦ net.powerWeightedDelay y pf.1 pf.2)
        {pf ∈ C | (∀ u : Fin U, 0 < net.powerUserRate pf.1 u) ∧
          ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} pfStar ↔
      ∃ tStar : Fin U → ℝ, (∀ u : Fin U, 0 < tStar u) ∧
        IsMinOn (fun q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) × (Fin U → ℝ) ↦
            net.p2QuadSurrogate y q.1.1 q.1.2 q.2)
          ({pf ∈ C | (∀ u : Fin U, 0 < net.powerUserRate pf.1 u) ∧
              ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} ×ˢ
            {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u}) (pfStar, tStar) := by
  constructor
  · intro hMin
    refine ⟨net.p2QuadAux pfStar.1, fun u ↦ p2QuadAux_pos net (hpfStar.2.1 u), ?_⟩
    rintro ⟨pf, t⟩ ⟨hpf, ht⟩
    change net.p2QuadSurrogate y pfStar.1 pfStar.2 (net.p2QuadAux pfStar.1) ≤
      net.p2QuadSurrogate y pf.1 pf.2 t
    rw [p2QuadSurrogate_p2QuadAux net y pfStar.1 pfStar.2 hpfStar.2.1]
    exact (hMin hpf).trans (powerWeightedDelay_le_p2QuadSurrogate hNet hy pf.1 pf.2 ht
      (fun u _ ↦ hpf.2.1 u))
  · rintro ⟨tStar, htStar, hMin⟩ pf hpf
    have hLow : net.powerWeightedDelay y pfStar.1 pfStar.2 ≤
        net.p2QuadSurrogate y pfStar.1 pfStar.2 tStar :=
      powerWeightedDelay_le_p2QuadSurrogate hNet hy pfStar.1 pfStar.2 htStar
        (fun u _ ↦ hpfStar.2.1 u)
    have hMem : (pf, net.p2QuadAux pf.1) ∈
        {pf ∈ C | (∀ u : Fin U, 0 < net.powerUserRate pf.1 u) ∧
          ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} ×ˢ
        {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u} :=
      Set.mk_mem_prod hpf (fun u ↦ p2QuadAux_pos net (hpf.2.1 u))
    have hMid := hMin hMem
    change net.p2QuadSurrogate y pfStar.1 pfStar.2 tStar ≤
      net.p2QuadSurrogate y pf.1 pf.2 (net.p2QuadAux pf.1) at hMid
    rw [p2QuadSurrogate_p2QuadAux net y pf.1 pf.2 hpf.2.1] at hMid
    exact hLow.trans hMid

end QuadraticTransformDelay

/-! ### Repaired Lemma 2: Logarithmic SINR rate surrogate and convexity -/

section RateConvexification

variable {M N K U : ℕ}

/-- Inside argument `1 + 2 z_{u,n} \sqrt{h_{u,m_u,n} p_{u,n}} - z_{u,n}^2 (I_{u,n}(\mathbf{P}) +
\sigma^2)` of the logarithmic SINR rate surrogate. -/
noncomputable def MECNetwork.rateSurrogateArg (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  1 + Optimization.quadMaxSurrogate
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower) (Z u n)

/-- Functional unfolding of `MECNetwork.rateSurrogateArg`. -/
lemma rateSurrogateArg_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.rateSurrogateArg P Z = fun u n ↦ 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogateArg`. -/
@[simp, grind =]
lemma rateSurrogateArg_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogateArg P Z u n = 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Concave per-subchannel rate surrogate `\hat{r}_{u,n}(\mathbf{P}, z_{u,n}) = B \log_2(1 + 2
z_{u,n} \sqrt{h_{u,m_u,n} p_{u,n}} - z_{u,n}^2 (I_{u,n}(\mathbf{P}) + \sigma^2))`. -/
noncomputable def MECNetwork.rateSurrogate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  Optimization.logSinrSurrogate net.bandwidth
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower) (Z u n)

/-- Functional unfolding of `MECNetwork.rateSurrogate`. -/
lemma rateSurrogate_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.rateSurrogate P Z = fun u n ↦ Optimization.logSinrSurrogate net.bandwidth
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogate`. -/
@[simp, grind =]
lemma rateSurrogate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogate P Z u n = Optimization.logSinrSurrogate net.bandwidth
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Expressing `MECNetwork.rateSurrogate` in terms of `MECNetwork.rateSurrogateArg`. -/
lemma rateSurrogate_eq_bandwidth_mul_logb (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogate P Z u n = net.bandwidth * Real.logb 2 (net.rateSurrogateArg P Z u n) := by
  rw [rateSurrogate_apply, Optimization.logSinrSurrogate_def, rateSurrogateArg_apply]

/-- Concave total user data-rate surrogate `\hat{R}_u(\mathbf{P}, \mathbf{Z}) =
\sum_{n \in \mathcal{N}} \hat{r}_{u,n}(\mathbf{P}, z_{u,n})`. -/
noncomputable def MECNetwork.totalRateSurrogate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.rateSurrogate P Z u n

/-- Functional unfolding of `MECNetwork.totalRateSurrogate`. -/
lemma totalRateSurrogate_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.totalRateSurrogate P Z = fun u ↦ ∑ n : Fin N, net.rateSurrogate P Z u n := rfl

/-- Pointwise evaluation of `MECNetwork.totalRateSurrogate`. -/
@[simp, grind =]
lemma totalRateSurrogate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) :
    net.totalRateSurrogate P Z u = ∑ n : Fin N, net.rateSurrogate P Z u n := rfl

/-- Closed-form optimal SINR auxiliary variable
`z_{u,n}^*(\mathbf{P}) = \sqrt{h_{u,m_u,n} p_{u,n}} / (I_{u,n}(\mathbf{P}) + \sigma^2)`. -/
noncomputable def MECNetwork.rateSurrogateAux (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  Optimization.quadMaxAux
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower)

/-- Functional unfolding of `MECNetwork.rateSurrogateAux`. -/
lemma rateSurrogateAux_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.rateSurrogateAux P = fun u n ↦ Optimization.quadMaxAux
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogateAux`. -/
@[simp, grind =]
lemma rateSurrogateAux_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogateAux P u n = Optimization.quadMaxAux
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) := rfl

/-- Nonnegativity of `MECNetwork.rateSurrogateAux` for entrywise nonnegative power matrices. -/
theorem rateSurrogateAux_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.rateSurrogateAux P u n := by
  rw [rateSurrogateAux_apply]
  exact Optimization.quadMaxAux_nonneg
    (mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n))
    (add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos)

/-- Per-subchannel rate minorization: `net.rateSurrogate P Z u n ≤ net.powerSubchannelRate P u n`
whenever `0 ≤ P` and `0 < net.rateSurrogateArg P Z u n`. -/
theorem rateSurrogate_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N)
    (hPos : 0 < net.rateSurrogateArg P Z u n) :
    net.rateSurrogate P Z u n ≤ net.powerSubchannelRate P u n := by
  rw [rateSurrogate_apply, powerSubchannelRate_apply]
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  have hPos' : 0 < 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := by
    simpa only [rateSurrogateArg_apply] using hPos
  have hle := Optimization.logSinrSurrogate_le hNet.bandwidth_pos.le hs hd hPos'
  simpa only [mul_comm (net.channelGain u (net.assignedServer u) n) (P u n),
    add_comm (net.powerInterference P u n) net.noisePower] using hle

/-- Total user rate minorization: `net.totalRateSurrogate P Z u ≤ net.powerUserRate P u` whenever
`0 ≤ P` and `0 < net.rateSurrogateArg P Z u n` for all subchannels `n`. -/
theorem totalRateSurrogate_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U)
    (hPos : ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) :
    net.totalRateSurrogate P Z u ≤ net.powerUserRate P u := by
  rw [totalRateSurrogate_apply, powerUserRate_apply]
  exact Finset.sum_le_sum fun n _ ↦ rateSurrogate_le hNet hP Z u n (hPos n)

/-- Strict positivity of `net.rateSurrogateArg P (net.rateSurrogateAux P) u n` for entrywise
nonnegative power matrices. -/
theorem one_add_rateSurrogateArg_aux_pos {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 < net.rateSurrogateArg P (net.rateSurrogateAux P) u n := by
  rw [rateSurrogateArg_apply, rateSurrogateAux_apply]
  exact Optimization.one_add_quadMaxSurrogate_quadMaxAux_pos
    (mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n))
    (add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos)

/-- Exact recovery of `net.powerSubchannelRate P u n` by `net.rateSurrogate` at
`Z = net.rateSurrogateAux P`. -/
theorem rateSurrogate_rateSurrogateAux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) :
    net.rateSurrogate P (net.rateSurrogateAux P) u n = net.powerSubchannelRate P u n := by
  rw [rateSurrogate_apply, rateSurrogateAux_apply, powerSubchannelRate_apply]
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  rw [Optimization.logSinrSurrogate_quadMaxAux hs hd,
    mul_comm (net.channelGain u (net.assignedServer u) n) (P u n),
    add_comm (net.powerInterference P u n) net.noisePower]

/-- Exact recovery of `net.powerUserRate P u` by `net.totalRateSurrogate` at
`Z = net.rateSurrogateAux P`. -/
theorem totalRateSurrogate_rateSurrogateAux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') (u : Fin U) :
    net.totalRateSurrogate P (net.rateSurrogateAux P) u = net.powerUserRate P u := by
  rw [totalRateSurrogate_apply, powerUserRate_apply]
  exact Finset.sum_congr rfl fun n _ ↦ rateSurrogate_rateSurrogateAux hNet hP u n

private lemma convex_nonnegPowerSet (U N : ℕ) :
    Convex ℝ {P : Fin U → Fin N → ℝ | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb _ u' n'
  exact add_nonneg (mul_nonneg ha (hP₁ u' n')) (mul_nonneg hb (hP₂ u' n'))

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_insert hi]

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_insert hi]

private lemma concaveOn_rateSurrogateArg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n')
    (u : Fin U) (n : Fin N) :
    ConcaveOn ℝ {P : Fin U → Fin N → ℝ | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'}
      (fun P ↦ net.rateSurrogateArg P Z u n) := by
  let C₀ : Set (Fin U → Fin N → ℝ) := {P | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'}
  have hC₀ : Convex ℝ C₀ := convex_nonnegPowerSet U N
  have hCoord : ConcaveOn ℝ C₀ (fun P : Fin U → Fin N → ℝ ↦ P u n) :=
    ⟨hC₀, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]⟩
  have hSqrt : ConcaveOn ℝ C₀
      (fun P ↦ Real.sqrt (net.channelGain u (net.assignedServer u) n * P u n)) := by
    have hSub : {P ∈ C₀ | 0 ≤ P u n} = C₀ := by ext P; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h u n⟩⟩
    have hComp := Optimization.concaveOn_sqrt_mul_comp
      (hNet.channelGain_nonneg u (net.assignedServer u) n) hC₀ hCoord
    rwa [hSub] at hComp
  have hSqrtScaled : ConcaveOn ℝ C₀
      (fun P ↦ 2 * Z u n * Real.sqrt (net.channelGain u (net.assignedServer u) n * P u n)) :=
    (hSqrt.smul (mul_nonneg zero_le_two (hZ u n))).congr fun P _ ↦ by
      simp only [smul_eq_mul, mul_assoc]
  have hDen : ConvexOn ℝ C₀ (fun P ↦ net.powerInterference P u n + net.noisePower) := by
    refine ⟨hC₀, fun P₁ _ P₂ _ a b _ _ hab ↦ ?_⟩
    simp only [powerInterference_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hLin :
        ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          (a * P₁ u' n + b * P₂ u' n) * net.channelGain u' (net.assignedServer u) n +
          net.noisePower =
        a * (∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          P₁ u' n * net.channelGain u' (net.assignedServer u) n + net.noisePower) +
        b * (∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          P₂ u' n * net.channelGain u' (net.assignedServer u) n + net.noisePower) := by
      calc
        ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
            (a * P₁ u' n + b * P₂ u' n) * net.channelGain u' (net.assignedServer u) n +
            net.noisePower
            = ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
                (a * (P₁ u' n * net.channelGain u' (net.assignedServer u) n) +
                  b * (P₂ u' n * net.channelGain u' (net.assignedServer u) n)) +
                (a + b) * net.noisePower := by
              rw [hab, one_mul]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
              ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    exact le_of_eq hLin
  have hNegTerm : ConcaveOn ℝ C₀
      (fun P ↦ - ((Z u n) ^ 2 * (net.powerInterference P u n + net.noisePower))) :=
    (hDen.smul (sq_nonneg (Z u n))).neg
  refine (((concaveOn_const (1 : ℝ) hC₀).add hSqrtScaled).add hNegTerm).congr fun P _ ↦ ?_
  simp only [Pi.add_apply, rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def,
    sub_eq_add_neg, add_assoc]

/-- Concavity of `P ↦ net.rateSurrogate P Z u n` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ 0 < net.rateSurrogateArg P Z u n}` for fixed `Z ≥ 0`. -/
theorem concaveOn_rateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n')
    (u : Fin U) (n : Fin N) :
    ConcaveOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧ 0 < net.rateSurrogateArg P Z u n}
      (fun P ↦ net.rateSurrogate P Z u n) := by
  have hLog := Optimization.concaveOn_logb_comp one_lt_two (convex_nonnegPowerSet U N)
    (concaveOn_rateSurrogateArg hNet hZ u n)
  refine (hLog.smul hNet.bandwidth_pos.le).congr fun P _ ↦ ?_
  simp only [smul_eq_mul, rateSurrogate_eq_bandwidth_mul_logb]

/-- Concavity of `P ↦ net.totalRateSurrogate P Z u` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ ∀ n, 0 < net.rateSurrogateArg P Z u n}` for fixed `Z ≥ 0`. -/
theorem concaveOn_totalRateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n') (u : Fin U) :
    ConcaveOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n}
      (fun P ↦ net.totalRateSurrogate P Z u) := by
  let D : Set (Fin U → Fin N → ℝ) :=
    {P | (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
      ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n}
  have hD : Convex ℝ D := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    refine ⟨convex_nonnegPowerSet U N hP₁.1 hP₂.1 ha hb hab, fun n ↦ ?_⟩
    exact ((concaveOn_rateSurrogate hNet hZ u n).1 ⟨hP₁.1, hP₁.2 n⟩ ⟨hP₂.1, hP₂.2 n⟩
      ha hb hab).2
  have hSum := concaveOn_finset_sum hD Finset.univ (fun n P ↦ net.rateSurrogate P Z u n)
    (fun n _ ↦ (concaveOn_rateSurrogate hNet hZ u n).subset (fun P hP ↦ ⟨hP.1, hP.2 n⟩) hD)
  exact hSum.congr fun P _ ↦ (totalRateSurrogate_apply net P Z u).symm

/-- Convexity of `P ↦ 1 / (net.totalRateSurrogate P Z u) ^ 2` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ (∀ n, 0 < net.rateSurrogateArg P Z u n) ∧
0 < net.totalRateSurrogate P Z u}` for fixed `Z ≥ 0`. -/
theorem convexOn_inv_sq_totalRateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n') (u : Fin U) :
    ConvexOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          (∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) ∧
          0 < net.totalRateSurrogate P Z u}
      (fun P ↦ 1 / (net.totalRateSurrogate P Z u) ^ 2) := by
  have hConc := concaveOn_totalRateSurrogate hNet hZ u
  have hConv := Optimization.convexOn_inv_sq_comp hConc.1 hConc
  have hSetEq :
      {P ∈ {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n} |
        0 < net.totalRateSurrogate P Z u} =
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          (∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) ∧
          0 < net.totalRateSurrogate P Z u} := by
    ext P
    simp only [Set.mem_ofPred_eq, and_assoc]
  rwa [hSetEq] at hConv

end RateConvexification

/-! ### Full two-stage delay surrogate and joint convexity in `(P, F)` -/

section TwoStageDelaySurrogate

variable {M N K U : ℕ}

/-- Full two-stage convex upper-bound surrogate for `MECNetwork.powerWeightedDelay` combining the
Shen–Yu communication-delay quadratic transform (`t`) and the concave logarithmic SINR rate
surrogate (`Z`). -/
noncomputable def MECNetwork.delaySurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (net.offloadedBits y u *
          Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.delaySurrogate`. -/
lemma delaySurrogate_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) :
    net.delaySurrogate y t Z P F = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

private lemma quadMinSurrogate_one_antitone {t r₁ r₂ : ℝ}
    (ht : 0 < t) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    Optimization.quadMinSurrogate 1 r₂ t ≤ Optimization.quadMinSurrogate 1 r₁ t := by
  rw [Optimization.quadMinSurrogate_def, Optimization.quadMinSurrogate_def]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hle
  have hden_pos : 0 < 4 * t * r₁ ^ 2 := by positivity
  have hden_le : 4 * t * r₁ ^ 2 ≤ 4 * t * r₂ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith [one_div_le_one_div_of_le hden_pos hden_le]

/-- Stage-two majorization: `MECNetwork.p2QuadSurrogate` is bounded above by
`MECNetwork.delaySurrogate` on the positive-surrogate-rate domain. -/
theorem p2QuadSurrogate_le_delaySurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < net.totalRateSurrogate P Z u) :
    net.p2QuadSurrogate y P F t ≤ net.delaySurrogate y t Z P F := by
  rw [p2QuadSurrogate_def, delaySurrogate_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
  have hBits : 0 ≤ net.offloadedBits y u := offloadedBits_nonneg_of_nonneg hNet hy u
  have hRateLe : net.totalRateSurrogate P Z u ≤ net.powerUserRate P u :=
    totalRateSurrogate_le hNet hP Z u (hArg u)
  have hQuad :
      net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) ≤
      net.offloadedBits y u *
        Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) :=
    mul_le_mul_of_nonneg_left (quadMinSurrogate_one_antitone (ht u) (hSurr u) hRateLe) hBits
  linarith

/-- End-to-end majorization: `MECNetwork.powerWeightedDelay` is bounded above by
`MECNetwork.delaySurrogate`. -/
theorem powerWeightedDelay_le_delaySurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < net.totalRateSurrogate P Z u) :
    net.powerWeightedDelay y P F ≤ net.delaySurrogate y t Z P F := by
  have hRatePos : ∀ u : Fin U, 0 < net.offloadedBits y u → 0 < net.powerUserRate P u :=
    fun u _ ↦ (hSurr u).trans_le (totalRateSurrogate_le hNet hP Z u (hArg u))
  exact (powerWeightedDelay_le_p2QuadSurrogate hNet hy P F ht hRatePos).trans
    (p2QuadSurrogate_le_delaySurrogate hNet hy hP F ht Z hArg hSurr)

/-- Exact tangency of `MECNetwork.delaySurrogate` to `MECNetwork.powerWeightedDelay` at
`(t, Z) = (net.p2QuadAux P, net.rateSurrogateAux P)`. -/
theorem delaySurrogate_aux_eq {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (y : OffloadingPlan M U)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
      net.powerWeightedDelay y P F := by
  rw [delaySurrogate_def, powerWeightedDelay_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [totalRateSurrogate_rateSurrogateAux hNet hP u, p2QuadAux_apply,
    Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u), mul_one_div]

/-- Combined two-stage global minimization equivalence unifying Lemma 1 and Lemma 2: on the active
domain `C_act = {pf ∈ C | (∀ u n, 0 ≤ pf.1 u n) ∧ (∀ u, 0 < powerUserRate pf.1 u) ∧
∀ u j, 0 < y.edgeFrac u j → 0 < pf.2 u j}`, `pfStar ∈ C_act` minimizes
`MECNetwork.powerWeightedDelay y` over `C_act` if and only if there exist auxiliary variables
`(tStar, ZStar)` in the positive-surrogate domain minimizing `MECNetwork.delaySurrogate y`. -/
theorem isMinOn_powerWeightedDelay_iff_exists_isMinOn_delaySurrogate
    {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (pfStar : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpfStar : pfStar ∈ C ∧ (∀ u n, 0 ≤ pfStar.1 u n) ∧
      (∀ u : Fin U, 0 < net.powerUserRate pfStar.1 u) ∧
      ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pfStar.2 u j) :
    IsMinOn (fun pf ↦ net.powerWeightedDelay y pf.1 pf.2)
        {pf ∈ C | (∀ u n, 0 ≤ pf.1 u n) ∧ (∀ u : Fin U, 0 < net.powerUserRate pf.1 u) ∧
          ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} pfStar ↔
      ∃ (tStar : Fin U → ℝ) (ZStar : Fin U → Fin N → ℝ),
        (∀ u, 0 < tStar u) ∧
        (∀ u n, 0 < net.rateSurrogateArg pfStar.1 ZStar u n) ∧
        (∀ u, 0 < net.totalRateSurrogate pfStar.1 ZStar u) ∧
        IsMinOn
          (fun q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) ×
              (Fin U → ℝ) × (Fin U → Fin N → ℝ) ↦
            net.delaySurrogate y q.2.1 q.2.2 q.1.1 q.1.2)
          {q | q.1 ∈ C ∧ (∀ u n, 0 ≤ q.1.1 u n) ∧
            (∀ u : Fin U, 0 < net.powerUserRate q.1.1 u) ∧
            (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < q.1.2 u j) ∧
            (∀ u, 0 < q.2.1 u) ∧
            (∀ u n, 0 < net.rateSurrogateArg q.1.1 q.2.2 u n) ∧
            (∀ u, 0 < net.totalRateSurrogate q.1.1 q.2.2 u)}
          (pfStar, tStar, ZStar) := by
  constructor
  · intro hMin
    have htStar : ∀ u, 0 < net.p2QuadAux pfStar.1 u :=
      fun u ↦ p2QuadAux_pos net (hpfStar.2.2.1 u)
    have hArgStar : ∀ u n, 0 < net.rateSurrogateArg pfStar.1 (net.rateSurrogateAux pfStar.1) u n :=
      fun u n ↦ one_add_rateSurrogateArg_aux_pos hNet hpfStar.2.1 u n
    have hTotStar : ∀ u, 0 < net.totalRateSurrogate pfStar.1 (net.rateSurrogateAux pfStar.1) u :=
      fun u ↦ by
        rw [totalRateSurrogate_rateSurrogateAux hNet hpfStar.2.1 u]
        exact hpfStar.2.2.1 u
    refine ⟨net.p2QuadAux pfStar.1, net.rateSurrogateAux pfStar.1, htStar, hArgStar, hTotStar, ?_⟩
    rintro ⟨pf, t, Z⟩ ⟨hpfC, hP, hR, hF, ht, hArg, hTot⟩
    change net.delaySurrogate y (net.p2QuadAux pfStar.1) (net.rateSurrogateAux pfStar.1)
        pfStar.1 pfStar.2 ≤ net.delaySurrogate y t Z pf.1 pf.2
    rw [delaySurrogate_aux_eq hNet y hpfStar.2.1 pfStar.2 hpfStar.2.2.1]
    exact (hMin ⟨hpfC, hP, hR, hF⟩).trans
      (powerWeightedDelay_le_delaySurrogate hNet hy hP pf.2 ht Z hArg hTot)
  · rintro ⟨tStar, ZStar, htStar, hArgStar, hTotStar, hMin⟩ pf ⟨hpfC, hP, hR, hF⟩
    have hLow : net.powerWeightedDelay y pfStar.1 pfStar.2 ≤
        net.delaySurrogate y tStar ZStar pfStar.1 pfStar.2 :=
      powerWeightedDelay_le_delaySurrogate hNet hy hpfStar.2.1 pfStar.2 htStar ZStar
        hArgStar hTotStar
    have ht : ∀ u, 0 < net.p2QuadAux pf.1 u := fun u ↦ p2QuadAux_pos net (hR u)
    have hArg : ∀ u n, 0 < net.rateSurrogateArg pf.1 (net.rateSurrogateAux pf.1) u n :=
      fun u n ↦ one_add_rateSurrogateArg_aux_pos hNet hP u n
    have hTot : ∀ u, 0 < net.totalRateSurrogate pf.1 (net.rateSurrogateAux pf.1) u := fun u ↦ by
      rw [totalRateSurrogate_rateSurrogateAux hNet hP u]
      exact hR u
    have hMem : (pf, net.p2QuadAux pf.1, net.rateSurrogateAux pf.1) ∈
        {q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) ×
            (Fin U → ℝ) × (Fin U → Fin N → ℝ) |
          q.1 ∈ C ∧ (∀ u n, 0 ≤ q.1.1 u n) ∧
          (∀ u : Fin U, 0 < net.powerUserRate q.1.1 u) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < q.1.2 u j) ∧
          (∀ u, 0 < q.2.1 u) ∧
          (∀ u n, 0 < net.rateSurrogateArg q.1.1 q.2.2 u n) ∧
          (∀ u, 0 < net.totalRateSurrogate q.1.1 q.2.2 u)} :=
      ⟨hpfC, hP, hR, hF, ht, hArg, hTot⟩
    have hMid := hMin hMem
    change net.delaySurrogate y tStar ZStar pfStar.1 pfStar.2 ≤
      net.delaySurrogate y (net.p2QuadAux pf.1) (net.rateSurrogateAux pf.1) pf.1 pf.2 at hMid
    rw [delaySurrogate_aux_eq hNet y hP pf.2 hR] at hMid
    exact hLow.trans hMid

private def cpuCoordProj (U M : ℕ) (u : Fin U) (j : Fin M) :
    ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) →ₗ[ℝ] ℝ where
  toFun pf := pf.2 u j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma convex_posCombo {a b x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- Joint convexity of `pf ↦ net.delaySurrogate y t Z pf.1 pf.2` with respect to
`pf = (P, F)` on the domain where `P ≥ 0`, `F > 0`, `0 < net.rateSurrogateArg P Z u n`, and
`0 < net.totalRateSurrogate P Z u` for fixed `y ≥ 0`, `t > 0`, and `Z ≥ 0`. -/
theorem convexOn_delaySurrogate_power_compute {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u : Fin U, ∀ n : Fin N, 0 ≤ Z u n) :
    ConvexOn ℝ
      {pf : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ) |
        (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 < pf.2 u j) ∧
          (∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
          (∀ u : Fin U, 0 < net.totalRateSurrogate pf.1 Z u)}
      (fun pf ↦ net.delaySurrogate y t Z pf.1 pf.2) := by
  let S : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) :=
    {pf | (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < pf.2 u j) ∧
      (∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
      (∀ u : Fin U, 0 < net.totalRateSurrogate pf.1 Z u)}
  have hS : Convex ℝ S := by
    intro pf₁ h₁ pf₂ h₂ a b ha hb hab
    refine ⟨convex_nonnegPowerSet U N h₁.1 h₂.1 ha hb hab, fun u j ↦ ?_, fun u n ↦ ?_, fun u ↦ ?_⟩
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact convex_posCombo (h₁.2.1 u j) (h₂.2.1 u j) ha hb hab
    · exact ((concaveOn_rateSurrogate hNet hZ u n).1 ⟨h₁.1, h₁.2.2.1 u n⟩
        ⟨h₂.1, h₂.2.2.1 u n⟩ ha hb hab).2
    · have hConc := (concaveOn_totalRateSurrogate hNet hZ u).2 ⟨h₁.1, h₁.2.2.1 u⟩
        ⟨h₂.1, h₂.2.2.1 u⟩ ha hb hab
      exact (convex_posCombo (h₁.2.2.2 u) (h₂.2.2.2 u) ha hb hab).trans_le hConc
  have hComm : ∀ u : Fin U, ConvexOn ℝ S
      (fun pf ↦ net.offloadedBits y u *
        Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u)) := by
    intro u
    have hInvSq : ConvexOn ℝ S (fun pf ↦ 1 / (net.totalRateSurrogate pf.1 Z u) ^ 2) :=
      ((convexOn_inv_sq_totalRateSurrogate hNet hZ u).comp_linearMap
        (LinearMap.fst ℝ (Fin U → Fin N → ℝ) (Fin U → Fin M → ℝ))).subset
        (fun pf hpf ↦ ⟨hpf.1, hpf.2.2.1 u, hpf.2.2.2 u⟩) hS
    have hCoeff : 0 ≤ net.offloadedBits y u / (4 * t u) :=
      div_nonneg (offloadedBits_nonneg_of_nonneg hNet hy u) (by positivity [ht u])
    refine ((convexOn_const (net.offloadedBits y u * t u) hS).add (hInvSq.smul hCoeff)).congr
      fun pf _ ↦ ?_
    simp only [Pi.add_apply, Optimization.quadMinSurrogate_def, smul_eq_mul]
    ring
  have hComp : ∀ u : Fin U, ConvexOn ℝ S (fun pf ↦ net.offloadCompDelay pf.2 y u) := by
    intro u
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin M)), ConvexOn ℝ S
        (fun pf ↦ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / pf.2 u j) := by
      intro j _
      have hNum : 0 ≤ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u :=
        mul_nonneg (mul_nonneg (hy u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le
      exact ((Optimization.convexOn_Ioi_const_div hNum).comp_linearMap
        (cpuCoordProj U M u j)).subset (fun pf hpf ↦ hpf.2.1 u j) hS
    exact (convexOn_finset_sum hS Finset.univ _ hTerm).congr fun pf _ ↦
      (offloadCompDelay_apply net pf.2 y u).symm
  have hUser : ∀ (k : Fin K) (u : Fin U), ConvexOn ℝ S
      (fun pf ↦ net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay pf.2 y u - net.delayThreshold k)) := by
    intro k u
    have hInner := (((hComm u).add (convexOn_const (net.handoffDelaySum y u) hS)).add
      (hComp u)).add_const (- net.delayThreshold k)
    refine (hInner.smul (hNet.sliceWeight_pos k).le).congr fun pf _ ↦ ?_
    simp only [Pi.add_apply, smul_eq_mul, sub_eq_add_neg]
  have hSlice : ∀ k ∈ (Finset.univ : Finset (Fin K)), ConvexOn ℝ S
      (fun pf ↦ ∑ u ∈ net.sliceUsers k, net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay pf.2 y u - net.delayThreshold k)) :=
    fun k _ ↦ convexOn_finset_sum hS (net.sliceUsers k) _ (fun u _ ↦ hUser k u)
  exact (convexOn_finset_sum hS Finset.univ _ hSlice).congr fun pf _ ↦
    (delaySurrogate_def net y t Z pf.1 pf.2).symm

end TwoStageDelaySurrogate

/-! ### Non-vacuity witness on a 2-cell interfering MEC network -/

section Witness

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness with nonzero cross-cell interference
showing that well-formedness, offloading feasibility, positive rates, positive surrogate arguments,
positive CPU allocations, exact surrogate tangency, and strict majorization gap off the auxiliary
optimum are simultaneously inhabited. -/
theorem exists_convexification_surrogate_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → ℝ)
      (t' : Fin 2 → ℝ) (Z' : Fin 2 → Fin 2 → ℝ),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      (∀ u n, 0 ≤ P u n) ∧
      (∀ u j, 0 < F u j) ∧
      (∀ u, 0 < net.powerUserRate P u) ∧
      (∀ u, 0 < t' u) ∧
      (∀ u n, 0 ≤ Z' u n) ∧
      (∀ u n, 0 < net.rateSurrogateArg P Z' u n) ∧
      (∀ u, 0 < net.totalRateSurrogate P Z' u) ∧
      net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
        net.powerWeightedDelay y P F ∧
      net.powerWeightedDelay y P F < net.delaySurrogate y t' Z' P F := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let y : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let F : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let t' : Fin 2 → ℝ := fun _ ↦ 1
  let Z' : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]; split_ifs <;> norm_num
  have hCell : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u'; simp [mem_cellUsers_iff, net, eq_comm]
  have hy : net.IsOffloadingFeasible y := ⟨fun u ↦ by fin_cases u <;> simp [net, y] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [net, y] <;> norm_num,
    fun u ↦ by fin_cases u <;> simp [y] <;> norm_num, fun _ ↦ by simp [y]; norm_num,
    fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y] <;> norm_num⟩
  have hP : ∀ u n : Fin 2, 0 ≤ P u n := fun _ _ ↦ by norm_num [P]
  have hF : ∀ u j : Fin 2, 0 < F u j := fun _ _ ↦ by norm_num [F]
  have hRate : ∀ u : Fin 2, 0 < net.powerUserRate P u := fun u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet hP
      (powerSubchannelRate_pos_of_pos hNet hP (n := 0) (by norm_num [P]) (by norm_num [net]))
  have ht' : ∀ u : Fin 2, 0 < t' u := fun _ ↦ by norm_num [t']
  have hZ' : ∀ u n : Fin 2, 0 ≤ Z' u n := fun _ _ ↦ by norm_num [Z']
  have hInt : ∀ u n : Fin 2, net.powerInterference P u n = 1 := fun u n ↦ by
    rw [powerInterference_apply, Finset.sum_erase_eq_sub (Finset.mem_univ (net.assignedServer u))]
    simp [hCell, net, P]
    norm_num
  have hArgVal : ∀ u n : Fin 2, net.rateSurrogateArg P Z' u n = 3 / 2 := fun u n ↦ by
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hInt u n]
    simp only [net, P, Z', one_mul, Real.sqrt_one]
    norm_num
  have hArg : ∀ u n : Fin 2, 0 < net.rateSurrogateArg P Z' u n := fun u n ↦ by
    rw [hArgVal u n]; norm_num
  have hTotSurr : ∀ u : Fin 2, 0 < net.totalRateSurrogate P Z' u := fun u ↦ by
    rw [totalRateSurrogate_apply]
    refine Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty
    rw [rateSurrogate_eq_bandwidth_mul_logb, hArgVal u n]
    exact mul_pos hNet.bandwidth_pos (Real.logb_pos one_lt_two (by norm_num))
  have hTang : net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
      net.powerWeightedDelay y P F := delaySurrogate_aux_eq hNet y hP F hRate
  have hGap : net.powerWeightedDelay y P F < net.delaySurrogate y t' Z' P F := by
    have h1 : net.powerWeightedDelay y P F < net.p2QuadSurrogate y P F t' := by
      rw [powerWeightedDelay_def, p2QuadSurrogate_def]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty ⟨k, by simp [net]⟩ fun u _ ↦ ?_
      refine mul_lt_mul_of_pos_left ?_ (hNet.sliceWeight_pos k)
      have hBitsPos : 0 < net.offloadedBits y u := by
        fin_cases u <;> simp [net, y]
      have hSubRateVal : ∀ n : Fin 2, net.powerSubchannelRate P u n = Real.logb 2 (3 / 2) :=
        fun n ↦ by
          rw [powerSubchannelRate_apply, hInt u n]
          simp only [net, P, one_mul]; norm_num
      have hUserRateVal : net.powerUserRate P u = 2 * Real.logb 2 (3 / 2) := by
        rw [powerUserRate_apply, Fin.sum_univ_two, hSubRateVal 0, hSubRateVal 1]; ring
      have hGt : 1 < 4 * Real.logb 2 (3 / 2) := by
        have hpow : (2 : ℝ) < (3 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
        have hlog : Real.logb 2 2 < Real.logb 2 ((3 / 2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_lt_logb one_lt_two (by norm_num) hpow
        rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog
        simpa using hlog
      have hNe : t' u ≠ Optimization.quadMinAux 1 (net.powerUserRate P u) := by
        rw [Optimization.quadMinAux_def, hUserRateVal]
        intro hEq
        have ht1 : t' u = 1 := rfl
        rw [ht1] at hEq
        have hpos : 0 < 4 * Real.logb 2 (3 / 2) := by linarith
        have hEq' : (1 : ℝ) = 1 / (4 * Real.logb 2 (3 / 2)) := by
          calc
            (1 : ℝ) = 1 / (2 * 1 * (2 * Real.logb 2 (3 / 2))) := hEq
            _ = 1 / (4 * Real.logb 2 (3 / 2)) := by ring_nf
        have hMul : 4 * Real.logb 2 (3 / 2) = 1 := by
          have := (eq_div_iff hpos.ne').mp hEq'
          linarith
        linarith
      have hDivLt := Optimization.div_lt_quadMinSurrogate zero_lt_one (hRate u) (ht' u) hNe
      rw [one_div] at hDivLt
      have hMulLt := mul_lt_mul_of_pos_left hDivLt hBitsPos
      rw [← div_eq_mul_inv] at hMulLt
      linarith
    exact h1.trans_le
      (p2QuadSurrogate_le_delaySurrogate hNet hy.edgeFrac_nonneg hP F ht' Z' hArg hTotSurr)
  exact ⟨net, y, P, F, t', Z', hNet, hy, hP, hF, hRate, ht', hZ', hArg, hTotSurr, hTang, hGap⟩

end Witness

end Papers.arxiv_2101_03405
