module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2108_06007.ContinuousAoI

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# MDP State Space, Actions, Transition Kernel, Costs, and Policy Rollouts

Formalization of the Markov decision process (MDP) formulation, state-action spaces, transition
probabilities, per-stage costs, discounted and average-cost objectives, and threshold policy
structures for status update with sleep, sense, and transmit actions.

## Main declarations

- **State and action spaces**:
  `AoIState`, `AoIState.init`, `AoIState.one_le_aoiR`, `AoIState.stepSleep`,
  `AoIState.stepRetransmitSucc`, `AoIState.stepSenseOnly`, `AoIState.ofNextSlotAges`,
  `StatusUpdateAction`, `StatusUpdateAction.sense`, `StatusUpdateAction.transmit`,
  `StatusUpdateAction.priority`, `ReducedAction`, `ReducedAction.toAction`,
  `ReducedAction.priority`.
- **System parameters, transition probabilities, and stage costs**:
  `StatusUpdateParams`, `twoPointPMF`, `tsum_twoPointPMF_toReal_mul`, `transitionPMF`,
  `transitionPMF_def`, `transitionPMF_apply_sleep`, `transitionPMF_apply_retransmit`,
  `transitionPMF_apply_senseOnly`, `transitionPMF_apply_senseTransmit`,
  `tsum_transitionPMF_toReal_mul`, `transitionPMF_support_aoiR_le`, `stageEnergy`, `stageCost`.
- **Policies, rollouts, discounted cost, average cost, and threshold policies**:
  `HistoryPolicy`, `MarkovPolicy`, `StationaryPolicy`, `DeterministicPolicy`, `historyDistAt`,
  `stateDistAt`, `stageExpectedAoIR`, `stageExpectedEnergy`, `stageExpectedCost`,
  `discountedCost`, `tendsto_finiteHorizonDiscountedCost`, `discountedCost_le`,
  `finiteHorizonAvgAoIR`, `finiteHorizonAvgEnergy`, `finiteHorizonAvgCost`, `HasAvgAoIR`,
  `HasAvgEnergy`, `HasAvgCost`, `avgCostLimsup`, `ThresholdPolicy`, `ThresholdPolicy.toPolicy`,
  `twoThresholdPolicy`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section II.C,
Section III, Section IV Proposition 3, and Section V Theorem 2):

- **Section II.C (`MDP Problem Formulation`)**:
  - State space $\mathcal{A} = \{(i, j) \mid i \le j,\, i, j \in \{1, 2, \dots\}\}$: `AoIState`.
  - Action space $\mathcal{U} = \{(0,0), (0,1), (1,0), (1,1)\}$: `StatusUpdateAction`.
  - Eq. (7): `transitionPMF` and its branch lemmas.
  - Eq. (8): `stageCost`.
  - Eq. (9): `finiteHorizonAvgCost`, `HasAvgCost`, `avgCostLimsup`.
- **Section III (`Associated Discounted Cost Problem`)**:
  - Eq. (10): `discountedCost`, `tendsto_finiteHorizonDiscountedCost`.
  - Eq. (11): `discountedCost_le`.
- **Sections IV–V (`Threshold Policies`)**:
  - Eq. (38): `ThresholdPolicy`, `ThresholdPolicy.toPolicy`.
  - Eq. (41): `twoThresholdPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### State and Action Spaces -/

/-- State `(aoiT, aoiR)` of the status-update MDP at the beginning of a slot, storing the
transmitter AoI (`aoiT`) and receiver AoI (`aoiR`) satisfying `1 ≤ aoiT ≤ aoiR`. -/
@[ext]
structure AoIState where
  /-- Instantaneous Age of Information at the transmitter side (`AoIT`). -/
  aoiT : ℕ
  /-- Instantaneous Age of Information at the receiver side (`AoIR`). -/
  aoiR : ℕ
  /-- Positivity of transmitter AoI at slot boundaries. -/
  one_le_aoiT : 1 ≤ aoiT
  /-- Receiver packet is at least as old as transmitter packet. -/
  aoiT_le_aoiR : aoiT ≤ aoiR
  deriving DecidableEq, Repr

instance : Countable AoIState :=
  Function.Injective.countable (f := fun x : AoIState ↦ (x.aoiT, x.aoiR)) fun x y h ↦ by
    cases x
    cases y
    simp_all

/-- Fresh-update state `(1, 1)` where both transmitter and receiver hold a newly generated
one-slot-old packet. -/
@[expose]
def AoIState.init : AoIState := ⟨1, 1, le_rfl, le_rfl⟩

@[simp, grind =]
theorem AoIState.init_aoiT : AoIState.init.aoiT = 1 := rfl

@[simp, grind =]
theorem AoIState.init_aoiR : AoIState.init.aoiR = 1 := rfl

instance : Inhabited AoIState := ⟨AoIState.init⟩

/-- Receiver AoI is at least `1` in every state. -/
theorem AoIState.one_le_aoiR (x : AoIState) : 1 ≤ x.aoiR :=
  x.one_le_aoiT.trans x.aoiT_le_aoiR

/-- Next state `(i + 1, j + 1)` on sleep or failed retransmission. -/
@[expose]
def AoIState.stepSleep (x : AoIState) : AoIState :=
  ⟨x.aoiT + 1, x.aoiR + 1, Nat.le_succ_of_le x.one_le_aoiT, Nat.succ_le_succ x.aoiT_le_aoiR⟩

@[simp, grind =]
theorem AoIState.stepSleep_aoiT (x : AoIState) : x.stepSleep.aoiT = x.aoiT + 1 := rfl

@[simp, grind =]
theorem AoIState.stepSleep_aoiR (x : AoIState) : x.stepSleep.aoiR = x.aoiR + 1 := rfl

/-- Next state `(i + 1, i + 1)` on successful retransmission. -/
@[expose]
def AoIState.stepRetransmitSucc (x : AoIState) : AoIState :=
  ⟨x.aoiT + 1, x.aoiT + 1, Nat.le_succ_of_le x.one_le_aoiT, le_rfl⟩

@[simp, grind =]
theorem AoIState.stepRetransmitSucc_aoiT (x : AoIState) :
    x.stepRetransmitSucc.aoiT = x.aoiT + 1 := rfl

@[simp, grind =]
theorem AoIState.stepRetransmitSucc_aoiR (x : AoIState) :
    x.stepRetransmitSucc.aoiR = x.aoiT + 1 := rfl

/-- Next state `(1, j + 1)` on sense-only or failed sense-and-transmit. -/
@[expose]
def AoIState.stepSenseOnly (x : AoIState) : AoIState :=
  ⟨1, x.aoiR + 1, le_rfl, Nat.le_succ_of_le x.one_le_aoiR⟩

@[simp, grind =]
theorem AoIState.stepSenseOnly_aoiT (x : AoIState) : x.stepSenseOnly.aoiT = 1 := rfl

@[simp, grind =]
theorem AoIState.stepSenseOnly_aoiR (x : AoIState) : x.stepSenseOnly.aoiR = x.aoiR + 1 := rfl

/-- State update built directly from `nextSlotAges` and its state-space invariant. -/
@[expose]
def AoIState.ofNextSlotAges (x : AoIState) (sense transmit success : Bool) : AoIState :=
  let res := nextSlotAges x.aoiT x.aoiR sense transmit success
  have hinv := nextSlotAges_invariant x.one_le_aoiT x.aoiT_le_aoiR sense transmit success
  ⟨res.1, res.2, hinv.1, hinv.2⟩

@[simp, grind =]
theorem AoIState.ofNextSlotAges_sleep (x : AoIState) (success : Bool) :
    x.ofNextSlotAges false false success = x.stepSleep := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

@[simp, grind =]
theorem AoIState.ofNextSlotAges_retransmit_fail (x : AoIState) :
    x.ofNextSlotAges false true false = x.stepSleep := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

@[simp, grind =]
theorem AoIState.ofNextSlotAges_retransmit_succ (x : AoIState) :
    x.ofNextSlotAges false true true = x.stepRetransmitSucc := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

@[simp, grind =]
theorem AoIState.ofNextSlotAges_senseOnly (x : AoIState) (success : Bool) :
    x.ofNextSlotAges true false success = x.stepSenseOnly := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

@[simp, grind =]
theorem AoIState.ofNextSlotAges_senseTransmit_fail (x : AoIState) :
    x.ofNextSlotAges true true false = x.stepSenseOnly := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

@[simp, grind =]
theorem AoIState.ofNextSlotAges_senseTransmit_succ (x : AoIState) :
    x.ofNextSlotAges true true true = AoIState.init := by
  rcases x with ⟨i, j, hi, hij⟩; ext <;> simp [AoIState.ofNextSlotAges]

/-- Receiver AoI grows by at most `1` under any one-slot transition. -/
theorem AoIState.ofNextSlotAges_aoiR_le (x : AoIState) (sense transmit success : Bool) :
    (x.ofNextSlotAges sense transmit success).aoiR ≤ x.aoiR + 1 :=
  nextSlotAges_snd_le x.aoiT_le_aoiR sense transmit success

/-- Four possible slot-beginning actions `(s_k, t_k) ∈ {(0,0), (0,1), (1,0), (1,1)}`. -/
inductive StatusUpdateAction
  | sleep
  | retransmit
  | senseOnly
  | senseTransmit
  deriving DecidableEq, Repr, Inhabited

instance : Fintype StatusUpdateAction where
  elems := {.sleep, .retransmit, .senseOnly, .senseTransmit}
  complete x := by cases x <;> simp

/-- Sensing indicator `s_k ∈ {false, true}` of an action. -/
@[expose]
def StatusUpdateAction.sense : StatusUpdateAction → Bool
  | .sleep => false
  | .retransmit => false
  | .senseOnly => true
  | .senseTransmit => true

@[simp, grind =]
theorem StatusUpdateAction.sense_sleep : StatusUpdateAction.sleep.sense = false := rfl

@[simp, grind =]
theorem StatusUpdateAction.sense_retransmit : StatusUpdateAction.retransmit.sense = false := rfl

@[simp, grind =]
theorem StatusUpdateAction.sense_senseOnly : StatusUpdateAction.senseOnly.sense = true := rfl

@[simp, grind =]
theorem StatusUpdateAction.sense_senseTransmit :
    StatusUpdateAction.senseTransmit.sense = true := rfl

/-- Transmission indicator `t_k ∈ {false, true}` of an action. -/
@[expose]
def StatusUpdateAction.transmit : StatusUpdateAction → Bool
  | .sleep => false
  | .retransmit => true
  | .senseOnly => false
  | .senseTransmit => true

@[simp, grind =]
theorem StatusUpdateAction.transmit_sleep : StatusUpdateAction.sleep.transmit = false := rfl

@[simp, grind =]
theorem StatusUpdateAction.transmit_retransmit :
    StatusUpdateAction.retransmit.transmit = true := rfl

@[simp, grind =]
theorem StatusUpdateAction.transmit_senseOnly :
    StatusUpdateAction.senseOnly.transmit = false := rfl

@[simp, grind =]
theorem StatusUpdateAction.transmit_senseTransmit :
    StatusUpdateAction.senseTransmit.transmit = true := rfl

/-- Deterministic tie-breaking priority (`senseTransmit > retransmit > sleep > senseOnly`) used when
selecting canonical Bellman-optimal actions. -/
@[expose]
def StatusUpdateAction.priority : StatusUpdateAction → ℕ
  | .senseOnly => 0
  | .sleep => 1
  | .retransmit => 2
  | .senseTransmit => 3

@[simp, grind =]
theorem StatusUpdateAction.priority_senseOnly : StatusUpdateAction.senseOnly.priority = 0 := rfl

@[simp, grind =]
theorem StatusUpdateAction.priority_sleep : StatusUpdateAction.sleep.priority = 1 := rfl

@[simp, grind =]
theorem StatusUpdateAction.priority_retransmit :
    StatusUpdateAction.retransmit.priority = 2 := rfl

@[simp, grind =]
theorem StatusUpdateAction.priority_senseTransmit :
    StatusUpdateAction.senseTransmit.priority = 3 := rfl

/-- Reduced three-element action space `{0, 1, 2}` obtained after eliminating `senseOnly`. -/
inductive ReducedAction
  | sleep
  | retransmit
  | senseTransmit
  deriving DecidableEq, Repr, Inhabited

instance : Fintype ReducedAction where
  elems := {.sleep, .retransmit, .senseTransmit}
  complete x := by cases x <;> simp

/-- Canonical injection from `ReducedAction` into `StatusUpdateAction`. -/
@[expose]
def ReducedAction.toAction : ReducedAction → StatusUpdateAction
  | .sleep => .sleep
  | .retransmit => .retransmit
  | .senseTransmit => .senseTransmit

@[simp, grind =]
theorem ReducedAction.toAction_sleep : ReducedAction.sleep.toAction = .sleep := rfl

@[simp, grind =]
theorem ReducedAction.toAction_retransmit :
    ReducedAction.retransmit.toAction = .retransmit := rfl

@[simp, grind =]
theorem ReducedAction.toAction_senseTransmit :
    ReducedAction.senseTransmit.toAction = .senseTransmit := rfl

/-- The canonical embedding `ReducedAction → StatusUpdateAction` is injective. -/
theorem ReducedAction.toAction_injective : Function.Injective ReducedAction.toAction := by
  intro a b h
  cases a <;> cases b <;> simp_all

@[simp]
theorem ReducedAction.toAction_ne_senseOnly (u : ReducedAction) :
    u.toAction ≠ .senseOnly := by
  cases u <;> simp

/-- Tie-breaking priority on `ReducedAction` (`senseTransmit > retransmit > sleep`). -/
@[expose]
def ReducedAction.priority : ReducedAction → ℕ
  | .sleep => 0
  | .retransmit => 1
  | .senseTransmit => 2

@[simp, grind =]
theorem ReducedAction.priority_sleep : ReducedAction.sleep.priority = 0 := rfl

@[simp, grind =]
theorem ReducedAction.priority_retransmit : ReducedAction.retransmit.priority = 1 := rfl

@[simp, grind =]
theorem ReducedAction.priority_senseTransmit :
    ReducedAction.senseTransmit.priority = 2 := rfl

/-! ### System Parameters, Transition Probabilities, and Stage Costs -/

/-- System parameters `(p, E_s, E_t, ω)` of the status-update MDP: channel error probability
`p ∈ (0, 1)`, sensing energy `eS ≥ 0`, transmission energy `eT > 0`, and positive energy-age
weighting factor `ω > 0`. -/
@[ext]
structure StatusUpdateParams where
  /-- Channel transmission error probability `p ∈ (0, 1)`. -/
  p : ℝ
  /-- Sensing energy consumption `E_s ≥ 0`. -/
  eS : ℝ
  /-- Transmission energy consumption `E_t > 0`. -/
  eT : ℝ
  /-- Energy weighting factor `ω > 0`. -/
  ω : ℝ
  /-- Positivity `0 < p` of channel failure probability. -/
  hp0 : 0 < p
  /-- Strict upper bound `p < 1` on channel failure probability. -/
  hp1 : p < 1
  /-- Nonnegativity `0 ≤ E_s` of sensing energy. -/
  heS : 0 ≤ eS
  /-- Positivity `0 < E_t` of transmission energy. -/
  heT : 0 < eT
  /-- Positivity `0 < ω` of the weighting factor. -/
  hω : 0 < ω

/-- Two-point probability mass function assigning probability `1 - q` to `x₁` and `q` to `x₂`
(summing to `1` whether `x₁ = x₂` or `x₁ ≠ x₂`). -/
@[expose]
noncomputable def twoPointPMF {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x₁ x₂ : α) : PMF α :=
  ⟨fun x ↦ Set.indicator {x₁} (fun _ ↦ ENNReal.ofReal (1 - q)) x +
    Set.indicator {x₂} (fun _ ↦ ENNReal.ofReal q) x, by
    classical
    have h1 : HasSum (Set.indicator {x₁} (fun _ : α ↦ ENNReal.ofReal (1 - q)))
        (ENNReal.ofReal (1 - q)) :=
      (hasSum_ite_eq x₁ (ENNReal.ofReal (1 - q))).congr_fun fun x ↦ by
        rw [Set.indicator_apply]
        simp [eq_comm]
    have h2 : HasSum (Set.indicator {x₂} (fun _ : α ↦ ENNReal.ofReal q))
        (ENNReal.ofReal q) :=
      (hasSum_ite_eq x₂ (ENNReal.ofReal q)).congr_fun fun x ↦ by
        rw [Set.indicator_apply]
        simp [eq_comm]
    have hsum := h1.add h2
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one] at hsum
    exact hsum⟩

/-- Pointwise `ℝ≥0∞` evaluation of `twoPointPMF`. -/
theorem twoPointPMF_apply {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x₁ x₂ x : α) :
    twoPointPMF q hq0 hq1 x₁ x₂ x =
      Set.indicator {x₁} (fun _ ↦ ENNReal.ofReal (1 - q)) x +
        Set.indicator {x₂} (fun _ ↦ ENNReal.ofReal q) x := rfl

@[grind =]
theorem twoPointPMF_toReal_apply {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x₁ x₂ x : α) :
    (twoPointPMF q hq0 hq1 x₁ x₂ x).toReal =
      Set.indicator {x₁} (fun _ ↦ 1 - q) x + Set.indicator {x₂} (fun _ ↦ q) x := by
  classical
  rw [twoPointPMF_apply,
    ENNReal.toReal_add (by rw [Set.indicator_apply]; split_ifs <;> simp)
      (by rw [Set.indicator_apply]; split_ifs <;> simp)]
  simp only [Set.indicator_singleton, Pi.single_apply]
  congr 1
  · split_ifs
    · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)
    · simp
  · split_ifs
    · exact ENNReal.toReal_ofReal hq0
    · simp

/-- Expectation of any real-valued function under `twoPointPMF q hq0 hq1 x₁ x₂`. -/
@[simp]
theorem tsum_twoPointPMF_toReal_mul {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x₁ x₂ : α) (f : α → ℝ) :
    ∑' x : α, (twoPointPMF q hq0 hq1 x₁ x₂ x).toReal * f x =
      (1 - q) * f x₁ + q * f x₂ := by
  classical
  have hrew : (fun x : α ↦ (twoPointPMF q hq0 hq1 x₁ x₂ x).toReal * f x) =
      fun x ↦ (if x = x₁ then (1 - q) * f x₁ else 0) + (if x = x₂ then q * f x₂ else 0) := by
    ext x
    rw [twoPointPMF_toReal_apply]
    simp only [Set.indicator_singleton, Pi.single_apply]
    by_cases h1 : x = x₁ <;> by_cases h2 : x = x₂ <;> simp [h1, h2] <;>
      split_ifs with h12 <;> simp_all ; ring
  rw [hrew, Summable.tsum_add (hasSum_ite_eq x₁ ((1 - q) * f x₁)).summable
    (hasSum_ite_eq x₂ (q * f x₂)).summable, tsum_ite_eq, tsum_ite_eq]

/-- One-step MDP state transition distribution `p_{x → ·}(u)` for channel error probability
`p ∈ [0, 1]`. -/
@[expose]
noncomputable def transitionPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : AoIState) (u : StatusUpdateAction) : PMF AoIState :=
  twoPointPMF p hp0 hp1 (x.ofNextSlotAges u.sense u.transmit true)
    (x.ofNextSlotAges u.sense u.transmit false)

theorem transitionPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : AoIState) (u : StatusUpdateAction) :
    transitionPMF p hp0 hp1 x u =
      twoPointPMF p hp0 hp1 (x.ofNextSlotAges u.sense u.transmit true)
        (x.ofNextSlotAges u.sense u.transmit false) := rfl

@[simp, grind =]
theorem transitionPMF_apply_sleep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : AoIState) :
    (transitionPMF p hp0 hp1 x .sleep y).toReal = if y = x.stepSleep then 1 else 0 := by
  rw [transitionPMF_def, twoPointPMF_toReal_apply]
  simp only [StatusUpdateAction.sense_sleep, StatusUpdateAction.transmit_sleep,
    AoIState.ofNextSlotAges_sleep, Set.indicator_singleton, Pi.single_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem transitionPMF_apply_retransmit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : AoIState) :
    (transitionPMF p hp0 hp1 x .retransmit y).toReal =
      (if y = x.stepRetransmitSucc then 1 - p else 0) +
        (if y = x.stepSleep then p else 0) := by
  rw [transitionPMF_def, twoPointPMF_toReal_apply]
  simp [Set.indicator_singleton, Pi.single_apply]

@[simp, grind =]
theorem transitionPMF_apply_senseOnly (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : AoIState) :
    (transitionPMF p hp0 hp1 x .senseOnly y).toReal = if y = x.stepSenseOnly then 1 else 0 := by
  rw [transitionPMF_def, twoPointPMF_toReal_apply]
  simp only [StatusUpdateAction.sense_senseOnly, StatusUpdateAction.transmit_senseOnly,
    AoIState.ofNextSlotAges_senseOnly, Set.indicator_singleton, Pi.single_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem transitionPMF_apply_senseTransmit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : AoIState) :
    (transitionPMF p hp0 hp1 x .senseTransmit y).toReal =
      (if y = AoIState.init then 1 - p else 0) +
        (if y = x.stepSenseOnly then p else 0) := by
  rw [transitionPMF_def, twoPointPMF_toReal_apply]
  simp [Set.indicator_singleton, Pi.single_apply]

/-- One-step expected continuation value `∑' x', p_{x → x'}(u) * f x'`. -/
@[simp]
theorem tsum_transitionPMF_toReal_mul (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : AoIState) (u : StatusUpdateAction) (f : AoIState → ℝ) :
    ∑' y : AoIState, (transitionPMF p hp0 hp1 x u y).toReal * f y =
      (1 - p) * f (x.ofNextSlotAges u.sense u.transmit true) +
        p * f (x.ofNextSlotAges u.sense u.transmit false) :=
  tsum_twoPointPMF_toReal_mul p hp0 hp1
    (x.ofNextSlotAges u.sense u.transmit true) (x.ofNextSlotAges u.sense u.transmit false) f

/-- Every state reachable with positive probability in one step from `x` has `aoiR ≤ x.aoiR + 1`. -/
theorem transitionPMF_support_aoiR_le {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {x y : AoIState} {u : StatusUpdateAction} (hy : transitionPMF p hp0 hp1 x u y ≠ 0) :
    y.aoiR ≤ x.aoiR + 1 := by
  rw [transitionPMF_def, twoPointPMF_apply] at hy
  by_cases h1 : y = x.ofNextSlotAges u.sense u.transmit true
  · rw [h1]
    exact x.ofNextSlotAges_aoiR_le u.sense u.transmit true
  · by_cases h2 : y = x.ofNextSlotAges u.sense u.transmit false
    · rw [h2]
      exact x.ofNextSlotAges_aoiR_le u.sense u.transmit false
    · simp [h1, h2] at hy

/-- Per-stage energy consumption `s_k E_s + t_k E_t` of an action `u`. -/
@[expose]
def stageEnergy (params : StatusUpdateParams) (u : StatusUpdateAction) : ℝ :=
  slotEnergy params.eS params.eT u.sense u.transmit

theorem stageEnergy_def (params : StatusUpdateParams) (u : StatusUpdateAction) :
    stageEnergy params u = slotEnergy params.eS params.eT u.sense u.transmit := rfl

@[simp, grind =]
theorem stageEnergy_sleep (params : StatusUpdateParams) :
    stageEnergy params .sleep = 0 := by
  simp [stageEnergy_def]

@[simp, grind =]
theorem stageEnergy_retransmit (params : StatusUpdateParams) :
    stageEnergy params .retransmit = params.eT := by
  simp [stageEnergy_def]

@[simp, grind =]
theorem stageEnergy_senseOnly (params : StatusUpdateParams) :
    stageEnergy params .senseOnly = params.eS := by
  simp [stageEnergy_def]

@[simp, grind =]
theorem stageEnergy_senseTransmit (params : StatusUpdateParams) :
    stageEnergy params .senseTransmit = params.eS + params.eT := by
  simp [stageEnergy_def]

/-- Per-stage energy consumption is nonnegative for any action. -/
theorem stageEnergy_nonneg (params : StatusUpdateParams) (u : StatusUpdateAction) :
    0 ≤ stageEnergy params u :=
  slotEnergy_nonneg params.heS params.heT.le u.sense u.transmit

/-- Per-stage energy consumption is bounded above by `E_s + E_t`. -/
theorem stageEnergy_le (params : StatusUpdateParams) (u : StatusUpdateAction) :
    stageEnergy params u ≤ params.eS + params.eT := by
  cases u <;> simp <;> linarith [params.heS, params.heT]

/-- Per-stage weighted cost `g(x, u) = a_r + ω (s E_s + t E_t)`. -/
@[expose]
def stageCost (params : StatusUpdateParams) (x : AoIState) (u : StatusUpdateAction) : ℝ :=
  (x.aoiR : ℝ) + params.ω * stageEnergy params u

theorem stageCost_def (params : StatusUpdateParams) (x : AoIState) (u : StatusUpdateAction) :
    stageCost params x u = (x.aoiR : ℝ) + params.ω * stageEnergy params u := rfl

@[simp, grind =]
theorem stageCost_apply (params : StatusUpdateParams) (x : AoIState) (u : StatusUpdateAction) :
    stageCost params x u = (x.aoiR : ℝ) + params.ω * stageEnergy params u := rfl

/-- Per-stage weighted cost is nonnegative for every state and action. -/
theorem stageCost_nonneg (params : StatusUpdateParams) (x : AoIState) (u : StatusUpdateAction) :
    0 ≤ stageCost params x u := by
  rw [stageCost_def params x u]
  exact add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg params.hω.le (stageEnergy_nonneg params u))

/-- Per-stage weighted cost is bounded above by `a_r + ω (E_s + E_t)`. -/
theorem stageCost_le (params : StatusUpdateParams) (x : AoIState) (u : StatusUpdateAction) :
    stageCost params x u ≤ (x.aoiR : ℝ) + params.ω * (params.eS + params.eT) := by
  rw [stageCost_def params x u]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (stageEnergy_le params u) params.hω.le)

/-! ### Policies, Rollouts, Discounted Cost, and Average Cost -/

/-- General causal history-dependent randomized policy mapping past `(state, action)` history and
current state to an action distribution. -/
abbrev HistoryPolicy := List (AoIState × StatusUpdateAction) → AoIState → PMF StatusUpdateAction

/-- Nonstationary randomized Markov policy `π = {μ_0, μ_1, ...}` mapping stage `k` and state `x`
to a distribution over actions. -/
abbrev MarkovPolicy := ℕ → AoIState → PMF StatusUpdateAction

/-- Stationary randomized policy mapping each state to an action distribution. -/
abbrev StationaryPolicy := AoIState → PMF StatusUpdateAction

/-- Stationary deterministic policy mapping each state to an action. -/
abbrev DeterministicPolicy := AoIState → StatusUpdateAction

/-- View a deterministic stationary policy as a stationary randomized policy. -/
@[expose]
noncomputable def DeterministicPolicy.toStationary (μ : DeterministicPolicy) : StationaryPolicy :=
  fun x ↦ PMF.pure (μ x)

theorem DeterministicPolicy.toStationary_def (μ : DeterministicPolicy) :
    μ.toStationary = fun x ↦ PMF.pure (μ x) := rfl

@[simp, grind =]
theorem DeterministicPolicy.toStationary_apply (μ : DeterministicPolicy) (x : AoIState) :
    μ.toStationary x = PMF.pure (μ x) := rfl

/-- View a stationary randomized policy as a Markov policy. -/
@[expose]
def StationaryPolicy.toMarkov (μ : StationaryPolicy) : MarkovPolicy :=
  fun _ ↦ μ

theorem StationaryPolicy.toMarkov_def (μ : StationaryPolicy) :
    μ.toMarkov = fun _ ↦ μ := rfl

@[simp, grind =]
theorem StationaryPolicy.toMarkov_apply (μ : StationaryPolicy) (k : ℕ) :
    μ.toMarkov k = μ := rfl

/-- View a deterministic stationary policy as a Markov policy. -/
@[expose]
noncomputable def DeterministicPolicy.toMarkov (μ : DeterministicPolicy) : MarkovPolicy :=
  μ.toStationary.toMarkov

theorem DeterministicPolicy.toMarkov_def (μ : DeterministicPolicy) :
    μ.toMarkov = μ.toStationary.toMarkov := rfl

@[simp, grind =]
theorem DeterministicPolicy.toMarkov_apply (μ : DeterministicPolicy) (k : ℕ) (x : AoIState) :
    μ.toMarkov k x = PMF.pure (μ x) := rfl

/-- View a Markov policy as a history-dependent policy via `hist.length`. -/
@[expose]
def MarkovPolicy.toHistoryPolicy (π : MarkovPolicy) : HistoryPolicy :=
  fun hist x ↦ π hist.length x

theorem MarkovPolicy.toHistoryPolicy_def (π : MarkovPolicy) :
    π.toHistoryPolicy = fun hist x ↦ π hist.length x := rfl

@[simp, grind =]
theorem MarkovPolicy.toHistoryPolicy_apply (π : MarkovPolicy)
    (hist : List (AoIState × StatusUpdateAction)) (x : AoIState) :
    π.toHistoryPolicy hist x = π hist.length x := rfl

/-- Shift a history-dependent policy after taking action `u₀` in initial state `x₀`. -/
@[expose]
def HistoryPolicy.shift (π : HistoryPolicy) (x₀ : AoIState) (u₀ : StatusUpdateAction) :
    HistoryPolicy :=
  fun hist x ↦ π ((x₀, u₀) :: hist) x

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable (fun x : α ↦ (p x).toReal) :=
  ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' x : α, (p x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma pmfBind_toReal_apply {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑' a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a ↦ ?_
    exact ENNReal.toReal_mul
  · intro a
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

private lemma summable_pmfBind_prod {α β : Type*} (p : PMF α) (f : α → PMF β) :
    Summable (fun q : α × β ↦ (p q.1).toReal * (f q.1 q.2).toReal) := by
  have hne : (∑' q : α × β, p q.1 * f q.1 q.2) ≠ ⊤ := by
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, PMF.tsum_coe]
    exact ENNReal.one_ne_top
  simpa only [ENNReal.toReal_mul] using ENNReal.summable_toReal hne

private lemma exists_ne_zero_of_bind_ne_zero {α β : Type*} {p : PMF α} {f : α → PMF β}
    {b : β} (hb : (p.bind f) b ≠ 0) : ∃ a, p a ≠ 0 ∧ f a b ≠ 0 := by
  by_contra h
  push Not at h
  apply hb
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · simp [h a ha]

private lemma eq_of_pure_ne_zero {α : Type*} {a b : α} (h : PMF.pure a b ≠ 0) : b = a := by
  classical
  by_contra hne
  exact h (by simp [PMF.pure_apply, hne])

/-- Tower property for `PMF.bind` expectations under a summable dominating envelope `B`. -/
theorem tsum_pmfBind_toReal_mul {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ)
    {B : α × β → ℝ} (hB : Summable B)
    (hdom : ∀ a b, (p a).toReal * (f a b).toReal * |g b| ≤ B (a, b)) :
    ∑' b : β, ((p.bind f) b).toReal * g b =
      ∑' a : α, (p a).toReal * ∑' b : β, (f a b).toReal * g b := by
  have hsum_prod : Summable (fun q : α × β ↦ (p q.1).toReal * (f q.1 q.2).toReal * g q.2) := by
    refine Summable.of_norm_bounded hB fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact hdom q.1 q.2
  have h1 : (∑' b : β, ((p.bind f) b).toReal * g b) =
      ∑' b : β, ∑' a : α, (p a).toReal * (f a b).toReal * g b := by
    refine tsum_congr fun b ↦ ?_
    rw [pmfBind_toReal_apply, ← tsum_mul_right]
  rw [h1, Summable.tsum_comm hsum_prod]
  refine tsum_congr fun a ↦ ?_
  simp_rw [mul_assoc, tsum_mul_left]

/-- Bounded-support specialization of the `PMF.bind` tower identity. -/
theorem tsum_pmfBind_toReal_mul_of_bdd {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ)
    {M : ℝ} (hM : ∀ a b, p a ≠ 0 → f a b ≠ 0 → |g b| ≤ M) :
    ∑' b : β, ((p.bind f) b).toReal * g b =
      ∑' a : α, (p a).toReal * ∑' b : β, (f a b).toReal * g b := by
  have hM0 : 0 ≤ M := by
    obtain ⟨a, ha⟩ := p.support_nonempty
    obtain ⟨b, hb⟩ := (f a).support_nonempty
    exact (abs_nonneg (g b)).trans (hM a b ha hb)
  refine tsum_pmfBind_toReal_mul p f g
    ((summable_pmfBind_prod p f).mul_left M) fun a b ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · by_cases hb : f a b = 0
    · simp [hb]
    · rw [mul_comm M _]
      exact mul_le_mul_of_nonneg_left (hM a b ha hb)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Joint distribution of `(history, state)` at stage `k` under a causal history-dependent policy
`π` starting from `x₀`. -/
@[expose]
noncomputable def historyDistAt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : HistoryPolicy) (x₀ : AoIState) : ℕ → PMF (List (AoIState × StatusUpdateAction) × AoIState)
  | 0 => PMF.pure ([], x₀)
  | k + 1 =>
    (historyDistAt p hp0 hp1 π x₀ k).bind fun hx ↦
      (π hx.1 hx.2).bind fun u ↦
        (transitionPMF p hp0 hp1 hx.2 u).bind fun x' ↦ PMF.pure (hx.1 ++ [(hx.2, u)], x')

@[simp, grind =]
theorem historyDistAt_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : HistoryPolicy) (x₀ : AoIState) :
    historyDistAt p hp0 hp1 π x₀ 0 = PMF.pure ([], x₀) := rfl

@[simp, grind =]
theorem historyDistAt_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : HistoryPolicy) (x₀ : AoIState) (k : ℕ) :
    historyDistAt p hp0 hp1 π x₀ (k + 1) =
      (historyDistAt p hp0 hp1 π x₀ k).bind fun hx ↦
        (π hx.1 hx.2).bind fun u ↦
          (transitionPMF p hp0 hp1 hx.2 u).bind fun x' ↦ PMF.pure (hx.1 ++ [(hx.2, u)], x') := rfl

/-- In any reachable `(history, state)` pair at stage `k`, history length equals `k` and
receiver AoI is bounded by `x₀.aoiR + k`. -/
theorem historyDistAt_support_inv {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {π : HistoryPolicy} {x₀ : AoIState} {k : ℕ}
    {hx : List (AoIState × StatusUpdateAction) × AoIState}
    (hhx : historyDistAt p hp0 hp1 π x₀ k hx ≠ 0) :
    hx.1.length = k ∧ hx.2.aoiR ≤ x₀.aoiR + k := by
  induction k generalizing hx with
  | zero =>
    rw [historyDistAt_zero] at hhx
    obtain rfl : hx = ([], x₀) := eq_of_pure_ne_zero hhx
    exact ⟨rfl, le_rfl⟩
  | succ m ih =>
    rw [historyDistAt_succ] at hhx
    obtain ⟨⟨h0, s0⟩, hh0, hu⟩ := exists_ne_zero_of_bind_ne_zero hhx
    obtain ⟨u, _, hx'⟩ := exists_ne_zero_of_bind_ne_zero hu
    obtain ⟨x', hx'mem, hpure⟩ := exists_ne_zero_of_bind_ne_zero hx'
    obtain rfl : hx = (h0 ++ [(s0, u)], x') := eq_of_pure_ne_zero hpure
    have hprev := ih hh0
    have haoi := transitionPMF_support_aoiR_le hx'mem
    refine ⟨?_, ?_⟩
    · simp [hprev.1]
    · dsimp only
      omega

/-- Marginal state distribution at stage `k` under a Markov policy `π` starting from `x₀`. -/
@[expose]
noncomputable def stateDistAt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) : ℕ → PMF AoIState
  | 0 => PMF.pure x₀
  | k + 1 =>
    (stateDistAt p hp0 hp1 π x₀ k).bind fun x ↦
      (π k x).bind (transitionPMF p hp0 hp1 x)

@[simp, grind =]
theorem stateDistAt_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) :
    stateDistAt p hp0 hp1 π x₀ 0 = PMF.pure x₀ := rfl

@[simp, grind =]
theorem stateDistAt_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stateDistAt p hp0 hp1 π x₀ (k + 1) =
      (stateDistAt p hp0 hp1 π x₀ k).bind fun x ↦
        (π k x).bind (transitionPMF p hp0 hp1 x) := rfl

/-- Marginal state distribution at stage `k` equals the second projection of `historyDistAt`. -/
theorem stateDistAt_eq_bind_historyDistAt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stateDistAt p hp0 hp1 π x₀ k =
      (historyDistAt p hp0 hp1 π.toHistoryPolicy x₀ k).bind (fun hx ↦ PMF.pure hx.2) := by
  induction k with
  | zero =>
    rw [stateDistAt_zero, historyDistAt_zero, PMF.pure_bind]
  | succ m ih =>
    rw [stateDistAt_succ, historyDistAt_succ, ih]
    simp_rw [PMF.bind_bind, PMF.pure_bind, PMF.bind_pure]
    ext y
    simp only [PMF.bind_apply]
    refine tsum_congr fun hx ↦ ?_
    by_cases hhx : historyDistAt p hp0 hp1 π.toHistoryPolicy x₀ m hx = 0
    · simp [hhx]
    · have hlen := (historyDistAt_support_inv hhx).1
      simp [MarkovPolicy.toHistoryPolicy, hlen]

/-- Every state in the support of `stateDistAt` at stage `k` satisfies `x.aoiR ≤ x₀.aoiR + k`. -/
theorem stateDistAt_support_aoiR_le {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {π : MarkovPolicy} {x₀ x : AoIState} {k : ℕ}
    (hx : stateDistAt p hp0 hp1 π x₀ k x ≠ 0) :
    x.aoiR ≤ x₀.aoiR + k := by
  rw [stateDistAt_eq_bind_historyDistAt] at hx
  obtain ⟨hx', hhx', hpure⟩ := exists_ne_zero_of_bind_ne_zero hx
  obtain rfl : x = hx'.2 := eq_of_pure_ne_zero hpure
  exact (historyDistAt_support_inv hhx').2

/-- Expected receiver AoI `𝔼[a_{r,k} | x₀, π]` at the beginning of slot `k` under a
Markov policy. -/
@[expose]
noncomputable def stageExpectedAoIR (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) : ℝ :=
  ∑' x : AoIState, (stateDistAt p hp0 hp1 π x₀ k x).toReal * (x.aoiR : ℝ)

theorem stageExpectedAoIR_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedAoIR p hp0 hp1 π x₀ k =
      ∑' x : AoIState, (stateDistAt p hp0 hp1 π x₀ k x).toReal * (x.aoiR : ℝ) := rfl

/-- Expected energy consumption `𝔼[s_k E_s + t_k E_t | x₀, π]` in slot `k` under a Markov policy. -/
@[expose]
noncomputable def stageExpectedEnergy (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) : ℝ :=
  ∑' x : AoIState, (stateDistAt params.p params.hp0.le params.hp1.le π x₀ k x).toReal *
    ∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u

theorem stageExpectedEnergy_def (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedEnergy params π x₀ k =
      ∑' x : AoIState, (stateDistAt params.p params.hp0.le params.hp1.le π x₀ k x).toReal *
        ∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u := rfl

/-- Expected per-stage weighted cost `𝔼[g(x_k, u_k) | x₀, π]` in slot `k` under a Markov policy. -/
@[expose]
noncomputable def stageExpectedCost (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) : ℝ :=
  ∑' x : AoIState, (stateDistAt params.p params.hp0.le params.hp1.le π x₀ k x).toReal *
    ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u

theorem stageExpectedCost_def (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedCost params π x₀ k =
      ∑' x : AoIState, (stateDistAt params.p params.hp0.le params.hp1.le π x₀ k x).toReal *
        ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u := rfl

/-- Expected per-stage weighted cost in slot `k` under a general history-dependent policy. -/
@[expose]
noncomputable def historyStageExpectedCost (params : StatusUpdateParams)
    (π : HistoryPolicy) (x₀ : AoIState) (k : ℕ) : ℝ :=
  ∑' hx : List (AoIState × StatusUpdateAction) × AoIState,
    (historyDistAt params.p params.hp0.le params.hp1.le π x₀ k hx).toReal *
      ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u

theorem historyStageExpectedCost_def (params : StatusUpdateParams)
    (π : HistoryPolicy) (x₀ : AoIState) (k : ℕ) :
    historyStageExpectedCost params π x₀ k =
      ∑' hx : List (AoIState × StatusUpdateAction) × AoIState,
        (historyDistAt params.p params.hp0.le params.hp1.le π x₀ k hx).toReal *
          ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u := rfl

/-- Markov stage expected cost coincides with `historyStageExpectedCost` of its lift. -/
theorem stageExpectedCost_eq_historyStageExpectedCost (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedCost params π x₀ k =
      historyStageExpectedCost params π.toHistoryPolicy x₀ k := by
  rw [stageExpectedCost_def, historyStageExpectedCost, stateDistAt_eq_bind_historyDistAt]
  have hmap :
      (∑' x : AoIState,
        (((historyDistAt params.p params.hp0.le params.hp1.le π.toHistoryPolicy x₀ k).bind
          (fun hx ↦ PMF.pure hx.2)) x).toReal *
          ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u) =
      ∑' hx : List (AoIState × StatusUpdateAction) × AoIState,
        (historyDistAt params.p params.hp0.le params.hp1.le π.toHistoryPolicy x₀ k hx).toReal *
          ∑' u : StatusUpdateAction, (π k hx.2 u).toReal * stageCost params hx.2 u := by
    rw [tsum_pmfBind_toReal_mul_of_bdd _ _ _
      (M := (x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT)) fun hx x hhx hpure ↦ ?_]
    · refine tsum_congr fun hx ↦ ?_
      congr 1
      have htsum : (∑' x : AoIState, (PMF.pure hx.2 x).toReal *
          ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u) =
          ∑' u : StatusUpdateAction, (π k hx.2 u).toReal * stageCost params hx.2 u := by
        have hrew : (fun x : AoIState ↦ (PMF.pure hx.2 x).toReal *
            ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u) =
            fun x ↦ if x = hx.2 then
              ∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u else 0 := by
          ext x
          rw [PMF.pure_apply]
          split_ifs <;> simp
        rw [hrew, tsum_ite_eq]
      exact htsum
    · obtain rfl : x = hx.2 := eq_of_pure_ne_zero hpure
      have haoi := (historyDistAt_support_inv hhx).2
      have hle : ∀ u, |stageCost params hx.2 u| ≤
          (x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT) := by
        intro u
        rw [abs_of_nonneg (stageCost_nonneg params hx.2 u)]
        have hcast : (hx.2.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by exact_mod_cast haoi
        linarith [stageCost_le params hx.2 u]
      calc
        |∑' u : StatusUpdateAction, (π k hx.2 u).toReal * stageCost params hx.2 u|
          ≤ ∑' u : StatusUpdateAction, |(π k hx.2 u).toReal * stageCost params hx.2 u| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun u : StatusUpdateAction ↦
                (π k hx.2 u).toReal * stageCost params hx.2 u) Summable.of_finite
        _ ≤ ∑' u : StatusUpdateAction,
              (π k hx.2 u).toReal * ((x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT)) := by
            refine Summable.tsum_le_tsum (fun u ↦ ?_) Summable.of_finite Summable.of_finite
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hle u) ENNReal.toReal_nonneg
        _ = (x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT) := by
            rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
  rw [hmap]
  refine tsum_congr fun hx ↦ ?_
  by_cases hhx : historyDistAt params.p params.hp0.le params.hp1.le π.toHistoryPolicy x₀ k hx = 0
  · simp [hhx]
  · have hlen := (historyDistAt_support_inv hhx).1
    simp [MarkovPolicy.toHistoryPolicy, hlen]

/-- Stage expected cost decomposes as expected AoIR plus `ω` times expected stage energy. -/
theorem stageExpectedCost_eq_add (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedCost params π x₀ k =
      stageExpectedAoIR params.p params.hp0.le params.hp1.le π x₀ k +
        params.ω * stageExpectedEnergy params π x₀ k := by
  set d := stateDistAt params.p params.hp0.le params.hp1.le π x₀ k
  have hsum_d : Summable (fun x : AoIState ↦ (d x).toReal) := summable_pmf_toReal d
  have hsum_aoir : Summable (fun x : AoIState ↦ (d x).toReal * (x.aoiR : ℝ)) := by
    refine Summable.of_norm_bounded (hsum_d.mul_left (x₀.aoiR + k : ℝ)) fun x ↦ ?_
    by_cases hx : d x = 0
    · simp [hx]
    · have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by
        exact_mod_cast stateDistAt_support_aoiR_le hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (Nat.cast_nonneg _), mul_comm (x₀.aoiR + k : ℝ) _]
      exact mul_le_mul_of_nonneg_left haoi ENNReal.toReal_nonneg
  have hsum_en : Summable (fun x : AoIState ↦
      (d x).toReal * ∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u) := by
    refine Summable.of_norm_bounded (hsum_d.mul_left (params.eS + params.eT)) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have habs : |∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u| ≤
        params.eS + params.eT := by
      calc
        |∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u|
          ≤ ∑' u : StatusUpdateAction, |(π k x u).toReal * stageEnergy params u| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun u : StatusUpdateAction ↦
                (π k x u).toReal * stageEnergy params u) Summable.of_finite
        _ ≤ ∑' u : StatusUpdateAction, (π k x u).toReal * (params.eS + params.eT) := by
            refine Summable.tsum_le_tsum (fun u ↦ ?_) Summable.of_finite Summable.of_finite
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg (stageEnergy_nonneg params u)]
            exact mul_le_mul_of_nonneg_left (stageEnergy_le params u) ENNReal.toReal_nonneg
        _ = params.eS + params.eT := by
            rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
    rw [mul_comm (params.eS + params.eT) _]
    exact mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
  rw [stageExpectedCost_def, stageExpectedAoIR_def, stageExpectedEnergy_def, ← tsum_mul_left,
    ← Summable.tsum_add hsum_aoir (hsum_en.mul_left params.ω)]
  refine tsum_congr fun x ↦ ?_
  have hinner : (∑' u : StatusUpdateAction, (π k x u).toReal * stageCost params x u) =
      (x.aoiR : ℝ) + params.ω *
        ∑' u : StatusUpdateAction, (π k x u).toReal * stageEnergy params u := by
    simp_rw [stageCost_apply, mul_add, ← mul_assoc, mul_comm _ params.ω, mul_assoc]
    rw [Summable.tsum_add Summable.of_finite Summable.of_finite, tsum_mul_right,
      tsum_pmf_toReal, one_mul, tsum_mul_left]
  rw [hinner]
  ring

/-- Stage expected cost under a history-dependent policy is nonnegative. -/
theorem historyStageExpectedCost_nonneg (params : StatusUpdateParams)
    (π : HistoryPolicy) (x₀ : AoIState) (k : ℕ) :
    0 ≤ historyStageExpectedCost params π x₀ k := by
  refine tsum_nonneg fun hx ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact tsum_nonneg fun u ↦ mul_nonneg ENNReal.toReal_nonneg (stageCost_nonneg params hx.2 u)

/-- Stage expected cost under a Markov policy is nonnegative. -/
theorem stageExpectedCost_nonneg (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    0 ≤ stageExpectedCost params π x₀ k := by
  rw [stageExpectedCost_eq_historyStageExpectedCost]
  exact historyStageExpectedCost_nonneg params π.toHistoryPolicy x₀ k

/-- Linear upper bound on stage expected cost under any history-dependent policy. -/
theorem historyStageExpectedCost_le (params : StatusUpdateParams)
    (π : HistoryPolicy) (x₀ : AoIState) (k : ℕ) :
    historyStageExpectedCost params π x₀ k ≤
      (x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT) := by
  set d := historyDistAt params.p params.hp0.le params.hp1.le π x₀ k
  have hle : ∀ hx, (d hx).toReal *
      (∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u) ≤
      (d hx).toReal * ((x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT)) := by
    intro hx
    by_cases hhx : d hx = 0
    · simp [hhx]
    · have haoi : (hx.2.aoiR : ℝ) ≤ (x₀.aoiR : ℝ) + k := by
        exact_mod_cast (historyDistAt_support_inv hhx).2
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc
        ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u
          ≤ ∑' u : StatusUpdateAction,
              (π hx.1 hx.2 u).toReal *
                ((x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT)) := by
            refine Summable.tsum_le_tsum (fun u ↦ ?_) Summable.of_finite Summable.of_finite
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            linarith [stageCost_le params hx.2 u]
        _ = (x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT) := by
            rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
  have hsumL : Summable (fun hx ↦ (d hx).toReal *
      ∑' u : StatusUpdateAction, (π hx.1 hx.2 u).toReal * stageCost params hx.2 u) := by
    refine Summable.of_nonneg_of_le (fun hx ↦ mul_nonneg ENNReal.toReal_nonneg
      (tsum_nonneg fun u ↦ mul_nonneg ENNReal.toReal_nonneg (stageCost_nonneg params hx.2 u)))
      hle ((summable_pmf_toReal d).mul_right _)
  calc
    historyStageExpectedCost params π x₀ k
      ≤ ∑' hx, (d hx).toReal * ((x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT)) :=
        Summable.tsum_le_tsum hle hsumL ((summable_pmf_toReal d).mul_right _)
    _ = (x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT) := by
        rw [tsum_mul_right, tsum_pmf_toReal, one_mul]

/-- Linear upper bound on stage expected cost under any Markov policy. -/
theorem stageExpectedCost_le (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    stageExpectedCost params π x₀ k ≤
      (x₀.aoiR : ℝ) + k + params.ω * (params.eS + params.eT) := by
  rw [stageExpectedCost_eq_historyStageExpectedCost]
  exact historyStageExpectedCost_le params π.toHistoryPolicy x₀ k

/-- Finite-horizon `K`-stage discounted expected cost `∑_{k=0}^{K-1} α^k 𝔼[g(x_k, u_k) | x₀, π]`. -/
@[expose]
noncomputable def finiteHorizonDiscountedCost (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, α ^ k * stageExpectedCost params π x₀ k

theorem finiteHorizonDiscountedCost_def (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) :
    finiteHorizonDiscountedCost params α π x₀ K =
      ∑ k ∈ Finset.range K, α ^ k * stageExpectedCost params π x₀ k := rfl

@[simp, grind =]
theorem finiteHorizonDiscountedCost_zero (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) :
    finiteHorizonDiscountedCost params α π x₀ 0 = 0 := by
  simp [finiteHorizonDiscountedCost_def]

theorem finiteHorizonDiscountedCost_succ (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) :
    finiteHorizonDiscountedCost params α π x₀ (K + 1) =
      finiteHorizonDiscountedCost params α π x₀ K +
        α ^ K * stageExpectedCost params π x₀ K := by
  rw [finiteHorizonDiscountedCost_def params α π x₀ (K + 1), Finset.sum_range_succ,
    ← finiteHorizonDiscountedCost_def]

/-- Infinite-horizon `α`-discounted expected cost `J_{α, π}(x₀)`. -/
@[expose]
noncomputable def discountedCost (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) : ℝ :=
  ∑' k : ℕ, α ^ k * stageExpectedCost params π x₀ k

theorem discountedCost_def (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) :
    discountedCost params α π x₀ = ∑' k : ℕ, α ^ k * stageExpectedCost params π x₀ k := rfl

/-- Infinite-horizon `α`-discounted expected cost for a general history-dependent policy. -/
@[expose]
noncomputable def historyDiscountedCost (params : StatusUpdateParams) (α : ℝ)
    (π : HistoryPolicy) (x₀ : AoIState) : ℝ :=
  ∑' k : ℕ, α ^ k * historyStageExpectedCost params π x₀ k

theorem historyDiscountedCost_def (params : StatusUpdateParams) (α : ℝ)
    (π : HistoryPolicy) (x₀ : AoIState) :
    historyDiscountedCost params α π x₀ =
      ∑' k : ℕ, α ^ k * historyStageExpectedCost params π x₀ k := rfl

/-- Infinite-horizon discounted cost of a Markov policy equals that of its history lift. -/
theorem discountedCost_eq_historyDiscountedCost (params : StatusUpdateParams) (α : ℝ)
    (π : MarkovPolicy) (x₀ : AoIState) :
    discountedCost params α π x₀ = historyDiscountedCost params α π.toHistoryPolicy x₀ := by
  simp_rw [discountedCost_def, historyDiscountedCost, stageExpectedCost_eq_historyStageExpectedCost]

private lemma summable_nat_mul_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * α ^ k) := by
  have hnorm : ‖α‖ < 1 := by
    rw [Real.norm_of_nonneg hα0]
    exact hα1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  simpa only [pow_one] using h1

private lemma tsum_nat_mul_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∑' k : ℕ, (k : ℝ) * α ^ k = α / (1 - α) ^ 2 := by
  have hsum := summable_nat_mul_pow hα0 hα1
  set S := ∑' k : ℕ, (k : ℝ) * α ^ k
  have hsplit : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * α ^ (k + 1)) =
      α * S + α * ∑' k : ℕ, α ^ k := by
    have h1 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * α ^ (k + 1)) =
        fun k : ℕ ↦ α * ((k : ℝ) * α ^ k) + α * α ^ k := by
      ext k
      push_cast
      ring
    rw [h1, Summable.tsum_add (hsum.mul_left α) ((summable_geometric_of_lt_one hα0 hα1).mul_left α),
      tsum_mul_left, tsum_mul_left]
  have hS : S = α * S + α * (1 - α)⁻¹ := by
    calc
      S = (0 : ℝ) * α ^ 0 + ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * α ^ (k + 1) := by
        simpa only [Nat.cast_zero, zero_mul] using hsum.tsum_eq_zero_add
      _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * α ^ (k + 1) := by simp
      _ = α * S + α * ∑' k : ℕ, α ^ k := hsplit
      _ = α * S + α * (1 - α)⁻¹ := by rw [tsum_geometric_of_lt_one hα0 hα1]
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have hS' : (1 - α) * S = α * (1 - α)⁻¹ := by linarith
  rw [eq_div_iff (pow_ne_zero 2 hne)]
  calc
    S * (1 - α) ^ 2 = ((1 - α) * S) * (1 - α) := by ring
    _ = (α * (1 - α)⁻¹) * (1 - α) := by rw [hS']
    _ = α := by field_simp

/-- Summability of the discounted stage cost series for any `α ∈ [0, 1)` and history policy. -/
theorem summable_historyDiscountedCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : HistoryPolicy) (x₀ : AoIState) :
    Summable (fun k : ℕ ↦ α ^ k * historyStageExpectedCost params π x₀ k) := by
  set C := (x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT)
  have hdom : Summable (fun k : ℕ ↦ C * α ^ k + (k : ℝ) * α ^ k) :=
    (summable_geometric_of_lt_one hα0 hα1).mul_left C |>.add (summable_nat_mul_pow hα0 hα1)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hα0 k)
    (historyStageExpectedCost_nonneg params π x₀ k)) (fun k ↦ ?_) hdom
  have hk := historyStageExpectedCost_le params π x₀ k
  have hpow : 0 ≤ α ^ k := pow_nonneg hα0 k
  nlinarith

/-- Summability of the discounted stage cost series for any `α ∈ [0, 1)` and Markov policy. -/
theorem summable_discountedCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : MarkovPolicy) (x₀ : AoIState) :
    Summable (fun k : ℕ ↦ α ^ k * stageExpectedCost params π x₀ k) := by
  simp_rw [stageExpectedCost_eq_historyStageExpectedCost]
  exact summable_historyDiscountedCost params hα0 hα1 π.toHistoryPolicy x₀

/-- Finite-horizon discounted costs converge to `discountedCost params α π x₀` as `K → ∞`. -/
theorem tendsto_finiteHorizonDiscountedCost (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : MarkovPolicy) (x₀ : AoIState) :
    Filter.Tendsto (finiteHorizonDiscountedCost params α π x₀) Filter.atTop
      (nhds (discountedCost params α π x₀)) :=
  (summable_discountedCost params hα0 hα1 π x₀).hasSum.tendsto_sum_nat

/-- Uniform finiteness bound on discounted cost over all history-dependent policies
(Eq. (11)). -/
theorem historyDiscountedCost_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : HistoryPolicy) (x₀ : AoIState) :
    historyDiscountedCost params α π x₀ ≤
      (1 / (1 - α)) * ((x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α)) := by
  set C := (x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT)
  have hdom : Summable (fun k : ℕ ↦ C * α ^ k + (k : ℝ) * α ^ k) :=
    (summable_geometric_of_lt_one hα0 hα1).mul_left C |>.add (summable_nat_mul_pow hα0 hα1)
  have hle : historyDiscountedCost params α π x₀ ≤ ∑' k : ℕ, (C * α ^ k + (k : ℝ) * α ^ k) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_historyDiscountedCost params hα0 hα1 π x₀) hdom
    have hk := historyStageExpectedCost_le params π x₀ k
    have hpow : 0 ≤ α ^ k := pow_nonneg hα0 k
    nlinarith
  rw [Summable.tsum_add ((summable_geometric_of_lt_one hα0 hα1).mul_left C)
    (summable_nat_mul_pow hα0 hα1), tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1,
    tsum_nat_mul_pow hα0 hα1] at hle
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  refine hle.trans_eq ?_
  field_simp

/-- Uniform finiteness bound on `J_{α, π}(x₀)` for every discount factor `α ∈ [0, 1)` and policy
`π`. -/
theorem discountedCost_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (π : MarkovPolicy) (x₀ : AoIState) :
    discountedCost params α π x₀ ≤
      (1 / (1 - α)) * ((x₀.aoiR : ℝ) + params.ω * (params.eS + params.eT) + α / (1 - α)) := by
  rw [discountedCost_eq_historyDiscountedCost]
  exact historyDiscountedCost_le params hα0 hα1 π.toHistoryPolicy x₀

/-- Finite-horizon `K`-slot average expected AoIR `(1 / K) ∑_{k=0}^{K-1} 𝔼[a_{r,k} | x₀, π]`. -/
@[expose]
noncomputable def finiteHorizonAvgAoIR (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, stageExpectedAoIR p hp0 hp1 π x₀ k) / K

/-- Finite-horizon `K`-slot average expected energy `(1 / K) ∑_{k=0}^{K-1} 𝔼[s_k E_s + t_k E_t]`. -/
@[expose]
noncomputable def finiteHorizonAvgEnergy (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, stageExpectedEnergy params π x₀ k) / K

/-- Finite-horizon `K`-slot average expected weighted cost. -/
@[expose]
noncomputable def finiteHorizonAvgCost (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, stageExpectedCost params π x₀ k) / K

/-- Finite-horizon average cost decomposes into average AoIR plus `ω` times average energy. -/
theorem finiteHorizonAvgCost_eq_add (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) :
    finiteHorizonAvgCost params π x₀ K =
      finiteHorizonAvgAoIR params.p params.hp0.le params.hp1.le π x₀ K +
        params.ω * finiteHorizonAvgEnergy params π x₀ K := by
  simp only [finiteHorizonAvgCost, finiteHorizonAvgAoIR, finiteHorizonAvgEnergy,
    stageExpectedCost_eq_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Predicate asserting that policy `π` starting from `x₀` has infinite-horizon average expected
slot-start AoIR equal to `d` (so its continuous-time average AoIR `\bar{\Delta}` is `d + 1 / 2`). -/
@[expose]
def HasAvgAoIR (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (d : ℝ) : Prop :=
  Filter.Tendsto (finiteHorizonAvgAoIR p hp0 hp1 π x₀) Filter.atTop (nhds d)

/-- Predicate asserting that policy `π` starting from `x₀` has infinite-horizon average expected
energy consumption `\bar{E}` equal to `e`. -/
@[expose]
def HasAvgEnergy (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (e : ℝ) : Prop :=
  Filter.Tendsto (finiteHorizonAvgEnergy params π x₀) Filter.atTop (nhds e)

/-- Predicate asserting that policy `π` starting from `x₀` has infinite-horizon average expected
weighted cost `J_π(x₀)` equal to `c`. -/
@[expose]
def HasAvgCost (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (c : ℝ) : Prop :=
  Filter.Tendsto (finiteHorizonAvgCost params π x₀) Filter.atTop (nhds c)

/-- If a policy has infinite-horizon average slot-start AoIR `d` and average energy `e`, then its
infinite-horizon average weighted cost exists and equals `d + ω * e`. -/
theorem hasAvgCost_of_hasAvgAoIR_of_hasAvgEnergy (params : StatusUpdateParams)
    {π : MarkovPolicy} {x₀ : AoIState} {d e : ℝ}
    (hd : HasAvgAoIR params.p params.hp0.le params.hp1.le π x₀ d)
    (he : HasAvgEnergy params π x₀ e) :
    HasAvgCost params π x₀ (d + params.ω * e) := by
  have heq : finiteHorizonAvgCost params π x₀ =
      fun K ↦ finiteHorizonAvgAoIR params.p params.hp0.le params.hp1.le π x₀ K +
        params.ω * finiteHorizonAvgEnergy params π x₀ K :=
    funext (finiteHorizonAvgCost_eq_add params π x₀)
  rw [HasAvgCost, heq]
  exact hd.add (he.const_mul params.ω)

/-- Finite-horizon average cost is nonnegative for every horizon `K`. -/
theorem finiteHorizonAvgCost_nonneg (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) :
    0 ≤ finiteHorizonAvgCost params π x₀ K :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ stageExpectedCost_nonneg params π x₀ k)
    (Nat.cast_nonneg K)

/-- Extended-real limsup infinite-horizon average cost `J_π(x₀) ∈ [0, ∞]` defined for every
Markov policy `π` (returning `⊤` for policies whose average cost diverges to `+∞`). -/
@[expose]
noncomputable def avgCostLimsup (params : StatusUpdateParams)
    (π : MarkovPolicy) (x₀ : AoIState) : ℝ≥0∞ :=
  Filter.limsup (fun K ↦ ENNReal.ofReal (finiteHorizonAvgCost params π x₀ K)) Filter.atTop

/-- When the finite-horizon average cost converges to `c`, its extended-real limsup equals
`ENNReal.ofReal c`. -/
theorem avgCostLimsup_eq_ofReal_of_hasAvgCost (params : StatusUpdateParams)
    {π : MarkovPolicy} {x₀ : AoIState} {c : ℝ} (hc : HasAvgCost params π x₀ c) :
    avgCostLimsup params π x₀ = ENNReal.ofReal c :=
  (ENNReal.continuous_ofReal.tendsto c |>.comp hc).limsup_eq

/-- Multi-threshold stationary policy parameterized by `θ_r`, `θ_t`, and per-age thresholds
`θ(1) ≤ ⋯ ≤ θ(θ_r - 1) ≤ θ_t ≤ θ_r` (Eq. (38)). -/
@[ext]
structure ThresholdPolicy where
  /-- Transmitter AoI threshold `θ_t ≥ 1`. -/
  θT : ℕ
  /-- Receiver AoI threshold `θ_r ≥ θ_t`. -/
  θR : ℕ
  /-- Sub-threshold `θ(j)` for `1 ≤ j < θ_r`. -/
  θSub : ℕ → ℕ
  /-- Positivity `1 ≤ θ_t`. -/
  one_le_θT : 1 ≤ θT
  /-- Ordering `θ_t ≤ θ_r`. -/
  θT_le_θR : θT ≤ θR
  /-- Positivity `1 ≤ θ(j)` for `1 ≤ j < θ_r`. -/
  one_le_θSub : ∀ j, 1 ≤ j → j < θR → 1 ≤ θSub j
  /-- Upper bound `θ(j) ≤ θ_t` for `1 ≤ j < θ_r`. -/
  θSub_le_θT : ∀ j, 1 ≤ j → j < θR → θSub j ≤ θT
  /-- Monotonicity `θ(j₁) ≤ θ(j₂)` for `1 ≤ j₁ ≤ j₂ < θ_r`. -/
  θSub_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ < θR → θSub j₁ ≤ θSub j₂

/-- Reduced action prescribed by a `ThresholdPolicy` at coordinates `(i, j)`. -/
def ThresholdPolicy.reducedActionAt (tp : ThresholdPolicy) (i j : ℕ) : ReducedAction :=
  if j < tp.θR then
    if i < tp.θSub j then .retransmit else .sleep
  else
    if i < tp.θT then .retransmit else .senseTransmit

/-- Stationary deterministic policy induced by a `ThresholdPolicy` (Eq. (38)). -/
def ThresholdPolicy.toPolicy (tp : ThresholdPolicy) : DeterministicPolicy :=
  fun x ↦ (tp.reducedActionAt x.aoiT x.aoiR).toAction

@[simp, grind =]
theorem ThresholdPolicy.toPolicy_sleep_of_lt (tp : ThresholdPolicy) {x : AoIState}
    (hj : x.aoiR < tp.θR) (hi : tp.θSub x.aoiR ≤ x.aoiT) :
    tp.toPolicy x = .sleep := by
  simp [ThresholdPolicy.toPolicy, ThresholdPolicy.reducedActionAt, hj, not_lt.mpr hi]

@[simp, grind =]
theorem ThresholdPolicy.toPolicy_retransmit_of_lt (tp : ThresholdPolicy) {x : AoIState}
    (hj : x.aoiR < tp.θR) (hi : x.aoiT < tp.θSub x.aoiR) :
    tp.toPolicy x = .retransmit := by
  simp [ThresholdPolicy.toPolicy, ThresholdPolicy.reducedActionAt, hj, hi]

@[simp, grind =]
theorem ThresholdPolicy.toPolicy_retransmit_of_ge (tp : ThresholdPolicy) {x : AoIState}
    (hj : tp.θR ≤ x.aoiR) (hi : x.aoiT < tp.θT) :
    tp.toPolicy x = .retransmit := by
  simp [ThresholdPolicy.toPolicy, ThresholdPolicy.reducedActionAt, not_lt.mpr hj, hi]

@[simp, grind =]
theorem ThresholdPolicy.toPolicy_senseTransmit_of_ge (tp : ThresholdPolicy) {x : AoIState}
    (hj : tp.θR ≤ x.aoiR) (hi : tp.θT ≤ x.aoiT) :
    tp.toPolicy x = .senseTransmit := by
  simp [ThresholdPolicy.toPolicy, ThresholdPolicy.reducedActionAt, not_lt.mpr hj, not_lt.mpr hi]

/-- Two-thresholds stationary policy obtained by setting `θ(1) = ⋯ = θ(θ_r - 1) = 1`
(Eq. (41)): sleep if `AoIR < θ_r`, retransmit if `AoIT < θ_t` and `AoIR ≥ θ_r`, and
sense-and-transmit if `AoIT ≥ θ_t` and `AoIR ≥ θ_r`. -/
@[expose]
def twoThresholdPolicy (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) : ThresholdPolicy where
  θT := θT
  θR := θR
  θSub := fun _ ↦ 1
  one_le_θT := hT
  θT_le_θR := hTR
  one_le_θSub := fun _ _ _ ↦ le_rfl
  θSub_le_θT := fun _ _ _ ↦ hT
  θSub_mono := fun _ _ _ _ _ ↦ le_rfl

@[simp, grind =]
theorem twoThresholdPolicy_toPolicy_sleep (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {x : AoIState} (hj : x.aoiR < θR) :
    (twoThresholdPolicy θT θR hT hTR).toPolicy x = .sleep :=
  (twoThresholdPolicy θT θR hT hTR).toPolicy_sleep_of_lt hj x.one_le_aoiT

@[simp, grind =]
theorem twoThresholdPolicy_toPolicy_retransmit (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {x : AoIState} (hj : θR ≤ x.aoiR) (hi : x.aoiT < θT) :
    (twoThresholdPolicy θT θR hT hTR).toPolicy x = .retransmit :=
  (twoThresholdPolicy θT θR hT hTR).toPolicy_retransmit_of_ge hj hi

@[simp, grind =]
theorem twoThresholdPolicy_toPolicy_senseTransmit (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {x : AoIState} (hj : θR ≤ x.aoiR) (hi : θT ≤ x.aoiT) :
    (twoThresholdPolicy θT θR hT hTR).toPolicy x = .senseTransmit :=
  (twoThresholdPolicy θT θR hT hTR).toPolicy_senseTransmit_of_ge hj hi

end Papers.arxiv_2108_06007
