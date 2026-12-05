module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation: Two-Agent Multi-Agent MDP with Dynamic Communication

This module formalizes Section 2 (`prob_for.tex`) and the generalized communication models of
Section 5 (`Coordinator.tex`, lines 163–240) of Sudhakara, Kartik, Jain, and Nayyar,
"Optimal communication and control strategies in a multi-agent MDP problem" (`arXiv:2104.10923v1`).

We model a discrete-time finite-horizon two-agent control system where:
- Agent $i \in \{1, 2\}$ (represented by `Bool`, with `false` for agent $1$ and `true` for agent
  $2$) has finite local state space $X_i$, finite nonempty control action space $U_i$, and finite
  disturbance space $W_i$.
- Initial local states $X^i_1 \sim P_{X^i_1}$ and disturbances $W^i_t \sim P_{W^i}$ are mutually
  independent random variables (`PMF`), and local states evolve via
  $X^i_{t+1} = k^i_t(X^i_t, U^i_t, W^i_t)$.
- At each time step $t$, each agent chooses a binary communication decision
  $M^i_t \in \mathrm{Fin}\,2$ (`0` for silent, `1` for initiating communication) based on its
  pre-communication information $I^i_t = (X^i_{1:t}, U^i_{1:t-1}, Z_{1:t-1}, M^{1,2}_{1:t-1})$.
- Letting $M^{\mathrm{or}}_t = \max(M^1_t, M^2_t)$, the exchanged message
  $Z_t \in \mathrm{Option}(\forall i : \mathrm{Bool}, X_i)$ equals `some X_t` with probability
  $1 - p_e$ and `none` ($\phi$) with probability $p_e$ when $M^{\mathrm{or}}_t = 1$, and equals
  `none` deterministically when $M^{\mathrm{or}}_t = 0$ (recovering the noiseless model of Section
  2 at $p_e = 0$ and the erasure channel model of Section 5 for $p_e \in [0, 1]$).
- After observing $(Z_t, M^{1,2}_t)$, each agent chooses its control action
  $U^i_t = g^i_t(I^i_{t^+})$ from post-communication information
  $I^i_{t^+} = (I^i_t, Z_t, M^{1,2}_t)$.
- The system incurs control cost $c_t(X^1_t, X^2_t, U^1_t, U^2_t)$ plus communication cost
  $\rho(X^1_t, X^2_t) \cdot \mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}}$ (recovering constant
  communication cost $\rho \in \mathbb{R}$ when $\rho(x^1, x^2) = \rho$).

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP`: two-agent stochastic control system with local
  dynamics, initial state distributions, disturbance distributions, and stage control costs.
- `Papers.arxiv_2104_10923.commOr`: joint communication indicator
  $M^{\mathrm{or}} = \max(m_1, m_2)$.
- `Papers.arxiv_2104_10923.channelPMF`: channel message distribution
  (`Option (∀ i : Bool, X i)`) with erasure probability $p_e \in [0, 1]$, specializing at
  $p_e = 0$ to `noiselessMsg`.
- `Papers.arxiv_2104_10923.CommonInfoBefore`, `Papers.arxiv_2104_10923.CommonInfoAfter`:
  common information histories $C_t = (Z_{1:t-1}, M^{1,2}_{1:t-1})$ and
  $C_{t^+} = (Z_{1:t}, M^{1,2}_{1:t})$.
- `Papers.arxiv_2104_10923.AgentInfoBefore`, `Papers.arxiv_2104_10923.AgentInfoAfter`: full
  agent information histories $I^i_t$ and $I^i_{t^+}$.
- `Papers.arxiv_2104_10923.AgentStrategy`, `Papers.arxiv_2104_10923.JointStrategy`:
  full-history communication and control strategies $(f^i, g^i)$ and joint profiles
  $((f^1, g^1), (f^2, g^2))$.
- `Papers.arxiv_2104_10923.SimplifiedAgentStrategy`,
  `Papers.arxiv_2104_10923.SimplifiedJointStrategy`: simplified strategies
  $(\bar{f}^i, \bar{g}^i)$ depending only on $(X^i_t, C_t)$ and $(X^i_t, C_{t^+})$.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.rolloutBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.rolloutAfter`: exact induced joint trajectory `PMF`s
  up to stage $t$ (before communication) and $t^+$ (after communication and control).
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.expectedTotalCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.expectedStateDepTotalCost`: expected cumulative
  control and communication cost over horizon $T$.

## Source correspondence

- `prob_for.tex`:
  - Equation `` (line 6): `TwoAgentCommMDP.dyn`, `TwoAgentCommMDP.localKernel`.
  - Equation `` (line 15): `commOr`, `noiselessMsg`, `channelPMF_zero`.
  - Equations `` (line 28) and `` (line 37): `AgentInfoBefore`,
    `AgentInfoAfter`, `AgentStrategy`, `JointStrategy`.
  - Equation `` (line 49): `TwoAgentCommMDP.expectedTotalCost`.
- `Prelim_results.tex`:
  - Equations `` (line 5) and `` (line 9):
    `CommonInfoBefore`, `CommonInfoAfter`.
  - Equations `` (line 31) and `` (line 37):
    `SimplifiedAgentStrategy`, `SimplifiedJointStrategy`.
- `Coordinator.tex`:
  - Equation `` (line 166): `channelPMF`.
  - Equation `` (line 230): `TwoAgentCommMDP.expectedStateDepTotalCost`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-- Binary communication decision space $\{0, 1\}$, represented canonically as `Fin 2`. -/
abbrev CommAct : Type := Fin 2

/-- Joint communication indicator $M^{\mathrm{or}} = \max(m_1, m_2) \in \mathrm{Fin}\,2$. -/
def commOr (m : Bool → CommAct) : CommAct :=
  max (m false) (m true)

/-- Unfolding formula for `commOr`. -/
lemma commOr_def (m : Bool → CommAct) : commOr m = max (m false) (m true) :=
  rfl

/-- `commOr m = 0` iff both agents choose $0$. -/
@[simp, grind =]
lemma commOr_eq_zero_iff {m : Bool → CommAct} :
    commOr m = 0 ↔ m false = 0 ∧ m true = 0 := by
  generalize h0 : m false = a0
  generalize h1 : m true = a1
  fin_cases a0 <;> fin_cases a1 <;> simp [commOr, h0, h1]

/-- `commOr m = 1` iff at least one agent chooses $1$. -/
@[simp, grind =]
lemma commOr_eq_one_iff {m : Bool → CommAct} :
    commOr m = 1 ↔ m false = 1 ∨ m true = 1 := by
  generalize h0 : m false = a0
  generalize h1 : m true = a1
  fin_cases a0 <;> fin_cases a1 <;> simp [commOr, h0, h1]

/-- Either `commOr m = 0` or `commOr m = 1`. -/
lemma commOr_eq_zero_or_one (m : Bool → CommAct) :
    commOr m = 0 ∨ commOr m = 1 := by
  generalize hc : commOr m = c
  fin_cases c <;> simp

/-- Real value `(commOr m : ℕ)` equals `max` of the two agents' binary values in `ℝ`. -/
lemma cast_commOr_eq_max (m : Bool → CommAct) :
    ((commOr m : ℕ) : ℝ) = max ((m false : ℕ) : ℝ) ((m true : ℕ) : ℝ) := by
  generalize h0 : m false = a0
  generalize h1 : m true = a1
  fin_cases a0 <;> fin_cases a1 <;> simp [commOr, h0, h1]

/-- Indicator of $\{M^{\mathrm{or}} = 1\}$ equals `(commOr m : ℕ)` cast to `ℝ`. -/
lemma ite_commOr_eq_one (m : Bool → CommAct) :
    (if commOr m = 1 then (1 : ℝ) else 0) = ((commOr m : ℕ) : ℝ) := by
  generalize h0 : m false = a0
  generalize h1 : m true = a1
  fin_cases a0 <;> fin_cases a1 <;> simp [commOr, h0, h1]

/-- Indicator of $\{m_1 = 0\} \cap \{m_2 = 0\}$ equals $1 - M^{\mathrm{or}}$ in `ℝ`. -/
lemma ite_both_zero_eq_one_sub_commOr (m : Bool → CommAct) :
    (if m false = 0 then (1 : ℝ) else 0) * (if m true = 0 then (1 : ℝ) else 0) =
      1 - ((commOr m : ℕ) : ℝ) := by
  generalize h0 : m false = a0
  generalize h1 : m true = a1
  fin_cases a0 <;> fin_cases a1 <;> simp [commOr, h0, h1]

/-- Exchanged message type $Z_t \in \{\phi\} \cup (\mathcal{X}^1 \times \mathcal{X}^2)$,
represented canonically as `Option (∀ i : Bool, X i)` where `none` represents $\phi$ (no state
shared) and `some x` represents $(x^1, x^2)$. -/
abbrev CommMsg (X : Bool → Type u) : Type u :=
  Option (∀ i : Bool, X i)

/-- Deterministic noiseless message realization: `some x` if `commOr m = 1` and `none` if
`commOr m = 0`. -/
def noiselessMsg {X : Bool → Type u} (x : ∀ i : Bool, X i) (m : Bool → CommAct) : CommMsg X :=
  if commOr m = 1 then some x else none

/-- Unfolding formula for `noiselessMsg`. -/
lemma noiselessMsg_def {X : Bool → Type u} (x : ∀ i : Bool, X i) (m : Bool → CommAct) :
    noiselessMsg x m = if commOr m = 1 then some x else none :=
  rfl

/-- Erasure coin PMF on `Bool` assigning probability $p_e$ to `true` (erased) and $1 - p_e$ to
`false` (delivered). -/
noncomputable def erasureCoinPMF (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ Bool.rec (ENNReal.ofReal (1 - pe)) (ENNReal.ofReal pe) b)
    (by
      rw [Fintype.sum_bool, ← ENNReal.ofReal_add hpe0 (sub_nonneg.mpr hpe1)]
      simp)

/-- Evaluating `erasureCoinPMF` on `b : Bool`. -/
@[simp, grind =]
lemma erasureCoinPMF_apply (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (b : Bool) :
    erasureCoinPMF pe hpe0 hpe1 b = Bool.rec (ENNReal.ofReal (1 - pe)) (ENNReal.ofReal pe) b := by
  simp [erasureCoinPMF]

/-- Bernoulli erasure channel PMF: when `commOr m = 0`, outputs `none` deterministically; when
`commOr m = 1`, outputs `some x` with probability $1 - p_e$ and `none` with probability $p_e$. -/
noncomputable def channelPMF {X : Bool → Type u} (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (x : ∀ i : Bool, X i) (m : Bool → CommAct) : PMF (CommMsg X) :=
  if commOr m = 1 then
    (erasureCoinPMF pe hpe0 hpe1).map (fun b ↦ Bool.rec (some x) none b)
  else
    PMF.pure none

/-- Unfolding formula for `channelPMF`. -/
lemma channelPMF_def {X : Bool → Type u} (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (x : ∀ i : Bool, X i) (m : Bool → CommAct) :
    channelPMF pe hpe0 hpe1 x m =
      if commOr m = 1 then
        (erasureCoinPMF pe hpe0 hpe1).map (fun b ↦ Bool.rec (some x) none b)
      else
        PMF.pure none :=
  rfl

/-- At $p_e = 0$, the erasure channel reduces to the deterministic noiseless message
`noiselessMsg`. -/
@[simp]
lemma channelPMF_zero {X : Bool → Type u} (x : ∀ i : Bool, X i) (m : Bool → CommAct) :
    channelPMF 0 le_rfl zero_le_one x m = PMF.pure (noiselessMsg x m) := by
  classical
  ext z
  by_cases hm : commOr m = 1
  · simp [channelPMF_def, noiselessMsg_def, hm, PMF.map_apply, tsum_fintype, PMF.pure_apply]
  · simp [channelPMF_def, noiselessMsg_def, hm]

/-- Real probability of receiving `none` ($\phi$) from `channelPMF`. -/
@[simp]
lemma toReal_channelPMF_none {X : Bool → Type u} (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (x : ∀ i : Bool, X i) (m : Bool → CommAct) :
    (channelPMF pe hpe0 hpe1 x m none).toReal =
      if commOr m = 1 then pe else 1 := by
  by_cases hm : commOr m = 1
  · simp [channelPMF_def, hm, PMF.map_apply, tsum_fintype, hpe0]
  · simp [channelPMF_def, hm]

/-- Real probability of receiving `some x'` from `channelPMF`. -/
@[simp]
lemma toReal_channelPMF_some {X : Bool → Type u} [∀ i, DecidableEq (X i)]
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (x x' : ∀ i : Bool, X i) (m : Bool → CommAct) :
    (channelPMF pe hpe0 hpe1 x m (some x')).toReal =
      if commOr m = 1 then (if x' = x then 1 - pe else 0) else 0 := by
  by_cases hm : commOr m = 1
  · by_cases hxx : x' = x
    · subst hxx
      have h1 : 0 ≤ 1 - pe := sub_nonneg.mpr hpe1
      simp [channelPMF_def, hm, PMF.map_apply, tsum_fintype, h1]
    · simp [channelPMF_def, hm, hxx, PMF.map_apply, tsum_fintype]
  · simp [channelPMF_def, hm]

/-- Common information before communication at 0-indexed step $t \in \mathbb{N}$ (paper stage
$t + 1$): $C_{t+1} = (Z_{1:t}, M^{1,2}_{1:t})$. -/
abbrev CommonInfoBefore (X : Bool → Type u) (t : ℕ) : Type u :=
  (Fin t → CommMsg X) × (Fin t → Bool → CommAct)

/-- Common information after communication at 0-indexed step $t$ (paper stage $(t+1)^+$):
$C_{(t+1)^+} = (Z_{1:t+1}, M^{1,2}_{1:t+1})$, equal to `CommonInfoBefore X (t + 1)`. -/
abbrev CommonInfoAfter (X : Bool → Type u) (t : ℕ) : Type u :=
  CommonInfoBefore X (t + 1)

/-- Append one step $(z_t, m_t)$ to common information $c_t \in C_t$ to obtain
$c_{t^+} \in C_{t^+}$. -/
def appendCommonInfo {X : Bool → Type u} {t : ℕ} (c : CommonInfoBefore X t)
    (z : CommMsg X) (m : Bool → CommAct) : CommonInfoAfter X t :=
  (Fin.snoc c.1 z, Fin.snoc c.2 m)

/-- Unfolding formula for `appendCommonInfo`. -/
lemma appendCommonInfo_def {X : Bool → Type u} {t : ℕ} (c : CommonInfoBefore X t)
    (z : CommMsg X) (m : Bool → CommAct) :
    appendCommonInfo c z m = (Fin.snoc c.1 z, Fin.snoc c.2 m) :=
  rfl

@[simp, grind =]
lemma appendCommonInfo_fst {X : Bool → Type u} {t : ℕ} (c : CommonInfoBefore X t)
    (z : CommMsg X) (m : Bool → CommAct) :
    (appendCommonInfo c z m).1 = Fin.snoc c.1 z :=
  rfl

@[simp, grind =]
lemma appendCommonInfo_snd {X : Bool → Type u} {t : ℕ} (c : CommonInfoBefore X t)
    (z : CommMsg X) (m : Bool → CommAct) :
    (appendCommonInfo c z m).2 = Fin.snoc c.2 m :=
  rfl

/-- Local state-action history of agent $i$ before communication at 0-indexed step $t$ (paper stage
$t + 1$): $(X^i_{1:t+1}, U^i_{1:t})$. -/
abbrev LocalHistBefore (X U : Bool → Type u) (i : Bool) (t : ℕ) : Type u :=
  (Fin (t + 1) → X i) × (Fin t → U i)

/-- Local state-action history of agent $i$ after control at 0-indexed step $t$ (paper stage
$(t + 1)^+$): $(X^i_{1:t+1}, U^i_{1:t+1})$. -/
abbrev LocalHistAfter (X U : Bool → Type u) (i : Bool) (t : ℕ) : Type u :=
  (Fin (t + 1) → X i) × (Fin (t + 1) → U i)

/-- Full agent information before communication at 0-indexed step $t$:
$I^i_{t+1} = (X^i_{1:t+1}, U^i_{1:t}, Z_{1:t}, M^{1,2}_{1:t})$. -/
abbrev AgentInfoBefore (X U : Bool → Type u) (i : Bool) (t : ℕ) : Type u :=
  LocalHistBefore X U i t × CommonInfoBefore X t

/-- Full agent information after communication at 0-indexed step $t$:
$I^i_{(t+1)^+} = (X^i_{1:t+1}, U^i_{1:t}, Z_{1:t+1}, M^{1,2}_{1:t+1})$. -/
abbrev AgentInfoAfter (X U : Bool → Type u) (i : Bool) (t : ℕ) : Type u :=
  LocalHistBefore X U i t × CommonInfoAfter X t

/-- Full-history communication and control strategy $(f^i, g^i)$ for agent $i$ over horizon $T$. -/
structure AgentStrategy (X U : Bool → Type u) (T : ℕ) (i : Bool) : Type u where
  /-- Communication decision law $f^i_t : I^i_t \to \{0, 1\}$. -/
  comm : ∀ t : Fin T, AgentInfoBefore X U i t.1 → CommAct
  /-- Control decision law $g^i_t : I^i_{t^+} \to \mathcal{U}^i$. -/
  ctrl : ∀ t : Fin T, AgentInfoAfter X U i t.1 → U i

/-- Joint full-history strategy profile $((f^1, g^1), (f^2, g^2))$ for the two agents. -/
abbrev JointStrategy (X U : Bool → Type u) (T : ℕ) : Type u :=
  ∀ i : Bool, AgentStrategy X U T i

/-- Simplified strategy $(\bar{f}^i, \bar{g}^i)$ for agent $i$ depending only on the current local
state $X^i_t$ and common information $C_t$ / $C_{t^+}$. -/
structure SimplifiedAgentStrategy (X U : Bool → Type u) (T : ℕ) (i : Bool) : Type u where
  /-- Simplified communication law $\bar{f}^i_t : \mathcal{X}^i \times C_t \to \{0, 1\}$. -/
  comm : ∀ t : Fin T, X i → CommonInfoBefore X t.1 → CommAct
  /-- Simplified control law $\bar{g}^i_t : \mathcal{X}^i \times C_{t^+} \to \mathcal{U}^i$. -/
  ctrl : ∀ t : Fin T, X i → CommonInfoAfter X t.1 → U i

/-- Joint simplified strategy profile for both agents. -/
abbrev SimplifiedJointStrategy (X U : Bool → Type u) (T : ℕ) : Type u :=
  ∀ i : Bool, SimplifiedAgentStrategy X U T i

/-- Canonical embedding of a simplified strategy $(\bar{f}^i, \bar{g}^i)$ into a full-history
strategy $(f^i, g^i)$ by ignoring past local states $X^i_{1:t-1}$ and actions $U^i_{1:t-1}$. -/
def SimplifiedAgentStrategy.toAgentStrategy {X U : Bool → Type u} {T : ℕ} {i : Bool}
    (s : SimplifiedAgentStrategy X U T i) : AgentStrategy X U T i where
  comm t info := s.comm t (info.1.1 (Fin.last t.1)) info.2
  ctrl t info := s.ctrl t (info.1.1 (Fin.last t.1)) info.2

@[simp, grind =]
lemma SimplifiedAgentStrategy.toAgentStrategy_comm {X U : Bool → Type u} {T : ℕ} {i : Bool}
    (s : SimplifiedAgentStrategy X U T i) (t : Fin T) (info : AgentInfoBefore X U i t.1) :
    s.toAgentStrategy.comm t info = s.comm t (info.1.1 (Fin.last t.1)) info.2 :=
  rfl

@[simp, grind =]
lemma SimplifiedAgentStrategy.toAgentStrategy_ctrl {X U : Bool → Type u} {T : ℕ} {i : Bool}
    (s : SimplifiedAgentStrategy X U T i) (t : Fin T) (info : AgentInfoAfter X U i t.1) :
    s.toAgentStrategy.ctrl t info = s.ctrl t (info.1.1 (Fin.last t.1)) info.2 :=
  rfl

/-- Embedding a joint simplified strategy profile into `JointStrategy`. -/
def SimplifiedJointStrategy.toJointStrategy {X U : Bool → Type u} {T : ℕ}
    (s : SimplifiedJointStrategy X U T) : JointStrategy X U T :=
  fun i ↦ (s i).toAgentStrategy

@[simp, grind =]
lemma SimplifiedJointStrategy.toJointStrategy_apply {X U : Bool → Type u} {T : ℕ}
    (s : SimplifiedJointStrategy X U T) (i : Bool) :
    s.toJointStrategy i = (s i).toAgentStrategy :=
  rfl

/-- Update agent $i$'s strategy in a joint profile while keeping agent $-i$'s strategy fixed. -/
def updateJointStrategy {X U : Bool → Type u} {T : ℕ} (σ : JointStrategy X U T)
    (i : Bool) (σi : AgentStrategy X U T i) : JointStrategy X U T :=
  fun j ↦ if h : j = i then h ▸ σi else σ j

/-- Evaluating `updateJointStrategy` at agent $i$. -/
@[simp, grind =]
lemma updateJointStrategy_self {X U : Bool → Type u} {T : ℕ} (σ : JointStrategy X U T)
    (i : Bool) (σi : AgentStrategy X U T i) :
    updateJointStrategy σ i σi i = σi := by
  simp [updateJointStrategy]

/-- Evaluating `updateJointStrategy` at the other agent $j \ne i$. -/
@[simp, grind =]
lemma updateJointStrategy_ne {X U : Bool → Type u} {T : ℕ} (σ : JointStrategy X U T)
    {i j : Bool} (h : j ≠ i) (σi : AgentStrategy X U T i) :
    updateJointStrategy σ i σi j = σ j := by
  simp [updateJointStrategy, h]

/-- Updating agent $i$ with its own strategy leaves the joint profile unchanged. -/
@[simp]
lemma updateJointStrategy_eq_self {X U : Bool → Type u} {T : ℕ} (σ : JointStrategy X U T)
    (i : Bool) :
    updateJointStrategy σ i (σ i) = σ := by
  ext j : 1
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Full system trajectory before communication at 0-indexed step $t$ (paper stage $t + 1$):
pairs of local histories $((X^i_{1:t+1}, U^i_{1:t}))_{i \in \mathrm{Bool}}$ and common information
$C_{t+1} = (Z_{1:t}, M^{1,2}_{1:t})$. -/
abbrev TrajBefore (X U : Bool → Type u) (t : ℕ) : Type u :=
  (∀ i : Bool, LocalHistBefore X U i t) × CommonInfoBefore X t

/-- Full system trajectory after communication and control at 0-indexed step $t$ (paper stage
$(t + 1)^+$): pairs of local histories $((X^i_{1:t+1}, U^i_{1:t+1}))_{i \in \mathrm{Bool}}$ and
common information $C_{(t+1)^+} = (Z_{1:t+1}, M^{1,2}_{1:t+1})$. -/
abbrev TrajAfter (X U : Bool → Type u) (t : ℕ) : Type u :=
  (∀ i : Bool, LocalHistAfter X U i t) × CommonInfoAfter X t

/-- Extract agent $i$'s pre-communication information $I^i_{t+1}$ from `TrajBefore`. -/
def TrajBefore.agentInfo {X U : Bool → Type u} {t : ℕ} (τ : TrajBefore X U t) (i : Bool) :
    AgentInfoBefore X U i t :=
  (τ.1 i, τ.2)

@[simp, grind =]
lemma TrajBefore.agentInfo_apply {X U : Bool → Type u} {t : ℕ} (τ : TrajBefore X U t) (i : Bool) :
    τ.agentInfo i = (τ.1 i, τ.2) :=
  rfl

/-- Extract current joint state $X_{t+1}$ from `TrajBefore`. -/
def TrajBefore.currJointState {X U : Bool → Type u} {t : ℕ} (τ : TrajBefore X U t) :
    ∀ i : Bool, X i :=
  fun i ↦ (τ.1 i).1 (Fin.last t)

@[simp, grind =]
lemma TrajBefore.currJointState_apply {X U : Bool → Type u} {t : ℕ} (τ : TrajBefore X U t)
    (i : Bool) :
    τ.currJointState i = (τ.1 i).1 (Fin.last t) :=
  rfl

/-- Extract current joint state $X_{t+1}$ from `TrajAfter`. -/
def TrajAfter.currJointState {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t) :
    ∀ i : Bool, X i :=
  fun i ↦ (τ.1 i).1 (Fin.last t)

@[simp, grind =]
lemma TrajAfter.currJointState_apply {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t)
    (i : Bool) :
    τ.currJointState i = (τ.1 i).1 (Fin.last t) :=
  rfl

/-- Extract current joint control action $U_{t+1}$ from `TrajAfter`. -/
def TrajAfter.currJointAction {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t) :
    ∀ i : Bool, U i :=
  fun i ↦ (τ.1 i).2 (Fin.last t)

@[simp, grind =]
lemma TrajAfter.currJointAction_apply {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t)
    (i : Bool) :
    τ.currJointAction i = (τ.1 i).2 (Fin.last t) :=
  rfl

/-- Extract latest communication decision pair $M^{1,2}_{t+1}$ from `TrajAfter`. -/
def TrajAfter.currCommAct {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t) :
    Bool → CommAct :=
  τ.2.2 (Fin.last t)

@[simp, grind =]
lemma TrajAfter.currCommAct_apply {X U : Bool → Type u} {t : ℕ} (τ : TrajAfter X U t) :
    τ.currCommAct = τ.2.2 (Fin.last t) :=
  rfl

/-- Two-agent discrete-time stochastic control model over horizon $T$. -/
structure TwoAgentCommMDP (T : ℕ) : Type (u + 1) where
  /-- Local state space $\mathcal{X}^i$ for each agent $i \in \mathrm{Bool}$. -/
  State : Bool → Type u
  /-- Local control action space $\mathcal{U}^i$ for each agent $i \in \mathrm{Bool}$. -/
  Action : Bool → Type u
  /-- Local disturbance space $\mathcal{W}^i$ for each agent $i \in \mathrm{Bool}$. -/
  Disturb : Bool → Type u
  /-- Finite local state spaces. -/
  stateFintype : ∀ i, Fintype (State i)
  /-- Nonempty local state spaces. -/
  stateNonempty : ∀ i, Nonempty (State i)
  /-- Finite local control action spaces. -/
  actionFintype : ∀ i, Fintype (Action i)
  /-- Nonempty local control action spaces. -/
  actionNonempty : ∀ i, Nonempty (Action i)
  /-- Finite local disturbance spaces. -/
  disturbFintype : ∀ i, Fintype (Disturb i)
  /-- Initial local state distributions $P_{X^i_1} \in \mathrm{PMF}(\mathcal{X}^i)$. -/
  initDist : ∀ i : Bool, PMF (State i)
  /-- Disturbance distributions $P_{W^i} \in \mathrm{PMF}(\mathcal{W}^i)$. -/
  disturbDist : ∀ i : Bool, PMF (Disturb i)
  /-- Local state dynamics $k^i_t : \mathcal{X}^i \to \mathcal{U}^i \to \mathcal{W}^i \to
  \mathcal{X}^i$. -/
  dyn : ∀ (i : Bool), Fin T → State i → Action i → Disturb i → State i
  /-- Stage control cost $c_t(X^1_t, X^2_t, U^1_t, U^2_t)$. -/
  controlCost : Fin T → (∀ i : Bool, State i) → (∀ i : Bool, Action i) → ℝ

/-- Scoped `Fintype` instance for local state space `sys.State i`. -/
scoped instance instFintypeTwoAgentState {T : ℕ} (sys : TwoAgentCommMDP.{u} T) (i : Bool) :
    Fintype (sys.State i) := sys.stateFintype i
/-- Scoped `Nonempty` instance for local state space `sys.State i`. -/
scoped instance instNonemptyTwoAgentState {T : ℕ} (sys : TwoAgentCommMDP.{u} T) (i : Bool) :
    Nonempty (sys.State i) := sys.stateNonempty i
/-- Scoped `Fintype` instance for local control action space `sys.Action i`. -/
scoped instance instFintypeTwoAgentAction {T : ℕ} (sys : TwoAgentCommMDP.{u} T) (i : Bool) :
    Fintype (sys.Action i) := sys.actionFintype i
/-- Scoped `Nonempty` instance for local control action space `sys.Action i`. -/
scoped instance instNonemptyTwoAgentAction {T : ℕ} (sys : TwoAgentCommMDP.{u} T) (i : Bool) :
    Nonempty (sys.Action i) := sys.actionNonempty i
/-- Scoped `Fintype` instance for local disturbance space `sys.Disturb i`. -/
scoped instance instFintypeTwoAgentDisturb {T : ℕ} (sys : TwoAgentCommMDP.{u} T) (i : Bool) :
    Fintype (sys.Disturb i) := sys.disturbFintype i

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Induced Markov transition kernel $P(X^i_{t+1} = \cdot \mid X^i_t = x^i, U^i_t = u^i)$ for agent
$i$ at stage $t$, obtained by pushing `disturbDist i` forward through `dyn i t x^i u^i`. -/
noncomputable def localKernel (i : Bool) (t : Fin T) (x : sys.State i) (u : sys.Action i) :
    PMF (sys.State i) :=
  (sys.disturbDist i).map (sys.dyn i t x u)

/-- Unfolding formula for `localKernel`. -/
lemma localKernel_def (i : Bool) (t : Fin T) (x : sys.State i) (u : sys.Action i) :
    sys.localKernel i t x u = (sys.disturbDist i).map (sys.dyn i t x u) :=
  rfl

/-- Independent joint initial state distribution $P_{X^1_1} \otimes P_{X^2_1}$ on
`∀ i : Bool, sys.State i`. -/
noncomputable def initJointPMF : PMF (∀ i : Bool, sys.State i) :=
  prodPMF sys.initDist

/-- Unfolding formula for `initJointPMF`. -/
lemma initJointPMF_def : sys.initJointPMF = prodPMF sys.initDist :=
  rfl

/-- Independent joint transition kernel from $(x, u)$ at stage $t$ to $X_{t+1}$. -/
noncomputable def jointStepPMF (t : Fin T) (x : ∀ i : Bool, sys.State i)
    (u : ∀ i : Bool, sys.Action i) : PMF (∀ i : Bool, sys.State i) :=
  prodPMF (fun i ↦ sys.localKernel i t (x i) (u i))

/-- Unfolding formula for `jointStepPMF`. -/
lemma jointStepPMF_def (t : Fin T) (x : ∀ i : Bool, sys.State i)
    (u : ∀ i : Bool, sys.Action i) :
    sys.jointStepPMF t x u = prodPMF (fun i ↦ sys.localKernel i t (x i) (u i)) :=
  rfl

/-- Initial trajectory distribution before communication at stage $0$ (paper $t = 1$):
independent initial states $X^1_1 \sim P_{X^1_1}$, $X^2_1 \sim P_{X^2_1}$ and empty history. -/
noncomputable def initTrajBefore : PMF (TrajBefore sys.State sys.Action 0) :=
  sys.initJointPMF.map fun x₀ ↦
    (fun i ↦ (fun _ ↦ x₀ i, Fin.elim0), (Fin.elim0, Fin.elim0))

/-- Unfolding formula for `initTrajBefore`. -/
lemma initTrajBefore_def :
    sys.initTrajBefore =
      sys.initJointPMF.map fun x₀ ↦
        (fun i ↦ (fun _ ↦ x₀ i, Fin.elim0), (Fin.elim0, Fin.elim0)) :=
  rfl

/-- Single-stage communication-and-control transition from `TrajBefore` at stage $t$ to
`TrajAfter` at stage $t$ under joint strategy $\sigma$ and erasure probability $p_e \in [0, 1]$. -/
noncomputable def stepCommCtrl (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (τ : TrajBefore sys.State sys.Action t.1) : PMF (TrajAfter sys.State sys.Action t.1) :=
  let m : Bool → CommAct := fun i ↦ (σ i).comm t (τ.agentInfo i)
  (channelPMF pe hpe0 hpe1 τ.currJointState m).map fun z ↦
    let cPlus : CommonInfoAfter sys.State t.1 := appendCommonInfo τ.2 z m
    let u : ∀ i : Bool, sys.Action i := fun i ↦ (σ i).ctrl t (τ.1 i, cPlus)
    (fun i ↦ ((τ.1 i).1, Fin.snoc (τ.1 i).2 (u i)), cPlus)

/-- Unfolding formula for `stepCommCtrl`. -/
lemma stepCommCtrl_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (τ : TrajBefore sys.State sys.Action t.1) :
    sys.stepCommCtrl pe hpe0 hpe1 σ t τ =
      let m : Bool → CommAct := fun i ↦ (σ i).comm t (τ.agentInfo i)
      (channelPMF pe hpe0 hpe1 τ.currJointState m).map fun z ↦
        let cPlus : CommonInfoAfter sys.State t.1 := appendCommonInfo τ.2 z m
        let u : ∀ i : Bool, sys.Action i := fun i ↦ (σ i).ctrl t (τ.1 i, cPlus)
        (fun i ↦ ((τ.1 i).1, Fin.snoc (τ.1 i).2 (u i)), cPlus) :=
  rfl

/-- Single-stage plant state evolution from `TrajAfter` at stage $t$ to `TrajBefore` at stage
$t.1 + 1$. -/
noncomputable def stepPlant (t : Fin T) (τ : TrajAfter sys.State sys.Action t.1) :
    PMF (TrajBefore sys.State sys.Action (t.1 + 1)) :=
  (sys.jointStepPMF t τ.currJointState τ.currJointAction).map fun xNext ↦
    (fun i ↦ (Fin.snoc (τ.1 i).1 (xNext i), (τ.1 i).2), τ.2)

/-- Unfolding formula for `stepPlant`. -/
lemma stepPlant_def (t : Fin T) (τ : TrajAfter sys.State sys.Action t.1) :
    sys.stepPlant t τ =
      (sys.jointStepPMF t τ.currJointState τ.currJointAction).map fun xNext ↦
        (fun i ↦ (Fin.snoc (τ.1 i).1 (xNext i), (τ.1 i).2), τ.2) :=
  rfl

/-- Induced trajectory distribution `rolloutBefore` before communication at 0-indexed step
$k \le T$ (paper stage $k + 1$). -/
noncomputable def rolloutBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) :
    ∀ (k : ℕ), k ≤ T → PMF (TrajBefore sys.State sys.Action k)
  | 0, _ => sys.initTrajBefore
  | k + 1, hk =>
      (rolloutBefore pe hpe0 hpe1 σ k (Nat.le_of_succ_le hk)).bind fun τ ↦
        (sys.stepCommCtrl pe hpe0 hpe1 σ ⟨k, hk⟩ τ).bind (sys.stepPlant ⟨k, hk⟩)

/-- Induced trajectory distribution after communication and control at stage $t \in \mathrm{Fin}\,T$
(paper stage $(t + 1)^+$). -/
noncomputable def rolloutAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) :
    PMF (TrajAfter sys.State sys.Action t.1) :=
  (sys.rolloutBefore pe hpe0 hpe1 σ t.1 (Nat.le_of_lt t.isLt)).bind
    (sys.stepCommCtrl pe hpe0 hpe1 σ t)

/-- Unfolding formula for `rolloutAfter`. -/
lemma rolloutAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) :
    sys.rolloutAfter pe hpe0 hpe1 σ t =
      (sys.rolloutBefore pe hpe0 hpe1 σ t.1 (Nat.le_of_lt t.isLt)).bind
        (sys.stepCommCtrl pe hpe0 hpe1 σ t) :=
  rfl

/-- Unfolding `rolloutBefore` at $k = 0$. -/
@[simp, grind =]
lemma rolloutBefore_zero (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.rolloutBefore pe hpe0 hpe1 σ 0 (Nat.zero_le T) = sys.initTrajBefore :=
  rfl

/-- Unfolding `rolloutBefore` at $k + 1$ via `rolloutAfter`. -/
lemma rolloutBefore_succ (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) :
    sys.rolloutBefore pe hpe0 hpe1 σ (t.1 + 1) t.isLt =
      (sys.rolloutAfter pe hpe0 hpe1 σ t).bind (sys.stepPlant t) := by
  simp [rolloutBefore, rolloutAfter, PMF.bind_bind]

/-- Instantaneous expected cost at stage $t \in \mathrm{Fin}\,T$ with state-dependent communication
cost $\rho : (\forall i, \mathcal{X}^i) \to \mathbb{R}$:
$\mathbb{E}[c_t(X_t, U_t) + \rho(X_t)\mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}}]$. -/
noncomputable def stageExpectedStateDepCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) : ℝ :=
  ∑ τ : TrajAfter sys.State sys.Action t.1,
    (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
      (sys.controlCost t τ.currJointState τ.currJointAction +
        ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))

/-- Unfolding formula for `stageExpectedStateDepCost`. -/
lemma stageExpectedStateDepCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T) :
    sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ σ t =
      ∑ τ : TrajAfter sys.State sys.Action t.1,
        (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal *
          (sys.controlCost t τ.currJointState τ.currJointAction +
            ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0)) :=
  rfl

/-- Total expected cumulative cost over horizon $T$ with state-dependent communication cost
$\rho(X_t)$. -/
noncomputable def expectedStateDepTotalCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) : ℝ :=
  ∑ t : Fin T, sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ σ t

/-- Unfolding formula for `expectedStateDepTotalCost`. -/
lemma expectedStateDepTotalCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ =
      ∑ t : Fin T, sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ σ t :=
  rfl

/-- Total expected cumulative cost over horizon $T$ with constant communication cost
$\rho \in \mathbb{R}$:
$\mathbb{E}[\sum_{t=1}^T (c_t(X_t, U_t) + \rho \mathbf{1}_{\{M^{\mathrm{or}}_t = 1\}})]$. -/
noncomputable def expectedTotalCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) : ℝ :=
  sys.expectedStateDepTotalCost pe hpe0 hpe1 (fun _ ↦ ρ) σ

/-- Unfolding formula for `expectedTotalCost`. -/
lemma expectedTotalCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.expectedTotalCost pe hpe0 hpe1 ρ σ =
      sys.expectedStateDepTotalCost pe hpe0 hpe1 (fun _ ↦ ρ) σ :=
  rfl

/-- Noiseless ($p_e = 0$) expected cumulative cost with constant communication cost $\rho$. -/
noncomputable def noiselessExpectedTotalCost (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) : ℝ :=
  sys.expectedTotalCost 0 le_rfl zero_le_one ρ σ

/-- Unfolding formula for `noiselessExpectedTotalCost`. -/
lemma noiselessExpectedTotalCost_def (ρ : ℝ) (σ : JointStrategy sys.State sys.Action T) :
    sys.noiselessExpectedTotalCost ρ σ = sys.expectedTotalCost 0 le_rfl zero_le_one ρ σ :=
  rfl

attribute [irreducible] stageExpectedStateDepCost

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
