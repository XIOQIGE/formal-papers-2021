module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.DefenderModel
public import Papers.arxiv_2104_10923.InfiniteHorizonOptimality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cyber-Defense Strategies, Tradeoff Analysis, and Non-Vacuity Instantiations

This module evaluates concrete decentralized strategies on the two-agent cyber-defense model from
`DefenderModel.lean`, proves quantitative communication-versus-coordination tradeoff theorems, and
establishes intended-domain non-vacuity instantiations for conditional independence, simplified-
strategy structural optimality, coordinator dynamic programming optimality, and infinite-horizon
discounted Bellman contraction from Section 7 (`experiments.tex`,
lines 1–116) of Sudhakara, Kartik, Jain, and Nayyar (`arXiv:2104.10923v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_10923.allSilentIdleStrategy`,
  `Papers.arxiv_2104_10923.neverCommGreedyStrategy`,
  `Papers.arxiv_2104_10923.alwaysCommCoordStrategy`,
  `Papers.arxiv_2104_10923.adaptiveCoordStrategy`: concrete full-history strategies comparing no
  communication, unconditional communication, and event-triggered attack communication.
- `Papers.arxiv_2104_10923.defenderDetMDP_condProbBefore_eq_mul`,
  `Papers.arxiv_2104_10923.defenderDetMDP_condProbAfter_eq_mul`: intended-domain non-vacuity
  instantiations of conditional independence on positive-probability reachable histories.
- `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_neverCommGreedy_symm`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_alwaysCommCoord_symm`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_adaptiveCoord_symm`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_neverCommGreedy_asym`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_alwaysCommCoord_asym`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_adaptiveCoord_asym`: exact closed-form
  two-stage expected costs in the symmetric and asymmetric rate regimes.
- `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy_asym`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord_asym`,
  `Papers.arxiv_2104_10923.noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord_asym`:
  strict communication-versus-coordination tradeoff inequalities across communication cost regimes
  for both symmetric and asymmetric rates.
- `Papers.arxiv_2104_10923.defenderDetMDP_exists_simplifiedJointStrategy_le`,
  `Papers.arxiv_2104_10923.defenderDetMDP_noiselessExpectedTotalCost_optCoordinator_le`,
  `Papers.arxiv_2104_10923.defenderDetMDP_symm_optDPValue_lt_neverCommGreedy`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_symm_contractingWith`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_symm_optValue_isFixedPt`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_symm_tendsto_valueIteration`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_asym_contractingWith`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_asym_optValue_isFixedPt`,
  `Papers.arxiv_2104_10923.defenderTimeInvariantMDP_asym_tendsto_valueIteration`: intended-domain
  instantiations of simplified-strategy optimality, coordinator DP optimality (including strict
  improvement over uncoordinated defense at $\rho = 0$), and infinite-horizon Bellman contraction
  at $\vartheta = 0.95$ (symmetric) and $\vartheta = 0.99$ (asymmetric).

## Source correspondence

- `experiments.tex`:
  - Communication-coordination tradeoff and benchmark strategies (lines 5–6, 66–116):
    `neverCommGreedyStrategy`, `alwaysCommCoordStrategy`, `adaptiveCoordStrategy`,
    `noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy`,
    `noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord`,
    `noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord`,
    `noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy_asym`,
    `noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord_asym`,
    `noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord_asym`.
  - Infinite-horizon discounted POMDP contraction on the cyber-defense model (lines 54–62, 68–70,
    92–94):
    `defenderTimeInvariantMDP_symm_contractingWith`,
    `defenderTimeInvariantMDP_symm_optValue_isFixedPt`,
    `defenderTimeInvariantMDP_symm_tendsto_valueIteration`,
    `defenderTimeInvariantMDP_asym_contractingWith`,
    `defenderTimeInvariantMDP_asym_optValue_isFixedPt`,
    `defenderTimeInvariantMDP_asym_tendsto_valueIteration`.
- `Prelim_results.tex` & `Coordinator.tex`:
  - Intended-domain non-vacuity of Lemma 1 (``), Proposition 1
    (``), Theorem 1 (``), and Remark 1 (``):
    `defenderDetMDP_condProbBefore_eq_mul`, `defenderDetMDP_condProbAfter_eq_mul`,
    `defenderDetMDP_exists_simplifiedJointStrategy_le`,
    `defenderDetMDP_noiselessExpectedTotalCost_optCoordinator_le`,
    `defenderDetMDP_symm_optDPValue_lt_neverCommGreedy`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### Concrete Strategies on the Cyber-Defense Model -/

/-- Baseline full-history strategy where both agents never communicate ($M^i_t = 0$) and always
choose `.idle` ($\aleph$). -/
def allSilentIdleStrategy (T : ℕ) :
    JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T :=
  fun _ ↦
    { comm := fun _ _ ↦ 0
      ctrl := fun _ _ ↦ .idle }

/-- Uncoordinated "never communicate" strategy: $M^i_t = 0$ at every stage, and each defender
greedily chooses `.defend` whenever its own local entity is in attack state `1` and `.idle` when
safe (`0`). -/
def neverCommGreedyStrategy (T : ℕ) :
    JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T :=
  fun _ ↦
    { comm := fun _ _ ↦ 0
      ctrl := fun t info ↦ if info.1.1 (Fin.last t.1) = 1 then .defend else .idle }

/-- Coordinated "always communicate" strategy: $M^i_t = 1$ at every stage; when `some x` is
observed and both entities are in state `1`, agent $1$ (`false`) chooses `.defend` while agent $2$
(`true`) chooses `.idle` to avoid the $150$ simultaneous-defense penalty; when only one entity is
in state `1` (or when `none` is observed), each agent defends iff its own entity is in state `1`. -/
def alwaysCommCoordStrategy (T : ℕ) :
    JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T :=
  fun i ↦
    { comm := fun _ _ ↦ 1
      ctrl := fun t info ↦
        let xi := info.1.1 (Fin.last t.1)
        if !i then
          if xi = 1 then .defend else .idle
        else
          match info.2.1 (Fin.last t.1) with
          | some x =>
              if x false = 1 ∧ x true = 1 then .idle
              else if xi = 1 then .defend else .idle
          | none => if xi = 1 then .defend else .idle }

/-- Adaptive coordinated strategy on horizon $T$: silent (`0`) when safe (`0`), communicates (`1`)
when under attack (`1`), and breaks ties using the shared message `some x` so only agent $1$
(`false`) defends when both entities are in state `1`. -/
def adaptiveCoordStrategy (T : ℕ) :
    JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T :=
  fun i ↦
    { comm := fun t info ↦ if info.1.1 (Fin.last t.1) = 1 then 1 else 0
      ctrl := fun t info ↦
        let xi := info.1.1 (Fin.last t.1)
        if !i then
          if xi = 1 then .defend else .idle
        else
          match info.2.1 (Fin.last t.1) with
          | some x =>
              if x false = 1 ∧ x true = 1 then .idle
              else if xi = 1 then .defend else .idle
          | none => if xi = 1 then .defend else .idle }

@[simp, grind =]
lemma allSilentIdleStrategy_comm (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (allSilentIdleStrategy T i).comm t info = 0 :=
  rfl

@[simp, grind =]
lemma allSilentIdleStrategy_ctrl (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (allSilentIdleStrategy T i).ctrl t info = .idle :=
  rfl

@[simp, grind =]
lemma neverCommGreedyStrategy_comm (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (neverCommGreedyStrategy T i).comm t info = 0 :=
  rfl

@[simp, grind =]
lemma neverCommGreedyStrategy_ctrl (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (neverCommGreedyStrategy T i).ctrl t info =
      if info.1.1 (Fin.last t.1) = 1 then .defend else .idle :=
  rfl

@[simp, grind =]
lemma alwaysCommCoordStrategy_comm (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (alwaysCommCoordStrategy T i).comm t info = 1 :=
  rfl

@[simp, grind =]
lemma alwaysCommCoordStrategy_ctrl_false (T : ℕ) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) false t.1) :
    (alwaysCommCoordStrategy T false).ctrl t info =
      if info.1.1 (Fin.last t.1) = 1 then .defend else .idle :=
  rfl

@[simp, grind =]
lemma alwaysCommCoordStrategy_ctrl_true (T : ℕ) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) true t.1) :
    (alwaysCommCoordStrategy T true).ctrl t info =
      match info.2.1 (Fin.last t.1) with
      | some x =>
           if x false = 1 ∧ x true = 1 then .idle
           else if info.1.1 (Fin.last t.1) = 1 then .defend else .idle
      | none => if info.1.1 (Fin.last t.1) = 1 then .defend else .idle :=
  rfl

@[simp, grind =]
lemma adaptiveCoordStrategy_comm (T : ℕ) (i : Bool) (t : Fin T)
    (info : AgentInfoBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i t.1) :
    (adaptiveCoordStrategy T i).comm t info =
      if info.1.1 (Fin.last t.1) = 1 then 1 else 0 :=
  rfl

@[simp, grind =]
lemma adaptiveCoordStrategy_ctrl_false (T : ℕ) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) false t.1) :
    (adaptiveCoordStrategy T false).ctrl t info =
      if info.1.1 (Fin.last t.1) = 1 then .defend else .idle :=
  rfl

@[simp, grind =]
lemma adaptiveCoordStrategy_ctrl_true (T : ℕ) (t : Fin T)
    (info : AgentInfoAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) true t.1) :
    (adaptiveCoordStrategy T true).ctrl t info =
      match info.2.1 (Fin.last t.1) with
      | some x =>
          if x false = 1 ∧ x true = 1 then .idle
          else if info.1.1 (Fin.last t.1) = 1 then .defend else .idle
      | none => if info.1.1 (Fin.last t.1) = 1 then .defend else .idle :=
  rfl

/-! ### Exact Two-Stage Evaluation Helpers and Conditional Independence Non-Vacuity -/

private lemma sum_bool_pi {α : Bool → Type*} [∀ b, Fintype (α b)] (f : (∀ b : Bool, α b) → ℝ) :
    (∑ x : ∀ b : Bool, α b, f x) =
      ∑ x0 : α false, ∑ x1 : α true, f (Bool.rec x0 x1) := by
  let e : α false × α true ≃ ∀ b : Bool, α b :=
    { toFun := fun p ↦ Bool.rec p.1 p.2
      invFun := fun g ↦ (g false, g true)
      left_inv := fun p ↦ by rcases p with ⟨_, _⟩; rfl
      right_inv := fun g ↦ by ext b; cases b <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

private lemma sum_fin2 (f : Fin 2 → ℝ) : (∑ x : Fin 2, f x) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Canonical step-1 (`k = 1`) pre-communication common-information history recording message `z₀`
and communication decisions `m₀` from step $0$. -/
def stage1CommonBefore (z₀ : CommMsg (fun _ : Bool ↦ Fin 2)) (m₀ : Bool → CommAct) :
    CommonInfoBefore (fun _ : Bool ↦ Fin 2) 1 :=
  (fun _ ↦ z₀, fun _ ↦ m₀)

/-- Canonical step-1 (`t = 1`) post-communication common-information history recording messages
`(z₀, z₁)` and communication decisions `(m₀, m₁)`. -/
def stage1CommonAfter (z₀ z₁ : CommMsg (fun _ : Bool ↦ Fin 2)) (m₀ m₁ : Bool → CommAct) :
    CommonInfoAfter (fun _ : Bool ↦ Fin 2) 1 :=
  (Fin.snoc (fun _ ↦ z₀) z₁, Fin.snoc (fun _ ↦ m₀) m₁)

private lemma noiseless_rolloutBefore_zero_pure (rates : DefenderRates)
    (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).rolloutBefore 0 le_rfl zero_le_one σ 0 (Nat.zero_le 2) =
      PMF.pure
        (fun i ↦ (fun _ ↦ initState i, Fin.elim0), (Fin.elim0, Fin.elim0)) := by
  have hrb := TwoAgentCommMDP.rolloutBefore_zero (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one σ
  have hit := TwoAgentCommMDP.initTrajBefore_def (defenderDetMDP 2 rates initState)
  have hinit : (defenderDetMDP 2 rates initState).initJointPMF = PMF.pure initState := by
    have hij := TwoAgentCommMDP.initJointPMF_def (defenderDetMDP 2 rates initState)
    rw [hij]
    ext x
    rw [prodPMF_apply, Fintype.prod_bool]
    have hp0 : (defenderDetMDP 2 rates initState).initDist false (x false) =
        PMF.pure (initState false) (x false) := rfl
    have hp1 : (defenderDetMDP 2 rates initState).initDist true (x true) =
        PMF.pure (initState true) (x true) := rfl
    rw [hp0, hp1]
    by_cases hx : x = initState
    · rw [hx]; simp [PMF.pure_apply]
    · have hne : x false ≠ initState false ∨ x true ≠ initState true := by
        by_contra! hboth
        exact hx (funext fun b ↦ Bool.rec hboth.1 hboth.2 b)
      rcases hne with h0 | h1
      · simp [PMF.pure_apply, hx, h0]
      · simp [PMF.pure_apply, hx, h1]
  rw [hrb, hit, hinit, PMF.pure_map]

private lemma noiseless_stepCommCtrl_pure {T : ℕ} (sys : TwoAgentCommMDP.{0} T)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (τ : TrajBefore sys.State sys.Action t.1) :
    sys.stepCommCtrl 0 le_rfl zero_le_one σ t τ =
      let m : Bool → CommAct := fun i ↦ (σ i).comm t (τ.agentInfo i)
      let z : CommMsg sys.State := noiselessMsg τ.currJointState m
      let cPlus : CommonInfoAfter sys.State t.1 := appendCommonInfo τ.2 z m
      let u : ∀ i : Bool, sys.Action i := fun i ↦ (σ i).ctrl t (τ.1 i, cPlus)
      PMF.pure (fun i ↦ ((τ.1 i).1, Fin.snoc (τ.1 i).2 (u i)), cPlus) := by
  simp only [TwoAgentCommMDP.stepCommCtrl_def, channelPMF_zero, PMF.pure_map]

private def stage0TrajBefore (initState : Bool → Fin 2) :
    TrajBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 0 :=
  (fun i ↦ (fun _ ↦ initState i, Fin.elim0), (Fin.elim0, Fin.elim0))

private def stage0Comm (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    Bool → CommAct :=
  fun i ↦ (σ i).comm ⟨0, by decide⟩ ((stage0TrajBefore initState).agentInfo i)

private def stage0CommonAfter (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    CommonInfoAfter (fun _ : Bool ↦ Fin 2) 0 :=
  let m₀ := stage0Comm initState σ
  (Fin.snoc Fin.elim0 (noiselessMsg initState m₀), Fin.snoc Fin.elim0 m₀)

private def stage0Ctrl (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    Bool → DefenderAction :=
  fun i ↦ (σ i).ctrl ⟨0, by decide⟩
    ((stage0TrajBefore initState).1 i, stage0CommonAfter initState σ)

private def stage0TrajAfter (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    TrajAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 0 :=
  let τ₀ := stage0TrajBefore initState
  let u₀ := stage0Ctrl initState σ
  (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2 (u₀ i)), stage0CommonAfter initState σ)

private def stage1TrajBefore (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (x₁ : Bool → Fin 2) :
    TrajBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 1 :=
  let τ₀After := stage0TrajAfter initState σ
  (fun i ↦ (Fin.snoc (τ₀After.1 i).1 (x₁ i), (τ₀After.1 i).2), τ₀After.2)

private def stage1Comm (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (x₁ : Bool → Fin 2) : Bool → CommAct :=
  fun i ↦ (σ i).comm ⟨1, by decide⟩ ((stage1TrajBefore initState σ x₁).agentInfo i)

private def stage1CommonAfterOf (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (x₁ : Bool → Fin 2) : CommonInfoAfter (fun _ : Bool ↦ Fin 2) 1 :=
  let c₀Plus := stage0CommonAfter initState σ
  let m₁ := stage1Comm initState σ x₁
  (Fin.snoc c₀Plus.1 (noiselessMsg x₁ m₁), Fin.snoc c₀Plus.2 m₁)

private def stage1Ctrl (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (x₁ : Bool → Fin 2) : Bool → DefenderAction :=
  fun i ↦ (σ i).ctrl ⟨1, by decide⟩
    ((stage1TrajBefore initState σ x₁).1 i, stage1CommonAfterOf initState σ x₁)

private def stage1TrajAfter (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (x₁ : Bool → Fin 2) :
    TrajAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 1 :=
  let τ₁ := stage1TrajBefore initState σ x₁
  let u₁ := stage1Ctrl initState σ x₁
  (fun i ↦ ((τ₁.1 i).1, Fin.snoc (τ₁.1 i).2 (u₁ i)), stage1CommonAfterOf initState σ x₁)

private lemma defender_noiseless_stage0_after_pure (rates : DefenderRates)
    (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).rolloutAfter 0 le_rfl zero_le_one σ ⟨0, by decide⟩ =
      PMF.pure (stage0TrajAfter initState σ) := by
  have hra := TwoAgentCommMDP.rolloutAfter_def (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one σ ⟨0, by decide⟩
  have hrb := noiseless_rolloutBefore_zero_pure rates initState σ
  have hsc := noiseless_stepCommCtrl_pure (defenderDetMDP 2 rates initState) σ ⟨0, by decide⟩
    (stage0TrajBefore initState)
  rw [hra, hrb, PMF.pure_bind]
  refine hsc.trans ?_
  have hst : (stage0TrajBefore initState).currJointState = initState := by funext i; rfl
  rw [hst]
  rfl

private lemma defender_noiseless_stage1_before_eq (rates : DefenderRates)
    (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).rolloutBefore 0 le_rfl zero_le_one σ 1 (Nat.le_succ 1) =
      ((defenderDetMDP 2 rates initState).jointStepPMF ⟨0, by decide⟩
          initState (stage0Ctrl initState σ)).map
        (stage1TrajBefore initState σ) := by
  have hrs := TwoAgentCommMDP.rolloutBefore_succ (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one σ ⟨0, by decide⟩
  have ha0 := defender_noiseless_stage0_after_pure rates initState σ
  have hsp := TwoAgentCommMDP.stepPlant_def (defenderDetMDP 2 rates initState) ⟨0, by decide⟩
    (stage0TrajAfter initState σ)
  rw [hrs, ha0, PMF.pure_bind, hsp]
  have hst : (stage0TrajAfter initState σ).currJointState = initState := by funext i; rfl
  have hact : (stage0TrajAfter initState σ).currJointAction = stage0Ctrl initState σ := by
    funext i
    rw [TrajAfter.currJointAction_apply]
    dsimp only [stage0TrajAfter]
    exact Fin.snoc_last _ _
  rw [hst, hact]
  rfl

private lemma defender_noiseless_stage1_after_eq (rates : DefenderRates)
    (initState : Bool → Fin 2)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).rolloutAfter 0 le_rfl zero_le_one σ ⟨1, by decide⟩ =
      ((defenderDetMDP 2 rates initState).jointStepPMF ⟨0, by decide⟩
          initState (stage0Ctrl initState σ)).bind
        fun x₁ ↦ PMF.pure (stage1TrajAfter initState σ x₁) := by
  have hra := TwoAgentCommMDP.rolloutAfter_def (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one σ ⟨1, by decide⟩
  have hrb := defender_noiseless_stage1_before_eq rates initState σ
  rw [hra, hrb, PMF.bind_map]
  refine congrArg _ (funext fun x₁ ↦ ?_)
  have hsc := noiseless_stepCommCtrl_pure (defenderDetMDP 2 rates initState) σ
    ⟨1, by decide⟩ (stage1TrajBefore initState σ x₁)
  refine hsc.trans ?_
  have hst : (stage1TrajBefore initState σ x₁).currJointState = x₁ := by
    funext i
    rw [TrajBefore.currJointState_apply]
    dsimp only [stage1TrajBefore]
    exact Fin.snoc_last _ _
  rw [hst]
  rfl

private lemma stage0Ctrl_alwaysComm_zero :
    stage0Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec .idle .idle := by
  funext b
  cases b
  · rfl
  · simp only [stage0Ctrl, stage0CommonAfter, stage0TrajBefore, alwaysCommCoordStrategy_ctrl_true,
      Fin.snoc_last]
    have hm0 : stage0Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec 1 1 := by
      funext i; cases i <;> rfl
    rw [hm0, noiselessMsg_def,
      ite_eq_left_iff.mpr (fun hne ↦ absurd (by simp [commOr_eq_one_iff]) hne)]
    simp

private lemma stage0Ctrl_adaptive_zero :
    stage0Ctrl (Bool.rec 0 0) (adaptiveCoordStrategy 2) = Bool.rec .idle .idle := by
  funext b
  cases b
  · rfl
  · simp only [stage0Ctrl, stage0CommonAfter, stage0TrajBefore, adaptiveCoordStrategy_ctrl_true,
      Fin.snoc_last]
    have hm0 : stage0Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) = Bool.rec 0 0 := by
      funext i; cases i <;> rfl
    rw [hm0, noiselessMsg_def,
      ite_eq_right_iff.mpr (fun hcomm ↦ by simp [commOr_eq_one_iff] at hcomm)]
    simp

private lemma stage1Ctrl_alwaysComm_zero (x₀ x₁ : Fin 2) :
    stage1Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁) =
      Bool.rec (if x₀ = 1 then .defend else .idle)
        (if x₀ = 1 ∧ x₁ = 1 then .idle else if x₁ = 1 then .defend else .idle) := by
  have hm1 : stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁) =
      Bool.rec 1 1 := by funext b; cases b <;> rfl
  funext b
  cases b
  · rfl
  · simp only [stage1Ctrl, stage1CommonAfterOf, stage1TrajBefore,
      alwaysCommCoordStrategy_ctrl_true, Fin.snoc_last]
    rw [hm1, noiselessMsg_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [commOr_eq_one_iff]) h)]

private lemma defender_probBefore_le_probCommonBefore {T : ℕ} (sys : TwoAgentCommMDP.{0} T)
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (σ : JointStrategy sys.State sys.Action T)
    {k : ℕ} (hk : k ≤ T) (h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k)
    (c : CommonInfoBefore sys.State k) :
    sys.probBefore pe hpe0 hpe1 σ hk h c ≤ sys.probCommonBefore pe hpe0 hpe1 σ hk c := by
  rw [TwoAgentCommMDP.probCommonBefore_def]
  exact Finset.single_le_sum (f := fun h' ↦ sys.probBefore pe hpe0 hpe1 σ hk h' c)
    (fun _ _ ↦ by rw [TwoAgentCommMDP.probBefore_def]; exact ENNReal.toReal_nonneg)
    (Finset.mem_univ h)

private lemma defender_probAfter_le_probCommonAfter {T : ℕ} (sys : TwoAgentCommMDP.{0} T)
    (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (σ : JointStrategy sys.State sys.Action T)
    (t : Fin T) (h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAfter pe hpe0 hpe1 σ t h cPlus ≤ sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [TwoAgentCommMDP.probCommonAfter_def]
  exact Finset.single_le_sum (f := fun h' ↦ sys.probAfter pe hpe0 hpe1 σ t h' cPlus)
    (fun _ _ ↦ by rw [TwoAgentCommMDP.probAfter_def]; exact ENNReal.toReal_nonneg)
    (Finset.mem_univ h)

private lemma toReal_defenderDetMDP_localKernel_zero_idle_zero (rates : DefenderRates)
    (initState : Bool → Fin 2) (i : Bool) :
    ((defenderDetMDP 2 rates initState).localKernel i ⟨0, by decide⟩ (0 : Fin 2)
      DefenderAction.idle (0 : Fin 2)).toReal = 1 - rates.pa i :=
  toReal_defenderMDP_localKernel_zero_idle_zero rates _ i ⟨0, by decide⟩

private lemma toReal_defenderDetMDP_localKernel_zero_idle_one (rates : DefenderRates)
    (initState : Bool → Fin 2) (i : Bool) :
    ((defenderDetMDP 2 rates initState).localKernel i ⟨0, by decide⟩ (0 : Fin 2)
      DefenderAction.idle (1 : Fin 2)).toReal = rates.pa i :=
  toReal_defenderMDP_localKernel_zero_idle_one rates _ i ⟨0, by decide⟩

private lemma pmf_apply_le_map_apply {α β : Type*} (p : PMF α) (f : α → β) (x : α) :
    p x ≤ (p.map f) (f x) := by
  classical
  rw [PMF.map_apply]
  refine (le_tsum _ x).trans_eq' ?_
  simp

private lemma pmf_apply_le_bind_pure_apply {α β : Type*} (p : PMF α) (f : α → β) (x : α) :
    p x ≤ (p.bind fun a ↦ PMF.pure (f a)) (f x) := by
  classical
  rw [PMF.bind_apply]
  refine (le_tsum _ x).trans_eq' ?_
  simp [PMF.pure_apply]

/-- For the two-stage symmetric cyber-defense MDP starting at $X_1 = (0, 0)$ under the
always-communicate coordinated strategy, the step-1 pre-communication common information
$(\mathrm{some}\,(0, 0), (1, 1))$ has strictly positive probability. -/
lemma probCommonBefore_alwaysComm_symm_pos :
    0 < (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).probCommonBefore
      0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) (Nat.le_succ 1)
      (stage1CommonBefore (some (Bool.rec 0 0)) (Bool.rec 1 1)) := by
  let c₁ := stage1CommonBefore (some (Bool.rec 0 0)) (Bool.rec 1 1)
  let τTarget := stage1TrajBefore (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec 0 0)
  have hc : τTarget.2 = c₁ := by
    have hm0 : stage0Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec 1 1 := by
      funext i; cases i <;> rfl
    refine Prod.ext ?_ ?_
    · funext k
      rw [Subsingleton.elim k (Fin.last 0)]
      dsimp only [τTarget, stage1TrajBefore, stage0TrajAfter, stage0CommonAfter, c₁,
        stage1CommonBefore]
      rw [hm0, Fin.snoc_last, noiselessMsg_def,
        ite_eq_left_iff.mpr (fun hne ↦ absurd (by simp [commOr_eq_one_iff]) hne)]
    · funext k b
      rw [Subsingleton.elim k (Fin.last 0)]
      dsimp only [τTarget, stage1TrajBefore, stage0TrajAfter, stage0CommonAfter, c₁,
        stage1CommonBefore]
      rw [hm0, Fin.snoc_last]
  have hrb := defender_noiseless_stage1_before_eq defenderRatesSymmetric (Bool.rec 0 0)
    (alwaysCommCoordStrategy 2)
  have hpair : (τTarget.1, c₁) =
      stage1TrajBefore (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec 0 0) :=
    Prod.ext rfl hc.symm
  have hval : (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).jointStepPMF
        ⟨0, by decide⟩ (Bool.rec (0 : Fin 2) (0 : Fin 2))
        (stage0Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2))
        (Bool.rec (0 : Fin 2) (0 : Fin 2)) ≤
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).rolloutBefore
        0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) 1 (Nat.le_succ 1) (τTarget.1, c₁) := by
    rw [hpair, hrb]
    exact pmf_apply_le_map_apply _ _ _
  have hx0 : 0 < ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).jointStepPMF
      ⟨0, by decide⟩ (Bool.rec (0 : Fin 2) (0 : Fin 2))
      (stage0Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2))
      (Bool.rec (0 : Fin 2) (0 : Fin 2))).toReal := by
    rw [stage0Ctrl_alwaysComm_zero, TwoAgentCommMDP.jointStepPMF_def, toReal_prodPMF_apply,
      Fintype.prod_bool]
    have h00 := toReal_defenderDetMDP_localKernel_zero_idle_zero defenderRatesSymmetric
      (Bool.rec 0 0) false
    have h01 := toReal_defenderDetMDP_localKernel_zero_idle_zero defenderRatesSymmetric
      (Bool.rec 0 0) true
    change 0 < ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).localKernel
        true ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal *
      ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).localKernel
        false ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal
    rw [h00, h01, defenderRatesSymmetric_pa, defenderRatesSymmetric_pa]
    norm_num
  have hterm : 0 < (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).probBefore
      0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) (Nat.le_succ 1) τTarget.1 c₁ := by
    rw [TwoAgentCommMDP.probBefore_def]
    exact lt_of_lt_of_le hx0 (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hval)
  apply lt_of_lt_of_le hterm
  apply defender_probBefore_le_probCommonBefore

/-- Intended-domain instantiation of pre-communication conditional independence
(`condProbBefore_eq_mul`) on `defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)` at step
$k = 1$ under `alwaysCommCoordStrategy 2`. -/
theorem defenderDetMDP_condProbBefore_eq_mul
    (h : ∀ i : Bool, LocalHistBefore (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i 1) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).condProbBefore
        0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) (Nat.le_succ 1) h
        (stage1CommonBefore (some (Bool.rec 0 0)) (Bool.rec 1 1)) =
      ∏ i : Bool,
        (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).condMarginalBefore
          0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) (Nat.le_succ 1) i (h i)
          (stage1CommonBefore (some (Bool.rec 0 0)) (Bool.rec 1 1)) := by
  apply TwoAgentCommMDP.condProbBefore_eq_mul
  have hp := probCommonBefore_alwaysComm_symm_pos
  exact hp

/-- For the two-stage symmetric cyber-defense MDP starting at $X_1 = (0, 0)$ under the
always-communicate coordinated strategy, the step-1 post-communication common information
$((\mathrm{some}\,(0, 0), \mathrm{some}\,(1, 1)), ((1, 1), (1, 1)))$ (both entities become attacked
and communicate) has strictly positive probability $(3/10)^2 = 9/100$. -/
lemma probCommonAfter_alwaysComm_symm_pos :
    0 < (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).probCommonAfter
      0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) ⟨1, by decide⟩
      (stage1CommonAfter (some (Bool.rec 0 0)) (some (Bool.rec 1 1))
        (Bool.rec 1 1) (Bool.rec 1 1)) := by
  let cPlus := stage1CommonAfter (some (Bool.rec 0 0)) (some (Bool.rec 1 1))
    (Bool.rec 1 1) (Bool.rec 1 1)
  let τTarget := stage1TrajAfter (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec 1 1)
  have hc : τTarget.2 = cPlus := by
    have hm0 : stage0Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec 1 1 := by
      funext b; cases b <;> rfl
    have hm1 : stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec 1 1) =
        Bool.rec 1 1 := by
      funext b; cases b <;> rfl
    refine Prod.ext ?_ ?_
    · funext k; fin_cases k
      · change τTarget.2.1 (Fin.castSucc (Fin.last 0)) = cPlus.1 (Fin.castSucc (Fin.last 0))
        dsimp only [τTarget, stage1TrajAfter, stage1CommonAfterOf, stage0CommonAfter, cPlus,
          stage1CommonAfter]
        rw [hm0, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, noiselessMsg_def,
          ite_eq_left_iff.mpr (fun hne ↦ absurd (by simp [commOr_eq_one_iff]) hne)]
      · change τTarget.2.1 (Fin.last 1) = cPlus.1 (Fin.last 1)
        dsimp only [τTarget, stage1TrajAfter, stage1CommonAfterOf, cPlus, stage1CommonAfter]
        rw [hm1, Fin.snoc_last, Fin.snoc_last, noiselessMsg_def,
          ite_eq_left_iff.mpr (fun hne ↦ absurd (by simp [commOr_eq_one_iff]) hne)]
    · funext k b; fin_cases k
      · change τTarget.2.2 (Fin.castSucc (Fin.last 0)) b = cPlus.2 (Fin.castSucc (Fin.last 0)) b
        dsimp only [τTarget, stage1TrajAfter, stage1CommonAfterOf, stage0CommonAfter, cPlus,
          stage1CommonAfter]
        rw [hm0, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      · change τTarget.2.2 (Fin.last 1) b = cPlus.2 (Fin.last 1) b
        dsimp only [τTarget, stage1TrajAfter, stage1CommonAfterOf, cPlus, stage1CommonAfter]
        rw [hm1, Fin.snoc_last, Fin.snoc_last]
  have hra := defender_noiseless_stage1_after_eq defenderRatesSymmetric (Bool.rec 0 0)
    (alwaysCommCoordStrategy 2)
  have hpair : (τTarget.1, cPlus) =
      stage1TrajAfter (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec 1 1) :=
    Prod.ext rfl hc.symm
  have hval : (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).jointStepPMF
        ⟨0, by decide⟩ (Bool.rec (0 : Fin 2) (0 : Fin 2))
        (stage0Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2))
        (Bool.rec (1 : Fin 2) (1 : Fin 2)) ≤
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).rolloutAfter
        0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) ⟨1, by decide⟩ (τTarget.1, cPlus) := by
    rw [hpair, hra]
    exact pmf_apply_le_bind_pure_apply _ _ _
  have hx1 : 0 < ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).jointStepPMF
      ⟨0, by decide⟩ (Bool.rec (0 : Fin 2) (0 : Fin 2))
      (stage0Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2))
      (Bool.rec (1 : Fin 2) (1 : Fin 2))).toReal := by
    rw [stage0Ctrl_alwaysComm_zero, TwoAgentCommMDP.jointStepPMF_def, toReal_prodPMF_apply,
      Fintype.prod_bool]
    have h00 := toReal_defenderDetMDP_localKernel_zero_idle_one defenderRatesSymmetric
      (Bool.rec 0 0) false
    have h01 := toReal_defenderDetMDP_localKernel_zero_idle_one defenderRatesSymmetric
      (Bool.rec 0 0) true
    change 0 < ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).localKernel
        true ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal *
      ((defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).localKernel
        false ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal
    rw [h00, h01, defenderRatesSymmetric_pa, defenderRatesSymmetric_pa]
    norm_num
  have hterm : 0 < (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).probAfter
      0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) ⟨1, by decide⟩ τTarget.1 cPlus := by
    rw [TwoAgentCommMDP.probAfter_def]
    exact lt_of_lt_of_le hx1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hval)
  apply lt_of_lt_of_le hterm
  apply defender_probAfter_le_probCommonAfter

/-- Intended-domain instantiation of post-communication conditional independence
(`condProbAfter_eq_mul`) on `defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)` at step
$t = 1$ under `alwaysCommCoordStrategy 2`. -/
theorem defenderDetMDP_condProbAfter_eq_mul
    (h : ∀ i : Bool, LocalHistAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) i 1) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).condProbAfter
        0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) ⟨1, by decide⟩ h
        (stage1CommonAfter (some (Bool.rec 0 0)) (some (Bool.rec 1 1))
          (Bool.rec 1 1) (Bool.rec 1 1)) =
      ∏ i : Bool,
        (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).condMarginalAfter
          0 le_rfl zero_le_one (alwaysCommCoordStrategy 2) ⟨1, by decide⟩ i (h i)
          (stage1CommonAfter (some (Bool.rec 0 0)) (some (Bool.rec 1 1))
            (Bool.rec 1 1) (Bool.rec 1 1)) := by
  apply TwoAgentCommMDP.condProbAfter_eq_mul
  have hp := probCommonAfter_alwaysComm_symm_pos
  exact hp

/-! ### Exact Two-Stage Cost Evaluations & Communication-Coordination Tradeoff -/

private lemma noiseless_stage0_cost_eq (rates : DefenderRates)
    (initState : Bool → Fin 2) (ρ : ℝ)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).stageExpectedStateDepCost
        0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨0, by decide⟩ =
      defenderBaseCost initState (stage0Ctrl initState σ) +
        ρ * (if commOr (stage0Comm initState σ) = 1 then 1 else 0) := by
  classical
  have hsc := TwoAgentCommMDP.stageExpectedStateDepCost_def (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨0, by decide⟩
  have hra := defender_noiseless_stage0_after_pure rates initState σ
  rw [hsc, hra, Finset.sum_eq_single (stage0TrajAfter initState σ)]
  · have hst : (stage0TrajAfter initState σ).currJointState = initState := by
      funext i; exact TrajAfter.currJointState_apply (stage0TrajAfter initState σ) i
    have hact : (stage0TrajAfter initState σ).currJointAction = stage0Ctrl initState σ := by
      funext i
      rw [TrajAfter.currJointAction_apply]
      dsimp only [stage0TrajAfter]
      exact Fin.snoc_last _ _
    have hcc : (defenderDetMDP 2 rates initState).controlCost ⟨0, by decide⟩
        (stage0TrajAfter initState σ).currJointState
        (stage0TrajAfter initState σ).currJointAction =
        defenderBaseCost initState (stage0Ctrl initState σ) := by
      rw [defenderDetMDP_controlCost, pow_zero, one_mul, hst, hact]
    have hcm : (stage0TrajAfter initState σ).currCommAct = stage0Comm initState σ := by
      rw [TrajAfter.currCommAct_apply]
      dsimp only [stage0TrajAfter, stage0CommonAfter]
      exact Fin.snoc_last _ _
    have hpmf :
        (PMF.pure (stage0TrajAfter initState σ) (stage0TrajAfter initState σ)).toReal = 1 :=
      by simp
    rw [hpmf, one_mul, hcc, hcm]
  · intro τ _ hne
    have hpmf : (PMF.pure (stage0TrajAfter initState σ) τ).toReal = 0 := by simp [hne]
    rw [hpmf, zero_mul]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma noiseless_stage1_cost_eq (rates : DefenderRates)
    (initState : Bool → Fin 2) (ρ : ℝ)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2) :
    (defenderDetMDP 2 rates initState).stageExpectedStateDepCost
        0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨1, by decide⟩ =
      ∑ x₁ : Bool → Fin 2,
        (((defenderDetMDP 2 rates initState).localKernel false ⟨0, by decide⟩
            (initState false) (stage0Ctrl initState σ false) (x₁ false)).toReal *
          ((defenderDetMDP 2 rates initState).localKernel true ⟨0, by decide⟩
            (initState true) (stage0Ctrl initState σ true) (x₁ true)).toReal) *
          (rates.discount * defenderBaseCost x₁ (stage1Ctrl initState σ x₁) +
            ρ * (if commOr (stage1Comm initState σ x₁) = 1 then 1 else 0)) := by
  classical
  have hsc := TwoAgentCommMDP.stageExpectedStateDepCost_def (defenderDetMDP 2 rates initState)
    0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨1, by decide⟩
  have hra := defender_noiseless_stage1_after_eq rates initState σ
  rw [hsc, hra]
  have hbind : ∀ τ : TrajAfter (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 1,
      (((defenderDetMDP 2 rates initState).jointStepPMF ⟨0, by decide⟩
          initState (stage0Ctrl initState σ)).bind
          (fun x₁ ↦ PMF.pure (stage1TrajAfter initState σ x₁)) τ).toReal =
        ∑ x₁ : Bool → Fin 2,
          ((defenderDetMDP 2 rates initState).jointStepPMF ⟨0, by decide⟩
              initState (stage0Ctrl initState σ) x₁).toReal *
            (if τ = stage1TrajAfter initState σ x₁ then 1 else 0) := by
    intro τ
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x₁ _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.pure_apply]
    split_ifs <;> simp
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_eq_single (stage1TrajAfter initState σ x₁)]
  · have hjp : ((defenderDetMDP 2 rates initState).jointStepPMF
          ⟨0, by decide⟩ initState (stage0Ctrl initState σ) x₁).toReal =
        ((defenderDetMDP 2 rates initState).localKernel false ⟨0, by decide⟩
            (initState false) (stage0Ctrl initState σ false) (x₁ false)).toReal *
          ((defenderDetMDP 2 rates initState).localKernel true ⟨0, by decide⟩
            (initState true) (stage0Ctrl initState σ true) (x₁ true)).toReal := by
      rw [TwoAgentCommMDP.jointStepPMF_def, toReal_prodPMF_apply, Fintype.prod_bool]
      exact mul_comm _ _
    have hst : (stage1TrajAfter initState σ x₁).currJointState = x₁ := by
      funext i
      rw [TrajAfter.currJointState_apply]
      dsimp only [stage1TrajAfter, stage1TrajBefore]
      exact Fin.snoc_last _ _
    have hact : (stage1TrajAfter initState σ x₁).currJointAction =
        stage1Ctrl initState σ x₁ := by
      funext i
      rw [TrajAfter.currJointAction_apply]
      dsimp only [stage1TrajAfter]
      exact Fin.snoc_last _ _
    have hcc : (defenderDetMDP 2 rates initState).controlCost ⟨1, by decide⟩
        (stage1TrajAfter initState σ x₁).currJointState
        (stage1TrajAfter initState σ x₁).currJointAction =
        rates.discount * defenderBaseCost x₁ (stage1Ctrl initState σ x₁) := by
      rw [defenderDetMDP_controlCost, pow_one, hst, hact]
    have hcm : (stage1TrajAfter initState σ x₁).currCommAct = stage1Comm initState σ x₁ := by
      rw [TrajAfter.currCommAct_apply]
      dsimp only [stage1TrajAfter, stage1CommonAfterOf]
      exact Fin.snoc_last _ _
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_one, hjp]
    change _ * ((defenderDetMDP 2 rates initState).controlCost ⟨1, by decide⟩
      (stage1TrajAfter initState σ x₁).currJointState
      (stage1TrajAfter initState σ x₁).currJointAction +
      ρ * (if commOr (stage1TrajAfter initState σ x₁).currCommAct = 1 then 1 else 0)) = _
    rw [hcc, hcm]
  · intro τ _ hne
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), mul_zero, zero_mul]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma noiselessExpectedTotalCost_two_from_zero_eq (rates : DefenderRates) (ρ : ℝ)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2)
    (c : Fin 2 × Fin 2 → ℝ)
    (hm0 : stage0Comm (Bool.rec 0 0) σ = Bool.rec 0 0 ∨
      stage0Comm (Bool.rec 0 0) σ = Bool.rec 1 1)
    (hu0 : stage0Ctrl (Bool.rec 0 0) σ = Bool.rec .idle .idle)
    (h1 : ∀ x₀ x₁ : Fin 2,
      rates.discount * defenderBaseCost (Bool.rec x₀ x₁)
          (stage1Ctrl (Bool.rec 0 0) σ (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) σ (Bool.rec x₀ x₁)) = 1 then 1 else 0) =
      c (x₀, x₁)) :
    (defenderDetMDP 2 rates (Bool.rec 0 0)).noiselessExpectedTotalCost ρ σ =
      (if commOr (stage0Comm (Bool.rec 0 0) σ) = 1 then ρ else 0) +
        ((1 - rates.pa false) * (1 - rates.pa true) * c (0, 0) +
         (1 - rates.pa false) * rates.pa true * c (0, 1) +
         rates.pa false * (1 - rates.pa true) * c (1, 0) +
         rates.pa false * rates.pa true * c (1, 1)) := by
  have hnt := TwoAgentCommMDP.noiselessExpectedTotalCost_def
    (defenderDetMDP 2 rates (Bool.rec 0 0)) ρ σ
  have het := TwoAgentCommMDP.expectedTotalCost_def
    (defenderDetMDP 2 rates (Bool.rec 0 0)) 0 le_rfl zero_le_one ρ σ
  have hes := TwoAgentCommMDP.expectedStateDepTotalCost_def
    (defenderDetMDP 2 rates (Bool.rec 0 0)) 0 le_rfl zero_le_one (fun _ ↦ ρ) σ
  rw [hnt, het, hes, Fin.sum_univ_two]
  have hs0 := noiseless_stage0_cost_eq rates (Bool.rec 0 0) ρ σ
  have hs1 := noiseless_stage1_cost_eq rates (Bool.rec 0 0) ρ σ
  change (defenderDetMDP 2 rates (Bool.rec 0 0)).stageExpectedStateDepCost
      0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨0, by decide⟩ +
    (defenderDetMDP 2 rates (Bool.rec 0 0)).stageExpectedStateDepCost
      0 le_rfl zero_le_one (fun _ ↦ ρ) σ ⟨1, by decide⟩ = _
  rw [hs0, hs1, sum_bool_pi, sum_fin2, sum_fin2, sum_fin2]
  have hbase0 : defenderBaseCost (Bool.rec 0 0) (stage0Ctrl (Bool.rec 0 0) σ) = 0 := by
    rw [hu0]
    exact defenderBaseCost_idle_idle_00
  rw [hbase0, zero_add]
  have hcomm0 : ρ * (if commOr (stage0Comm (Bool.rec 0 0) σ) = 1 then 1 else 0) =
      if commOr (stage0Comm (Bool.rec 0 0) σ) = 1 then ρ else 0 := by
    split_ifs <;> simp
  have h00 := toReal_defenderDetMDP_localKernel_zero_idle_zero rates (Bool.rec 0 0) false
  have h01 := toReal_defenderDetMDP_localKernel_zero_idle_one rates (Bool.rec 0 0) false
  have h10 := toReal_defenderDetMDP_localKernel_zero_idle_zero rates (Bool.rec 0 0) true
  have h11 := toReal_defenderDetMDP_localKernel_zero_idle_one rates (Bool.rec 0 0) true
  rw [hcomm0, hu0]
  change (if commOr (stage0Comm (Bool.rec 0 0) σ) = 1 then ρ else 0) +
      ((((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          false ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal *
        ((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          true ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal) *
        (rates.discount * defenderBaseCost (Bool.rec 0 0)
            (stage1Ctrl (Bool.rec 0 0) σ (Bool.rec 0 0)) +
          ρ * (if commOr (stage1Comm (Bool.rec 0 0) σ (Bool.rec 0 0)) = 1 then 1 else 0)) +
       (((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          false ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal *
        ((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          true ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal) *
        (rates.discount * defenderBaseCost (Bool.rec 0 1)
            (stage1Ctrl (Bool.rec 0 0) σ (Bool.rec 0 1)) +
          ρ * (if commOr (stage1Comm (Bool.rec 0 0) σ (Bool.rec 0 1)) = 1 then 1 else 0)) +
       ((((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          false ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal *
        ((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          true ⟨0, by decide⟩ (0 : Fin 2) .idle (0 : Fin 2)).toReal) *
        (rates.discount * defenderBaseCost (Bool.rec 1 0)
            (stage1Ctrl (Bool.rec 0 0) σ (Bool.rec 1 0)) +
          ρ * (if commOr (stage1Comm (Bool.rec 0 0) σ (Bool.rec 1 0)) = 1 then 1 else 0)) +
       (((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          false ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal *
        ((defenderDetMDP 2 rates (Bool.rec 0 0)).localKernel
          true ⟨0, by decide⟩ (0 : Fin 2) .idle (1 : Fin 2)).toReal) *
        (rates.discount * defenderBaseCost (Bool.rec 1 1)
            (stage1Ctrl (Bool.rec 0 0) σ (Bool.rec 1 1)) +
          ρ * (if commOr (stage1Comm (Bool.rec 0 0) σ (Bool.rec 1 1)) = 1 then 1 else 0)))) = _
  rw [h00, h01, h10, h11, h1 0 0, h1 0 1, h1 1 0, h1 1 1]
  rcases hm0 with _ | _ <;> ring

/-- Exact two-stage noiseless expected cost of `neverCommGreedyStrategy` under symmetric rates
starting at $(0, 0)$: equals $22.515 = 0.95 \cdot (20 (0.3 + 0.3) + 130 \cdot 0.09) = 22515 / 1000$
for every communication cost $\rho \in \mathbb{R}$. -/
theorem noiselessExpectedTotalCost_neverCommGreedy_symm (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (neverCommGreedyStrategy 2) =
      22515 / 1000 := by
  have hm0 : stage0Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) = Bool.rec 0 0 := by
    ext b; cases b <;> rfl
  have hu0 : stage0Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) = Bool.rec .idle .idle := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then 0 else 19) else (if p.2 = 0 then 19 else 323 / 2)
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesSymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec 0 0 := by ext b; cases b <;> rfl
    have hu1 : stage1Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then .defend else .idle) (if x₁ = 1 then .defend else .idle) := by
      ext b; cases b <;> rfl
    rw [hm1, hu1]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesSymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesSymmetric ρ
    (neverCommGreedyStrategy 2) c (Or.inl hm0) hu0 hc
  change (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (neverCommGreedyStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesSymmetric_pa]
  norm_num

/-- Exact two-stage noiseless expected cost of `alwaysCommCoordStrategy` under symmetric rates
starting at $(0, 0)$: equals $969 / 100 + 2 \rho$, saving $12.825$ in expected control cost over
`neverCommGreedyStrategy` by avoiding the $150$ simultaneous-defense penalty on the $(1, 1)$ joint
attack event of probability $0.09$ (discounted by $\vartheta = 0.95$). -/
theorem noiselessExpectedTotalCost_alwaysCommCoord_symm (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (alwaysCommCoordStrategy 2) =
      969 / 100 + 2 * ρ := by
  have hm0 : stage0Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec 1 1 := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦ (if p.1 = 0 ∧ p.2 = 0 then 0 else 19) + ρ
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesSymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec 1 1 := by ext b; cases b <;> rfl
    rw [hm1, stage1Ctrl_alwaysComm_zero]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesSymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesSymmetric ρ
    (alwaysCommCoordStrategy 2) c (Or.inr hm0) stage0Ctrl_alwaysComm_zero hc
  change (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (alwaysCommCoordStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesSymmetric_pa]
  ring

/-- Exact two-stage noiseless expected cost of `adaptiveCoordStrategy` under symmetric rates
starting at $(0, 0)$: silent at step $0$ and communicates at step $1$ only when at least one entity
is attacked (probability $1 - 0.7^2 = 0.51$), yielding $9.69 + 0.51 \rho$. -/
theorem noiselessExpectedTotalCost_adaptiveCoord_symm (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (adaptiveCoordStrategy 2) =
      969 / 100 + 51 / 100 * ρ := by
  have hm0 : stage0Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) = Bool.rec 0 0 := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else 19 + ρ
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesSymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then 1 else 0) (if x₁ = 1 then 1 else 0) := by
      ext b; cases b <;> rfl
    have hu1 : stage1Ctrl (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then .defend else .idle)
          (if x₀ = 1 ∧ x₁ = 1 then .idle else if x₁ = 1 then .defend else .idle) := by
      ext b
      cases b
      · rfl
      · simp only [stage1Ctrl, stage1CommonAfterOf, stage1TrajBefore, noiselessMsg_def,
          adaptiveCoordStrategy_ctrl_true, Fin.snoc_last]
        rw [hm1]
        fin_cases x₀ <;> fin_cases x₁ <;> simp [commOr_eq_one_iff]
    rw [hm1, hu1]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesSymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesSymmetric ρ
    (adaptiveCoordStrategy 2) c (Or.inl hm0) stage0Ctrl_adaptive_zero hc
  change (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (adaptiveCoordStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesSymmetric_pa]
  ring

/-- Exact two-stage noiseless expected cost of `neverCommGreedyStrategy` under asymmetric rates
starting at $(0, 0)$: equals $0.99 \cdot (0.45 \cdot 20 + 0.05 \cdot 20 + 0.05 \cdot 170) =
18315 / 1000$. -/
theorem noiselessExpectedTotalCost_neverCommGreedy_asym (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (neverCommGreedyStrategy 2) =
      18315 / 1000 := by
  have hm0 : stage0Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) = Bool.rec 0 0 := by
    ext b; cases b <;> rfl
  have hu0 : stage0Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) = Bool.rec .idle .idle := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then 0 else 99 / 5) else (if p.2 = 0 then 99 / 5 else 1683 / 10)
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesAsymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec 0 0 := by ext b; cases b <;> rfl
    have hu1 : stage1Ctrl (Bool.rec 0 0) (neverCommGreedyStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then .defend else .idle) (if x₁ = 1 then .defend else .idle) := by
      ext b; cases b <;> rfl
    rw [hm1, hu1]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesAsymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesAsymmetric ρ
    (neverCommGreedyStrategy 2) c (Or.inl hm0) hu0 hc
  change (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (neverCommGreedyStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesAsymmetric_pa_false, defenderRatesAsymmetric_pa_true]
  norm_num

/-- Exact two-stage noiseless expected cost of `alwaysCommCoordStrategy` under asymmetric rates
starting at $(0, 0)$: equals $1089 / 100 + 2 \rho$. -/
theorem noiselessExpectedTotalCost_alwaysCommCoord_asym (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (alwaysCommCoordStrategy 2) =
      1089 / 100 + 2 * ρ := by
  have hm0 : stage0Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) = Bool.rec 1 1 := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦ (if p.1 = 0 ∧ p.2 = 0 then 0 else 99 / 5) + ρ
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesAsymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (alwaysCommCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec 1 1 := by ext b; cases b <;> rfl
    rw [hm1, stage1Ctrl_alwaysComm_zero]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesAsymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesAsymmetric ρ
    (alwaysCommCoordStrategy 2) c (Or.inr hm0) stage0Ctrl_alwaysComm_zero hc
  change (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (alwaysCommCoordStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesAsymmetric_pa_false, defenderRatesAsymmetric_pa_true]
  ring

/-- Exact two-stage noiseless expected cost of `adaptiveCoordStrategy` under asymmetric rates
starting at $(0, 0)$: silent at step $0$ and communicates at step $1$ only when at least one entity
is attacked (probability $1 - (1 - 1/2)(1 - 1/10) = 11/20$), yielding
$1089 / 100 + 11 / 20 \cdot \rho$. -/
theorem noiselessExpectedTotalCost_adaptiveCoord_asym (ρ : ℝ) :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (adaptiveCoordStrategy 2) =
      1089 / 100 + 11 / 20 * ρ := by
  have hm0 : stage0Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) = Bool.rec 0 0 := by
    ext b; cases b <;> rfl
  let c : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else 99 / 5 + ρ
  have hc : ∀ x₀ x₁ : Fin 2,
      defenderRatesAsymmetric.discount *
          defenderBaseCost (Bool.rec x₀ x₁)
            (stage1Ctrl (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁)) +
        ρ * (if commOr (stage1Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁)) = 1
          then 1 else 0) =
      c (x₀, x₁) := by
    intro x₀ x₁
    have hm1 : stage1Comm (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then 1 else 0) (if x₁ = 1 then 1 else 0) := by
      ext b; cases b <;> rfl
    have hu1 : stage1Ctrl (Bool.rec 0 0) (adaptiveCoordStrategy 2) (Bool.rec x₀ x₁) =
        Bool.rec (if x₀ = 1 then .defend else .idle)
          (if x₀ = 1 ∧ x₁ = 1 then .idle else if x₁ = 1 then .defend else .idle) := by
      ext b
      cases b
      · rfl
      · simp only [stage1Ctrl, stage1CommonAfterOf, stage1TrajBefore, noiselessMsg_def,
          adaptiveCoordStrategy_ctrl_true, Fin.snoc_last]
        rw [hm1]
        fin_cases x₀ <;> fin_cases x₁ <;> simp [commOr_eq_one_iff]
    rw [hm1, hu1]
    fin_cases x₀ <;> fin_cases x₁ <;>
      simp [c, defenderRatesAsymmetric_discount, defenderBaseCost_def] <;> norm_num
  have hmain := noiselessExpectedTotalCost_two_from_zero_eq defenderRatesAsymmetric ρ
    (adaptiveCoordStrategy 2) c (Or.inl hm0) stage0Ctrl_adaptive_zero hc
  change (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
    (adaptiveCoordStrategy 2) = _
  rw [hmain, hm0]
  simp [c, defenderRatesAsymmetric_pa_false, defenderRatesAsymmetric_pa_true]
  ring

/-- Quantitative tradeoff at zero communication cost ($\rho = 0$): always communicating and
coordinating strictly outperforms never communicating ($9.69 < 22.515$) on the symmetric
cyber-defense model. -/
theorem noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 0
        (alwaysCommCoordStrategy 2) <
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 0
        (neverCommGreedyStrategy 2) := by
  rw [noiselessExpectedTotalCost_alwaysCommCoord_symm,
    noiselessExpectedTotalCost_neverCommGreedy_symm]
  norm_num

/-- Quantitative tradeoff at high communication cost ($\rho = 200$): never communicating strictly
outperforms always communicating ($22.515 < 409.69$) on the symmetric cyber-defense model. -/
theorem noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 200
        (neverCommGreedyStrategy 2) <
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 200
        (alwaysCommCoordStrategy 2) := by
  rw [noiselessExpectedTotalCost_alwaysCommCoord_symm,
    noiselessExpectedTotalCost_neverCommGreedy_symm]
  norm_num

/-- Adaptive event-triggered communication strictly outperforms always communicating for every
positive communication cost $\rho > 0$, while matching its control cost at $\rho = 0$
($9.69 + 0.51 \rho < 9.69 + 2 \rho$). -/
theorem noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord {ρ : ℝ} (hρ : 0 < ρ) :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (adaptiveCoordStrategy 2) <
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (alwaysCommCoordStrategy 2) := by
  rw [noiselessExpectedTotalCost_adaptiveCoord_symm,
    noiselessExpectedTotalCost_alwaysCommCoord_symm]
  linarith

/-- Quantitative tradeoff at zero communication cost ($\rho = 0$) on the asymmetric cyber-defense
model: always communicating and coordinating strictly outperforms never communicating
($10.89 < 18.315$). -/
theorem noiselessExpectedTotalCost_alwaysCommCoord_lt_neverCommGreedy_asym :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 0
        (alwaysCommCoordStrategy 2) <
      (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 0
        (neverCommGreedyStrategy 2) := by
  rw [noiselessExpectedTotalCost_alwaysCommCoord_asym,
    noiselessExpectedTotalCost_neverCommGreedy_asym]
  norm_num

/-- Quantitative tradeoff at high communication cost ($\rho = 200$) on the asymmetric
cyber-defense model: never communicating strictly outperforms always communicating
($18.315 < 410.89$). -/
theorem noiselessExpectedTotalCost_neverCommGreedy_lt_alwaysCommCoord_asym :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 200
        (neverCommGreedyStrategy 2) <
      (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 200
        (alwaysCommCoordStrategy 2) := by
  rw [noiselessExpectedTotalCost_alwaysCommCoord_asym,
    noiselessExpectedTotalCost_neverCommGreedy_asym]
  norm_num

/-- Adaptive event-triggered communication strictly outperforms always communicating for every
positive communication cost $\rho > 0$ on the asymmetric cyber-defense model, while matching its
control cost at $\rho = 0$ ($10.89 + 0.55 \rho < 10.89 + 2 \rho$). -/
theorem noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord_asym {ρ : ℝ} (hρ : 0 < ρ) :
    (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (adaptiveCoordStrategy 2) <
      (defenderDetMDP 2 defenderRatesAsymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
        (alwaysCommCoordStrategy 2) := by
  rw [noiselessExpectedTotalCost_adaptiveCoord_asym,
    noiselessExpectedTotalCost_alwaysCommCoord_asym]
  linarith

/-! ### Non-Vacuity Instantiations of Main Structural, DP, and Contraction Theorems -/

/-- Intended-domain instantiation of simplified-strategy structural optimality on
`defenderDetMDP T rates initState`: for every full-history strategy profile $\sigma$ and
communication cost $\rho \in \mathbb{R}$, there exists a `SimplifiedJointStrategy` achieving
noiseless expected total cost no greater than that of $\sigma$. -/
theorem defenderDetMDP_exists_simplifiedJointStrategy_le
    (T : ℕ) (rates : DefenderRates) (initState : Bool → Fin 2) (ρ : ℝ)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T) :
    ∃ s : SimplifiedJointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T,
      (defenderDetMDP T rates initState).noiselessExpectedTotalCost ρ s.toJointStrategy ≤
        (defenderDetMDP T rates initState).noiselessExpectedTotalCost ρ σ :=
  (defenderDetMDP T rates initState).noiseless_exists_simplifiedJointStrategy_le ρ σ

/-- Concrete simplified-strategy bound on `defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)`:
for every $\rho \in \mathbb{R}$, there exists a two-stage `SimplifiedJointStrategy` achieving
noiseless expected total cost at most $969 / 100 + 51 / 100 \cdot \rho$. -/
theorem defenderDetMDP_symm_exists_simplifiedJointStrategy_le_adaptive (ρ : ℝ) :
    ∃ s : SimplifiedJointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) 2,
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost ρ
          s.toJointStrategy ≤
        969 / 100 + 51 / 100 * ρ := by
  obtain ⟨s, hs⟩ := defenderDetMDP_exists_simplifiedJointStrategy_le
    2 defenderRatesSymmetric (Bool.rec 0 0) ρ (adaptiveCoordStrategy 2)
  exact ⟨s, hs.trans_eq (noiselessExpectedTotalCost_adaptiveCoord_symm ρ)⟩

/-- Intended-domain instantiation of Bellman-greedy coordinator dynamic program optimality on
`defenderDetMDP T rates initState`: `optNoiselessCoordinatorStrategy ρ` minimizes noiseless expected
total cost over all full-history decentralized `JointStrategy` profiles. -/
theorem defenderDetMDP_noiselessExpectedTotalCost_optCoordinator_le
    (T : ℕ) (rates : DefenderRates) (initState : Bool → Fin 2) (ρ : ℝ)
    (σ : JointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction) T) :
    (defenderDetMDP T rates initState).noiselessExpectedTotalCost ρ
        ((defenderDetMDP T rates initState).optNoiselessCoordinatorStrategy ρ).toJointStrategy ≤
      (defenderDetMDP T rates initState).noiselessExpectedTotalCost ρ σ :=
  (defenderDetMDP T rates initState).noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le
    ρ σ

/-- On the two-stage symmetric cyber-defense model starting at $(0, 0)$ with $\rho = 0$, the
initial optimal coordinator dynamic programming value `noiselessDPValueBefore 0 0 _ initDist` is at
most `alwaysCommCoordStrategy 2`'s expected cost $969 / 100$ ($9.69$). -/
theorem defenderDetMDP_symm_optDPValue_le_alwaysCommCoord :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessDPValueBefore
        0 0 (Nat.zero_le 2)
        (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).initDist ≤
      969 / 100 := by
  let sys := defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)
  have hval := sys.noiselessCoordExpectedCost_optNoiselessCoordinatorStrategy_eq 0
  rw [TwoAgentCommMDP.noiselessCoordExpectedCost_def,
    ← CoordinatorStrategy.toJointStrategy_def] at hval
  rw [← hval]
  exact (sys.noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le 0
    (alwaysCommCoordStrategy 2)).trans_eq
    (by simpa using noiselessExpectedTotalCost_alwaysCommCoord_symm 0)

/-- On the two-stage symmetric cyber-defense model starting at $(0, 0)$ with $\rho = 0$, the
optimal coordinator dynamic programming value is strictly less than the uncoordinated greedy
defense cost $22515 / 1000$ ($22.515$) of `neverCommGreedyStrategy 2`. -/
theorem defenderDetMDP_symm_optDPValue_lt_neverCommGreedy :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessDPValueBefore
        0 0 (Nat.zero_le 2)
        (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).initDist <
      (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).noiselessExpectedTotalCost 0
        (neverCommGreedyStrategy 2) := by
  rw [noiselessExpectedTotalCost_neverCommGreedy_symm]
  exact lt_of_le_of_lt defenderDetMDP_symm_optDPValue_le_alwaysCommCoord (by norm_num)

/-- Intended-domain instantiation of the infinite-horizon two-phase Bellman contraction on
`defenderTimeInvariantMDP defenderRatesSymmetric` at discount factor $\vartheta = 0.95$
($0 \le 0.95 < 1$). -/
theorem defenderTimeInvariantMDP_symm_contractingWith (ρ : ℝ) :
    ContractingWith ⟨(0.95 : ℝ), by norm_num⟩
      ((defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonBellmanOp ρ 0.95) :=
  (defenderTimeInvariantMDP defenderRatesSymmetric).contractingWith_infiniteHorizonBellmanOp ρ
    (by norm_num : (0 : ℝ) ≤ 0.95) (by norm_num : (0.95 : ℝ) < 1)

/-- Exact fixed-point identity for the infinite-horizon optimal belief value function on
`defenderTimeInvariantMDP defenderRatesSymmetric` at discount factor $\vartheta = 0.95$. -/
theorem defenderTimeInvariantMDP_symm_optValue_isFixedPt (ρ : ℝ) :
    Function.IsFixedPt
      ((defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonBellmanOp ρ 0.95)
      ((defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonOptValue ρ 0.95
        (by norm_num) (by norm_num)) :=
  (defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonOptValue_isFixedPt ρ 0.95
    (by norm_num) (by norm_num)

/-- Supremum-norm convergence of infinite-horizon value iteration on
`defenderTimeInvariantMDP defenderRatesSymmetric` at discount factor $\vartheta = 0.95$ from every
initial bounded belief value function $V_0 \in \mathrm{BeliefValueSpace}$. -/
theorem defenderTimeInvariantMDP_symm_tendsto_valueIteration (ρ : ℝ)
    (V₀ : BeliefValueSpace (fun _ : Bool ↦ Fin 2)) :
    Filter.Tendsto
      (fun n ↦
        ((defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonBellmanOp ρ 0.95)^[n] V₀)
      Filter.atTop
      (𝓝 ((defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonOptValue ρ 0.95
        (by norm_num) (by norm_num))) :=
  (defenderTimeInvariantMDP defenderRatesSymmetric).tendsto_iterate_infiniteHorizonBellmanOp ρ 0.95
    (by norm_num) (by norm_num) V₀

/-- Intended-domain instantiation of the infinite-horizon two-phase Bellman contraction on
`defenderTimeInvariantMDP defenderRatesAsymmetric` at discount factor $\vartheta = 0.99$
($0 \le 0.99 < 1$). -/
theorem defenderTimeInvariantMDP_asym_contractingWith (ρ : ℝ) :
    ContractingWith ⟨(0.99 : ℝ), by norm_num⟩
      ((defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonBellmanOp ρ 0.99) :=
  (defenderTimeInvariantMDP defenderRatesAsymmetric).contractingWith_infiniteHorizonBellmanOp ρ
    (by norm_num : (0 : ℝ) ≤ 0.99) (by norm_num : (0.99 : ℝ) < 1)

/-- Exact fixed-point identity for the infinite-horizon optimal belief value function on
`defenderTimeInvariantMDP defenderRatesAsymmetric` at discount factor $\vartheta = 0.99$. -/
theorem defenderTimeInvariantMDP_asym_optValue_isFixedPt (ρ : ℝ) :
    Function.IsFixedPt
      ((defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonBellmanOp ρ 0.99)
      ((defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonOptValue ρ 0.99
        (by norm_num) (by norm_num)) :=
  (defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonOptValue_isFixedPt ρ 0.99
    (by norm_num) (by norm_num)

/-- Supremum-norm convergence of infinite-horizon value iteration on
`defenderTimeInvariantMDP defenderRatesAsymmetric` at discount factor $\vartheta = 0.99$ from
every initial bounded belief value function $V_0 \in \mathrm{BeliefValueSpace}$. -/
theorem defenderTimeInvariantMDP_asym_tendsto_valueIteration (ρ : ℝ)
    (V₀ : BeliefValueSpace (fun _ : Bool ↦ Fin 2)) :
    Filter.Tendsto
      (fun n ↦
        ((defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonBellmanOp ρ 0.99)^[n]
          V₀)
      Filter.atTop
      (𝓝 ((defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonOptValue ρ 0.99
        (by norm_num) (by norm_num))) :=
  (defenderTimeInvariantMDP defenderRatesAsymmetric).tendsto_iterate_infiniteHorizonBellmanOp ρ
    0.99 (by norm_num) (by norm_num) V₀

/-- Intended-domain global infinite-horizon discounted optimality on
`defenderTimeInvariantMDP defenderRatesSymmetric` at $\vartheta = 0.95$. -/
theorem defenderTimeInvariantMDP_symm_infiniteHorizon_optimal (ρ : ℝ)
    (σ : InfiniteJointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction)) :
    (defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonDiscountedCost ρ 0.95
        ((defenderTimeInvariantMDP defenderRatesSymmetric).optInfiniteHorizonCoordinatorStrategy ρ
          0.95 (by norm_num) (by norm_num)).toInfiniteJointStrategy ≤
      (defenderTimeInvariantMDP defenderRatesSymmetric).infiniteHorizonDiscountedCost ρ 0.95 σ :=
  let ti := defenderTimeInvariantMDP defenderRatesSymmetric
  ti.infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le
    ρ 0.95 (by norm_num) (by norm_num) σ

/-- Intended-domain global infinite-horizon discounted optimality on
`defenderTimeInvariantMDP defenderRatesAsymmetric` at $\vartheta = 0.99$. -/
theorem defenderTimeInvariantMDP_asym_infiniteHorizon_optimal (ρ : ℝ)
    (σ : InfiniteJointStrategy (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ DefenderAction)) :
    (defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonDiscountedCost ρ 0.99
        ((defenderTimeInvariantMDP defenderRatesAsymmetric).optInfiniteHorizonCoordinatorStrategy ρ
          0.99 (by norm_num) (by norm_num)).toInfiniteJointStrategy ≤
      (defenderTimeInvariantMDP defenderRatesAsymmetric).infiniteHorizonDiscountedCost ρ 0.99
          σ :=
  let ti := defenderTimeInvariantMDP defenderRatesAsymmetric
  ti.infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le
    ρ 0.99 (by norm_num) (by norm_num) σ

end Papers.arxiv_2104_10923
