module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2104_10923.CoordinatorBeliefs
public import Papers.arxiv_2104_10923.SimplifiedStrategies

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coordinator Dynamic Program and Global Optimality

This module formalizes the full-history coordinator optimality equivalence (Lemma 2), noiseless
channel observation probabilities, centralized dynamic programming equations, Bellman-greedy
coordinator strategy synthesis, and global optimality theorems of Section 4 (`Coordinator.tex`,
lines 26–32 and 72–135) and Section 5 (`Coordinator.tex`, lines 226–240) of Sudhakara, Kartik,
Jain, and Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem"
(`arXiv:2104.10923v1`), under standard Lean axioms.

Specifically:
1. **Noiseless channel observation probabilities**: Given factorized coordinator beliefs
   $(\pi^1, \pi^2)$ and communication prescriptions $(\gamma^1, \gamma^2)$, we define
   `probNoiselessObsNone` ($P(Z_t = \phi \mid \pi^{1,2}, \gamma^{1,2})$) and
   `probNoiselessObsSome` ($P(Z_t = (x^1, x^2) \mid \pi^{1,2}, \gamma^{1,2})$), prove that they
   sum to $1$ over `CommMsg sys.State`, and prove that they match the exact conditional channel
   observation probabilities under `rolloutAfter` at $p_e = 0$ on every positive-probability
   pre-communication history $C_t$.
2. **Dynamic program and Bellman optimality**: We define the two-phase backward Bellman value
   functions `stateDepDPValueBefore` ($V_t$) and `stateDepDPValueAfter` ($V_{t^+}$) for general
   state-dependent communication costs $\rho(X_t)$ and specialize them to constant
   $\rho \in \mathbb{R}$ (`noiselessDPValueBefore`, `noiselessDPValueAfter`). Using belief-feedback
   prescription policies (`optStateDepCoordinatorStrategy`, `optNoiselessCoordinatorStrategy`), we
   establish exact Bellman optimality over all centralized `CoordinatorStrategy` profiles and, via
   `coordExpectedStateDepCost_le_forall_jointStrategy_iff` (combining Proposition 1 and
   `coordinatorEquivSimplified`), over all full-history decentralized `JointStrategy` profiles.

## Main declarations

- `TwoAgentCommMDP.coordExpectedStateDepCost_le_forall_jointStrategy_iff`,
  `TwoAgentCommMDP.coordExpectedCost_le_forall_jointStrategy_iff`,
  `TwoAgentCommMDP.noiselessCoordExpectedCost_le_forall_jointStrategy_iff`:
  Lemma 2 (``) equivalence between coordinator optimality and optimality in the
  original full-history `JointStrategy` problem.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.probNoiselessObsNone`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probNoiselessObsSome`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probNoiselessObsNone_add_sum_some_eq_one`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_condProbObsNone_eq`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_condProbObsSome_eq`: noiseless channel
  observation probabilities, normalization, and conditional probability matching.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.stateDepDPValueBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.stateDepDPValueAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiselessDPValueBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiselessDPValueAfter`: backward dynamic programming
  value functions for state-dependent and constant communication costs.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.optStateDepCoordinatorStrategy`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.optNoiselessCoordinatorStrategy`: Bellman-greedy
  optimal coordinator strategies.
- `TwoAgentCommMDP.coordExpectedStateDepCost_optStateDepCoordinatorStrategy_eq`,
  `TwoAgentCommMDP.stateDepDPValueBefore_le_coordExpectedStateDepCost`,
  `TwoAgentCommMDP.expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le`,
  `TwoAgentCommMDP.noiselessCoordExpectedCost_optNoiselessCoordinatorStrategy_eq`,
  `TwoAgentCommMDP.noiselessDPValueBefore_le_noiselessCoordExpectedCost`,
  `TwoAgentCommMDP.noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le`:
  exact value attainment and global optimality over coordinator and full-history strategies.

## Source correspondence

- `Coordinator.tex`:
  - Lemma 2 (``, lines 26–32):
    `TwoAgentCommMDP.coordExpectedStateDepCost_le_forall_jointStrategy_iff`,
    `TwoAgentCommMDP.coordExpectedCost_le_forall_jointStrategy_iff`,
    `TwoAgentCommMDP.noiselessCoordExpectedCost_le_forall_jointStrategy_iff`.
  - Equations `` and `` (lines 72–83):
    `TwoAgentCommMDP.probNoiselessObsNone`, `TwoAgentCommMDP.probNoiselessObsSome`,
    `TwoAgentCommMDP.probNoiselessObsNone_eq_prod_prescMatchMass`,
    `TwoAgentCommMDP.probNoiselessObsNone_add_sum_some_eq_one`,
    `TwoAgentCommMDP.noiseless_condProbObsNone_eq`,
    `TwoAgentCommMDP.noiseless_condProbObsSome_eq`.
  - Theorem 1 (``, equation ``, lines 116–134):
    `TwoAgentCommMDP.noiselessDPValueBefore`, `TwoAgentCommMDP.noiselessDPValueAfter`,
    `TwoAgentCommMDP.noiselessDPValueBefore_last`, `TwoAgentCommMDP.noiselessDPValueAfter_eq`,
    `TwoAgentCommMDP.noiselessDPValueBefore_lt`,
    `TwoAgentCommMDP.optNoiselessCoordinatorStrategy`,
    `TwoAgentCommMDP.noiselessCoordExpectedCost_optNoiselessCoordinatorStrategy_eq`,
    `TwoAgentCommMDP.noiselessDPValueBefore_le_noiselessCoordExpectedCost`,
    `TwoAgentCommMDP.noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le`.
  - Section 5 state-dependent communication cost (``, eqs. (37)–(38), lines
    226–240): `TwoAgentCommMDP.stateDepDPValueBefore`, `TwoAgentCommMDP.stateDepDPValueAfter`,
    `TwoAgentCommMDP.stateDepDPValueBefore_last`, `TwoAgentCommMDP.stateDepDPValueAfter_eq`,
    `TwoAgentCommMDP.stateDepDPValueBefore_lt`,
    `TwoAgentCommMDP.optStateDepCoordinatorStrategy`,
    `TwoAgentCommMDP.coordExpectedStateDepCost_optStateDepCoordinatorStrategy_eq`,
    `TwoAgentCommMDP.stateDepDPValueBefore_le_coordExpectedStateDepCost`,
    `TwoAgentCommMDP.expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### Finite Expectation Helpers -/

private lemma sum_pmf_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (g : α → β) (w : β → ℝ) :
    (∑ b : β, ((P.map g) b).toReal * w b) = ∑ a : α, (P a).toReal * w (g a) := by
  classical
  have hterm (b : β) :
      ((P.map g) b).toReal * w b = ∑ a : α, (if b = g a then (P a).toReal else 0) * w b := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> [rfl; simp]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]; · simp
  · intro b _ hne; simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma sum_pmf_bind_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (Q : α → PMF β) (w : β → ℝ) :
    (∑ b : β, ((P.bind Q) b).toReal * w b) =
      ∑ a : α, (P a).toReal * ∑ b : β, (Q a b).toReal * w b := by
  simp_rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_boolPi_mul_real {α : Bool → Type*} [∀ i, Fintype (α i)]
    (w0 : α false → ℝ) (w1 : α true → ℝ) :
    (∑ x : ∀ i : Bool, α i, w0 (x false) * w1 (x true)) =
      (∑ x0 : α false, w0 x0) * (∑ x1 : α true, w1 x1) := by
  let e : (∀ i : Bool, α i) ≃ α false × α true :=
    ⟨fun f ↦ (f false, f true), fun p i ↦ Bool.rec p.1 p.2 i,
      fun f ↦ by ext i; cases i <;> rfl, fun _ ↦ rfl⟩
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl

private lemma sum_prod_pmf_bool_eq_one {α : Bool → Type*} [∀ i, Fintype (α i)]
    (π : ∀ i : Bool, PMF (α i)) :
    (∑ x : ∀ i : Bool, α i, (π false (x false)).toReal * (π true (x true)).toReal) = 1 := by
  rw [sum_boolPi_mul_real (fun x0 ↦ (π false x0).toReal) (fun x1 ↦ (π true x1).toReal),
    PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, mul_one]

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Finite function-space instance for prescriptions on `sys.State i`. -/
noncomputable scoped instance instFintypeFromState (i : Bool) {β : Type*} [Fintype β] :
    Fintype (sys.State i → β) := by classical infer_instance

/-- Lemma 2 (``) for general $p_e \in [0, 1]$ and state-dependent $\rho$: $d^*$ is
optimal for the coordinator iff its induced strategy is optimal over all `JointStrategy` profiles.
-/
theorem coordExpectedStateDepCost_le_forall_jointStrategy_iff (pe : ℝ) (hpe0 : 0 ≤ pe)
    (hpe1 : pe ≤ 1) (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ dStar ≤
          sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ d) ↔
      (∀ σ : JointStrategy sys.State sys.Action T,
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
            (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ σ) := by
  rw [sys.coordExpectedStateDepCost_le_forall_iff]
  refine ⟨fun hs σ ↦ ?_, fun hσ s ↦ hσ s.toJointStrategy⟩
  obtain ⟨s, hle⟩ := sys.exists_simplifiedJointStrategy_le_stateDep pe hpe0 hpe1 ρ σ
  exact (hs s).trans hle

/-- Lemma 2 (``) for constant $\rho \in \mathbb{R}$ and $p_e \in [0, 1]$:
coordinator optimality iff optimality over all full-history `JointStrategy` profiles. -/
theorem coordExpectedCost_le_forall_jointStrategy_iff (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : ℝ) (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.coordExpectedCost pe hpe0 hpe1 ρ dStar ≤ sys.coordExpectedCost pe hpe0 hpe1 ρ d) ↔
      (∀ σ : JointStrategy sys.State sys.Action T,
        sys.expectedTotalCost pe hpe0 hpe1 ρ (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.expectedTotalCost pe hpe0 hpe1 ρ σ) := by
  simp only [coordExpectedCost_def, expectedTotalCost_def]
  exact sys.coordExpectedStateDepCost_le_forall_jointStrategy_iff pe hpe0 hpe1 (fun _ ↦ ρ) dStar

/-- Lemma 2 (``) for the noiseless model ($p_e = 0$): coordinator optimality iff
optimality of the induced strategy over all full-history `JointStrategy` profiles. -/
theorem noiselessCoordExpectedCost_le_forall_jointStrategy_iff (ρ : ℝ)
    (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.noiselessCoordExpectedCost ρ dStar ≤ sys.noiselessCoordExpectedCost ρ d) ↔
      (∀ σ : JointStrategy sys.State sys.Action T,
        sys.noiselessExpectedTotalCost ρ (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.noiselessExpectedTotalCost ρ σ) := by
  simp only [noiselessCoordExpectedCost_def, noiselessExpectedTotalCost_def]
  exact sys.coordExpectedCost_le_forall_jointStrategy_iff 0 le_rfl zero_le_one ρ dStar

/-! ### Noiseless Channel Observation Probabilities -/

/-- Probability $P(Z_t = \phi \mid \pi^{1,2}, \gamma^{1,2})$ of observing no state transmission
(`none`) in the noiseless model when agent beliefs are $\pi = (\pi^1, \pi^2)$ and communication
prescriptions are $\gamma = (\gamma^1, \gamma^2)$. -/
noncomputable def probNoiselessObsNone (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  ∑ x : ∀ i : Bool, sys.State i,
    (if γ false (x false) = 0 then (1 : ℝ) else 0) *
      (if γ true (x true) = 0 then (1 : ℝ) else 0) *
      ((π false (x false)).toReal * (π true (x true)).toReal)

/-- Unfolding formula for `probNoiselessObsNone`. -/
lemma probNoiselessObsNone_def (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probNoiselessObsNone π γ =
      ∑ x : ∀ i : Bool, sys.State i,
        (if γ false (x false) = 0 then (1 : ℝ) else 0) *
          (if γ true (x true) = 0 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) :=
  rfl

/-- `probNoiselessObsNone` factors as the product of the two agents' silent-state prior masses
`prescMatchMass i (π i) (γ i) 0`. -/
theorem probNoiselessObsNone_eq_prod_prescMatchMass (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probNoiselessObsNone π γ = ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) 0 := by
  rw [probNoiselessObsNone_def, Fintype.prod_bool, prescMatchMass_def, prescMatchMass_def]
  have hrearrange :
      (∑ x : ∀ i : Bool, sys.State i,
        (if γ false (x false) = 0 then (1 : ℝ) else 0) *
          (if γ true (x true) = 0 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal)) =
      ∑ x : ∀ i : Bool, sys.State i,
        ((if γ false (x false) = 0 then (1 : ℝ) else 0) * (π false (x false)).toReal) *
          ((if γ true (x true) = 0 then (1 : ℝ) else 0) * (π true (x true)).toReal) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrearrange, sum_boolPi_mul_real
    (fun x0 ↦ (if γ false x0 = 0 then (1 : ℝ) else 0) * (π false x0).toReal)
    (fun x1 ↦ (if γ true x1 = 0 then (1 : ℝ) else 0) * (π true x1).toReal)]
  ring

/-- `probNoiselessObsNone` is nonnegative. -/
lemma probNoiselessObsNone_nonneg (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    0 ≤ sys.probNoiselessObsNone π γ := by
  rw [sys.probNoiselessObsNone_eq_prod_prescMatchMass, Fintype.prod_bool]
  exact mul_nonneg (sys.prescMatchMass_nonneg _ _ _ _) (sys.prescMatchMass_nonneg _ _ _ _)

/-- Probability $P(Z_t = x_{\mathrm{obs}} \mid \pi^{1,2}, \gamma^{1,2})$ of observing joint state
`some xObs` in the noiseless model when agent beliefs are $\pi = (\pi^1, \pi^2)$ and communication
prescriptions are $\gamma = (\gamma^1, \gamma^2)$. -/
noncomputable def probNoiselessObsSome (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i)
    (xObs : ∀ i : Bool, sys.State i) : ℝ :=
  (if commOr (fun i ↦ γ i (xObs i)) = 1 then (1 : ℝ) else 0) *
    ((π false (xObs false)).toReal * (π true (xObs true)).toReal)

/-- Unfolding formula for `probNoiselessObsSome`. -/
lemma probNoiselessObsSome_def (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i)
    (xObs : ∀ i : Bool, sys.State i) :
    sys.probNoiselessObsSome π γ xObs =
      (if commOr (fun i ↦ γ i (xObs i)) = 1 then (1 : ℝ) else 0) *
        ((π false (xObs false)).toReal * (π true (xObs true)).toReal) :=
  rfl

/-- `probNoiselessObsSome` written in terms of $\max(\gamma^1(x^1), \gamma^2(x^2))$. -/
lemma probNoiselessObsSome_eq_max (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i)
    (xObs : ∀ i : Bool, sys.State i) :
    sys.probNoiselessObsSome π γ xObs =
      max ((γ false (xObs false) : ℕ) : ℝ) ((γ true (xObs true) : ℕ) : ℝ) *
        ((π false (xObs false)).toReal * (π true (xObs true)).toReal) := by
  rw [probNoiselessObsSome_def, ite_commOr_eq_one, cast_commOr_eq_max]

/-- `probNoiselessObsSome` is nonnegative. -/
lemma probNoiselessObsSome_nonneg (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i)
    (xObs : ∀ i : Bool, sys.State i) :
    0 ≤ sys.probNoiselessObsSome π γ xObs := by
  rw [probNoiselessObsSome_def]
  exact mul_nonneg (by split_ifs <;> norm_num)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Total probability mass of noiseless channel observations over `none` and all `some xObs`
sums to $1$. -/
theorem probNoiselessObsNone_add_sum_some_eq_one (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.probNoiselessObsNone π γ +
      ∑ xObs : ∀ i : Bool, sys.State i, sys.probNoiselessObsSome π γ xObs = 1 := by
  rw [probNoiselessObsNone_def, ← Finset.sum_add_distrib]
  have hpoint : ∀ x : ∀ i : Bool, sys.State i,
      (if γ false (x false) = 0 then (1 : ℝ) else 0) *
          (if γ true (x true) = 0 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) +
        sys.probNoiselessObsSome π γ x =
      (π false (x false)).toReal * (π true (x true)).toReal := by
    intro x
    rw [probNoiselessObsSome_def, ← add_mul,
      ite_both_zero_eq_one_sub_commOr (fun i ↦ γ i (x i)),
      ite_commOr_eq_one (fun i ↦ γ i (x i))]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hpoint x, sum_prod_pmf_bool_eq_one π]

/-! ### Conditional Observation Probabilities and Unnormalized Trajectory Bridges -/

private lemma probCommonBefore_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) :
    0 ≤ sys.probCommonBefore pe hpe0 hpe1 σ hk c := by
  rw [probCommonBefore_def]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [probBefore_def]; exact ENNReal.toReal_nonneg

private lemma probCommonAfter_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    0 ≤ sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [probCommonAfter_def]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [probAfter_def]; exact ENNReal.toReal_nonneg

private lemma probCommonBefore_eq_sum_traj (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    [DecidableEq (CommonInfoBefore sys.State k)]
    (c : CommonInfoBefore sys.State k) :
    sys.probCommonBefore pe hpe0 hpe1 σ hk c =
      ∑ τ : TrajBefore sys.State sys.Action k,
        (sys.rolloutBefore pe hpe0 hpe1 σ k hk τ).toReal * (if τ.2 = c then 1 else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · rw [probCommonBefore_def]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [probBefore_def]; simp
  · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probCommonAfter_eq_sum_traj (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    [DecidableEq (CommonInfoAfter sys.State t.1)]
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonAfter pe hpe0 hpe1 σ t cPlus =
      ∑ τ : TrajAfter sys.State sys.Action t.1,
        (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal * (if τ.2 = cPlus then 1 else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
  · rw [probCommonAfter_def]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [probAfter_def]; simp
  · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma sum_trajBefore_currState_common (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (w : (∀ i : Bool, sys.State i) → CommonInfoBefore sys.State k → ℝ) :
    (∑ τ : TrajBefore sys.State sys.Action k,
      (sys.rolloutBefore pe hpe0 hpe1 σ k hk τ).toReal * w τ.currJointState τ.2) =
      ∑ c : CommonInfoBefore sys.State k, ∑ x : ∀ i : Bool, sys.State i,
        sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c * w x c := by
  have h := (sum_pmf_map_toReal (sys.rolloutBefore pe hpe0 hpe1 σ k hk)
    (fun τ ↦ (τ.currJointState, τ.2)) (fun p ↦ w p.1 p.2)).symm
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [probJointStateCommonBefore_def]

private lemma sum_trajAfter_currState_common (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (w : (∀ i : Bool, sys.State i) → CommonInfoAfter sys.State t.1 → ℝ) :
    (∑ τ : TrajAfter sys.State sys.Action t.1,
      (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal * w τ.currJointState τ.2) =
      ∑ cPlus : CommonInfoAfter sys.State t.1, ∑ x : ∀ i : Bool, sys.State i,
        sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus * w x cPlus := by
  have h := (sum_pmf_map_toReal (sys.rolloutAfter pe hpe0 hpe1 σ t)
    (fun τ ↦ (τ.currJointState, τ.2)) (fun p ↦ w p.1 p.2)).symm
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun cPlus _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [probJointStateCommonAfter_def]

private lemma probJointStateCommonBefore_le (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c ≤
      sys.probCommonBefore pe hpe0 hpe1 σ hk c := by
  classical
  have hsum : (∑ y : ∀ i : Bool, sys.State i,
      sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk y c) =
      sys.probCommonBefore pe hpe0 hpe1 σ hk c := by
    have h := sys.sum_trajBefore_currState_common pe hpe0 hpe1 σ hk
      (fun _ c' ↦ if c' = c then 1 else 0)
    rw [Finset.sum_eq_single c] at h
    · simp only [↓reduceIte, mul_one] at h
      exact h.symm.trans (sys.probCommonBefore_eq_sum_traj pe hpe0 hpe1 σ hk c).symm
    · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [← hsum]
  exact Finset.single_le_sum
    (f := fun y ↦ sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk y c)
    (fun _ _ ↦ by rw [probJointStateCommonBefore_def]; exact ENNReal.toReal_nonneg)
    (Finset.mem_univ x)

private lemma probJointStateCommonAfter_le (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus ≤
      sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  classical
  have hsum : (∑ y : ∀ i : Bool, sys.State i,
      sys.probJointStateCommonAfter pe hpe0 hpe1 σ t y cPlus) =
      sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
    have h := sys.sum_trajAfter_currState_common pe hpe0 hpe1 σ t
      (fun _ c' ↦ if c' = cPlus then 1 else 0)
    rw [Finset.sum_eq_single cPlus] at h
    · simp only [↓reduceIte, mul_one] at h
      exact h.symm.trans (sys.probCommonAfter_eq_sum_traj pe hpe0 hpe1 σ t cPlus).symm
    · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [← hsum]
  exact Finset.single_le_sum
    (f := fun y ↦ sys.probJointStateCommonAfter pe hpe0 hpe1 σ t y cPlus)
    (fun _ _ ↦ by rw [probJointStateCommonAfter_def]; exact ENNReal.toReal_nonneg)
    (Finset.mem_univ x)

private lemma probJointStateCommonBefore_eq_coordBelief_mul (pe : ℝ) (hpe0 : 0 ≤ pe)
    (hpe1 : pe ≤ 1) (d : CoordinatorStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy hk x c =
      ((sys.coordBeliefBefore d false k hk c (x false)).toReal *
        (sys.coordBeliefBefore d true k hk c (x true)).toReal) *
        sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c := by
  by_cases hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c
  · have hcond := sys.condJointStateProbBefore_eq_prod_coordBelief pe hpe0 hpe1 d hk x c hpos
    rw [condJointStateProbBefore_def, div_eq_iff (ne_of_gt hpos), Fintype.prod_bool] at hcond
    linarith
  · have hzero : sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c = 0 :=
      le_antisymm (not_lt.mp hpos) (sys.probCommonBefore_nonneg pe hpe0 hpe1 _ hk c)
    have hjzero : sys.probJointStateCommonBefore pe hpe0 hpe1 d.toJointStrategy hk x c = 0 :=
      le_antisymm ((sys.probJointStateCommonBefore_le pe hpe0 hpe1 _ hk x c).trans_eq hzero)
        (by rw [probJointStateCommonBefore_def]; exact ENNReal.toReal_nonneg)
    rw [hzero, hjzero, mul_zero]

private lemma probJointStateCommonAfter_eq_coordBelief_mul (pe : ℝ) (hpe0 : 0 ≤ pe)
    (hpe1 : pe ≤ 1) (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probJointStateCommonAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus =
      ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
        (sys.coordBeliefAfter d true t cPlus (x true)).toReal) *
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus := by
  by_cases hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus
  · have hcond := sys.condJointStateProbAfter_eq_prod_coordBelief pe hpe0 hpe1 d t x cPlus hpos
    rw [condJointStateProbAfter_def, div_eq_iff (ne_of_gt hpos), Fintype.prod_bool] at hcond
    linarith
  · have hzero : sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus = 0 :=
      le_antisymm (not_lt.mp hpos) (sys.probCommonAfter_nonneg pe hpe0 hpe1 _ t cPlus)
    have hjzero : sys.probJointStateCommonAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus = 0 :=
      le_antisymm ((sys.probJointStateCommonAfter_le pe hpe0 hpe1 _ t x cPlus).trans_eq hzero)
        (by rw [probJointStateCommonAfter_def]; exact ENNReal.toReal_nonneg)
    rw [hzero, hjzero, mul_zero]

private lemma appendCommonInfo_inj_iff {X : Bool → Type u} {k : ℕ}
    (c₁ c₂ : CommonInfoBefore X k) (z₁ z₂ : CommMsg X) (m₁ m₂ : Bool → CommAct) :
    appendCommonInfo c₁ z₁ m₁ = appendCommonInfo c₂ z₂ m₂ ↔
      c₁ = c₂ ∧ z₁ = z₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  exact ⟨Prod.ext (by simpa using congr_arg Fin.init h1) (by simpa using congr_arg Fin.init h2),
    by simpa using congr_fun h1 (Fin.last k), by simpa using congr_fun h2 (Fin.last k)⟩

private lemma probCommonAfter_appendCommonInfo_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (z : CommMsg sys.State) (m : Bool → CommAct) :
    sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t (appendCommonInfo c z m) =
      (∑ x : ∀ i : Bool, sys.State i,
        (if m = fun i ↦ d.commPresc t i c (x i) then
          (channelPMF pe hpe0 hpe1 x m z).toReal
        else 0) *
          ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
            (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) *
        sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c := by
  classical
  rw [sys.probCommonAfter_eq_sum_traj, rolloutAfter_def, sum_pmf_bind_toReal]
  have hinner : ∀ τ₀ : TrajBefore sys.State sys.Action t.1,
      (∑ τ : TrajAfter sys.State sys.Action t.1,
        (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ τ).toReal *
          (if τ.2 = appendCommonInfo c z m then 1 else 0)) =
        (if τ₀.2 = c then 1 else 0) *
          (if m = fun i ↦ d.commPresc t i c (τ₀.currJointState i) then
            (channelPMF pe hpe0 hpe1 τ₀.currJointState m z).toReal
          else 0) := by
    intro τ₀
    rw [stepCommCtrl_def, sum_pmf_map_toReal, Finset.sum_eq_single z]
    · change (channelPMF pe hpe0 hpe1 τ₀.currJointState
          (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) z).toReal *
        (if appendCommonInfo τ₀.2 z (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) =
          appendCommonInfo c z m then 1 else 0) = _
      by_cases hc : τ₀.2 = c
      · subst hc
        by_cases hm : m = fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)
        · subst hm; simp
        · have hne : appendCommonInfo τ₀.2 z
              (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) ≠ appendCommonInfo τ₀.2 z m :=
            fun heq ↦ hm ((appendCommonInfo_inj_iff _ _ _ _ _ _).mp heq).2.2.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_zero]
      · have hne : appendCommonInfo τ₀.2 z
            (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) ≠ appendCommonInfo c z m :=
          fun heq ↦ hc ((appendCommonInfo_inj_iff _ _ _ _ _ _).mp heq).1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc), zero_mul]
    · intro z' _ hzne
      let m' : Bool → CommAct := fun i ↦ (d.toJointStrategy i).comm t (τ₀.agentInfo i)
      change (channelPMF pe hpe0 hpe1 τ₀.currJointState m' z').toReal *
        (if appendCommonInfo τ₀.2 z' m' = appendCommonInfo c z m then 1 else 0) = 0
      have hne : appendCommonInfo τ₀.2 z' m' ≠ appendCommonInfo c z m :=
        fun heq ↦ hzne ((appendCommonInfo_inj_iff _ _ _ _ _ _).mp heq).2.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  simp_rw [hinner]
  rw [sys.sum_trajBefore_currState_common pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt)
    (fun x c' ↦ (if c' = c then 1 else 0) *
      if m = fun i ↦ d.commPresc t i c (x i) then (channelPMF pe hpe0 hpe1 x m z).toReal else 0)]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sys.probJointStateCommonBefore_eq_coordBelief_mul]
    ring
  · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- In the noiseless model ($p_e = 0$), `probCommonAfter` at `appendCommonInfo c none m` vanishes
whenever $m \ne (0, 0)$. -/
lemma noiseless_probCommonAfter_none_of_ne_zero
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) {m : Bool → CommAct} (hm : m ≠ fun _ ↦ 0) :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c none m) =
      0 := by
  rw [sys.probCommonAfter_appendCommonInfo_eq]
  have hm1 : commOr m = 1 := by
    rcases commOr_eq_zero_or_one m with h0 | h1
    · exfalso; apply hm
      rw [commOr_eq_zero_iff] at h0
      funext i; cases i <;> [exact h0.1; exact h0.2]
    · exact h1
  have hsum0 : (∑ x : ∀ i : Bool, sys.State i,
      (if m = fun i ↦ d.commPresc t i c (x i) then
        (channelPMF 0 le_rfl zero_le_one x m none).toReal
      else 0) *
        ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
          (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [toReal_channelPMF_none]
    simp [hm1]
  rw [hsum0, zero_mul]

/-- In the noiseless model ($p_e = 0$), summing `probCommonAfter` at `appendCommonInfo c none m`
over all $m : \mathrm{Bool} \to \mathrm{CommAct}$ equals
`probNoiselessObsNone π γ * probCommonBefore ... c`. -/
lemma noiseless_sum_probCommonAfter_none_eq
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) :
    (∑ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c none m)) =
      sys.probNoiselessObsNone
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) *
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c := by
  rw [Finset.sum_eq_single (fun _ ↦ (0 : CommAct))]
  · rw [sys.probCommonAfter_appendCommonInfo_eq, probNoiselessObsNone_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm0 : commOr (fun _ : Bool ↦ (0 : CommAct)) ≠ 1 := by decide
    rw [toReal_channelPMF_none, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
    by_cases h0 : d.commPresc t false c (x false) = 0 <;>
      by_cases h1 : d.commPresc t true c (x true) = 0
    · have hall : (fun _ : Bool ↦ (0 : CommAct)) = fun i ↦ d.commPresc t i c (x i) := by
        funext i; cases i <;> [exact h0.symm; exact h1.symm]
      simp [h0, h1, hall]
    · have hne : (fun _ : Bool ↦ (0 : CommAct)) ≠ fun i ↦ d.commPresc t i c (x i) :=
        fun heq ↦ h1 (congr_fun heq true).symm
      simp [h0, h1, hne]
    · have hne : (fun _ : Bool ↦ (0 : CommAct)) ≠ fun i ↦ d.commPresc t i c (x i) :=
        fun heq ↦ h0 (congr_fun heq false).symm
      simp [h0, h1, hne]
    · have hne : (fun _ : Bool ↦ (0 : CommAct)) ≠ fun i ↦ d.commPresc t i c (x i) :=
        fun heq ↦ h0 (congr_fun heq false).symm
      simp [h0, h1, hne]
  · intro m _ hmne; exact sys.noiseless_probCommonAfter_none_of_ne_zero d t c hmne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- In the noiseless model ($p_e = 0$), summing `probCommonAfter` at
`appendCommonInfo c (some xObs) m` over all $m$ equals
`probNoiselessObsSome π γ xObs * probCommonBefore ... c`. -/
lemma noiseless_sum_probCommonAfter_some_eq
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i) :
    (∑ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c (some xObs) m)) =
      sys.probNoiselessObsSome
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) xObs *
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c := by
  classical
  simp_rw [sys.probCommonAfter_appendCommonInfo_eq]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (fun i ↦ d.commPresc t i c (xObs i))]
  · rw [Finset.sum_eq_single xObs]
    · rw [probNoiselessObsSome_def, toReal_channelPMF_some]; simp
    · intro x _ hxne
      have hxne' : xObs ≠ x := Ne.symm hxne
      rw [toReal_channelPMF_some]; simp [hxne']
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · intro m _ hmne
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : xObs = x
    · subst hx; simp [hmne]
    · rw [toReal_channelPMF_some]; simp [hx]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Conditional probability under `rolloutAfter` at $p_e = 0$ of observing $Z_t = \phi$ (`none`)
given any positive-probability pre-communication history $c \in C_t$ equals
`probNoiselessObsNone π γ`. -/
theorem noiseless_condProbObsNone_eq (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1)
    (hpos : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      (Nat.le_of_lt t.isLt) c) :
    (∑ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c none m)) /
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c =
      sys.probNoiselessObsNone
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) := by
  rw [sys.noiseless_sum_probCommonAfter_none_eq, mul_div_cancel_right₀ _ (ne_of_gt hpos)]

/-- Conditional probability under `rolloutAfter` at $p_e = 0$ of observing $Z_t = \mathrm{some}\,
x_{\mathrm{obs}}$ given any positive-probability pre-communication history $c \in C_t$ equals
`probNoiselessObsSome π γ xObs`. -/
theorem noiseless_condProbObsSome_eq (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i)
    (hpos : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
      (Nat.le_of_lt t.isLt) c) :
    (∑ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c (some xObs) m)) /
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c =
      sys.probNoiselessObsSome
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) xObs := by
  rw [sys.noiseless_sum_probCommonAfter_some_eq, mul_div_cancel_right₀ _ (ne_of_gt hpos)]

/-! ### Coordinator Dynamic Program for State-Dependent and Constant Communication Cost -/

/-- Post-communication control Bellman objective at stage $t$, belief pair $\pi^+$, control
prescription pair $\lambda$, and continuation value function $V_{\mathrm{next}}$. -/
noncomputable def ctrlBellmanObj (t : Fin T)
    (VNext : (∀ i : Bool, PMF (sys.State i)) → ℝ)
    (πPlus : ∀ i : Bool, PMF (sys.State i))
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
    sys.controlCost t x (fun i ↦ lam i (x i)) *
      ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
    VNext (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i))

/-- Pre-communication Bellman objective for state-dependent communication cost $\rho$, belief pair
$\pi$, communication prescription pair $\gamma$, and post-communication value function
$V_{\mathrm{after}}$. -/
noncomputable def commBellmanObj (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (VAfter : (∀ i : Bool, PMF (sys.State i)) → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  (∑ x : ∀ i : Bool, sys.State i,
    ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
      ((π false (x false)).toReal * (π true (x true)).toReal)) +
    sys.probNoiselessObsNone π γ * VAfter (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) +
    ∑ xObs : ∀ i : Bool, sys.State i,
      sys.probNoiselessObsSome π γ xObs * VAfter (fun i ↦ PMF.pure (xObs i))

/-- Auxiliary backward recursion for `stateDepDPValueBefore` indexed by remaining horizon
$r = T - k$. -/
noncomputable def stateDepDPValueAux (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    ∀ (r k : ℕ), k + r = T → (∀ i : Bool, PMF (sys.State i)) → ℝ
  | 0, _, _, _ => 0
  | r + 1, k, hkr, π =>
      let hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      let VNext := stateDepDPValueAux ρ r (k + 1) (by omega)
      let VAfter := fun πPlus ↦
        Finset.univ.inf' Finset.univ_nonempty (sys.ctrlBellmanObj t VNext πPlus)
      Finset.univ.inf' Finset.univ_nonempty (sys.commBellmanObj ρ VAfter π)

private lemma stateDepDPValueAux_eq_of_eq (ρ : (∀ i : Bool, sys.State i) → ℝ)
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (h₁ : k + r₁ = T) (h₂ : k + r₂ = T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.stateDepDPValueAux ρ r₁ k h₁ π = sys.stateDepDPValueAux ρ r₂ k h₂ π := by
  subst hr
  rfl

/-- Coordinator dynamic programming value function $V_{k+1}(\pi^1, \pi^2)$ before communication at
0-indexed step $k \le T$ for state-dependent communication cost $\rho$. -/
noncomputable def stateDepDPValueBefore (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (k : ℕ) (hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  sys.stateDepDPValueAux ρ (T - k) k (Nat.add_sub_of_le hk) π

/-- Coordinator dynamic programming value function $V_{(t+1)^+}(\pi^1, \pi^2)$ after communication
at stage $t \in \mathrm{Fin}\,T$ for state-dependent communication cost $\rho$. -/
noncomputable def stateDepDPValueAfter (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt) πPlus)

/-- Terminal condition $V_{T+1}(\pi^1, \pi^2) = 0$ for `stateDepDPValueBefore`. -/
@[simp, grind =]
theorem stateDepDPValueBefore_last (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.stateDepDPValueBefore ρ T le_rfl π = 0 := by
  unfold stateDepDPValueBefore
  rw [sys.stateDepDPValueAux_eq_of_eq ρ (Nat.sub_self T) (Nat.add_sub_of_le le_rfl)
    (Nat.add_zero T) π]
  rfl

/-- Exact post-communication Bellman equation for `stateDepDPValueAfter`. -/
theorem stateDepDPValueAfter_eq (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.stateDepDPValueAfter ρ t πPlus =
      Finset.univ.inf' Finset.univ_nonempty
        fun lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i ↦
          (∑ x : ∀ i : Bool, sys.State i,
            sys.controlCost t x (fun i ↦ lam i (x i)) *
              ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
            sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt
              (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) :=
  rfl

/-- Exact pre-communication Bellman equation for `stateDepDPValueBefore` at $k < T$. -/
theorem stateDepDPValueBefore_lt (ρ : (∀ i : Bool, sys.State i) → ℝ) {k : ℕ} (hk : k < T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.stateDepDPValueBefore ρ k (Nat.le_of_lt hk) π =
      Finset.univ.inf' Finset.univ_nonempty
        fun γ : ∀ i : Bool, CommPrescription sys.State i ↦
          (∑ x : ∀ i : Bool, sys.State i,
            ρ x * (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
              ((π false (x false)).toReal * (π true (x true)).toReal)) +
            sys.probNoiselessObsNone π γ *
              sys.stateDepDPValueAfter ρ ⟨k, hk⟩
                (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probNoiselessObsSome π γ xObs *
                sys.stateDepDPValueAfter ρ ⟨k, hk⟩ (fun i ↦ PMF.pure (xObs i)) := by
  unfold stateDepDPValueBefore
  rw [sys.stateDepDPValueAux_eq_of_eq ρ (r₂ := (T - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) π]
  dsimp only [stateDepDPValueAux, stateDepDPValueAfter]
  have hnext : sys.stateDepDPValueAux ρ (T - (k + 1)) (k + 1) (by omega) =
      sys.stateDepDPValueBefore ρ (k + 1) hk := by
    funext π'
    exact sys.stateDepDPValueAux_eq_of_eq ρ rfl _ _ π'
  rw [hnext]
  rfl

/-- Coordinator dynamic programming value function $V_{k+1}(\pi^1, \pi^2)$ before communication in
the noiseless model with constant communication cost $\rho \in \mathbb{R}$. -/
noncomputable def noiselessDPValueBefore (ρ : ℝ) (k : ℕ) (hk : k ≤ T)
    (π : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  sys.stateDepDPValueBefore (fun _ ↦ ρ) k hk π

/-- Unfolding formula for `noiselessDPValueBefore`. -/
lemma noiselessDPValueBefore_def (ρ : ℝ) (k : ℕ) (hk : k ≤ T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessDPValueBefore ρ k hk π = sys.stateDepDPValueBefore (fun _ ↦ ρ) k hk π :=
  rfl

/-- Coordinator dynamic programming value function $V_{(t+1)^+}(\pi^1, \pi^2)$ after communication
in the noiseless model with constant communication cost $\rho \in \mathbb{R}$. -/
noncomputable def noiselessDPValueAfter (ρ : ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) : ℝ :=
  sys.stateDepDPValueAfter (fun _ ↦ ρ) t πPlus

/-- Unfolding formula for `noiselessDPValueAfter`. -/
lemma noiselessDPValueAfter_def (ρ : ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessDPValueAfter ρ t πPlus = sys.stateDepDPValueAfter (fun _ ↦ ρ) t πPlus :=
  rfl

/-- Terminal condition $V_{T+1}(\pi^1, \pi^2) = 0$ for `noiselessDPValueBefore`. -/
@[simp, grind =]
theorem noiselessDPValueBefore_last (ρ : ℝ) (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessDPValueBefore ρ T le_rfl π = 0 :=
  sys.stateDepDPValueBefore_last (fun _ ↦ ρ) π

/-- Exact post-communication Bellman equation for `noiselessDPValueAfter` with constant
communication cost $\rho \in \mathbb{R}$. -/
theorem noiselessDPValueAfter_eq (ρ : ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessDPValueAfter ρ t πPlus =
      Finset.univ.inf' Finset.univ_nonempty
        fun lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i ↦
          (∑ x : ∀ i : Bool, sys.State i,
            sys.controlCost t x (fun i ↦ lam i (x i)) *
              ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
            sys.noiselessDPValueBefore ρ (t.1 + 1) t.isLt
              (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) :=
  rfl

/-- Exact pre-communication Bellman equation for `noiselessDPValueBefore` at $k < T$ with constant
communication cost $\rho \in \mathbb{R}$ factored outside the state sum. -/
theorem noiselessDPValueBefore_lt (ρ : ℝ) {k : ℕ} (hk : k < T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessDPValueBefore ρ k (Nat.le_of_lt hk) π =
      Finset.univ.inf' Finset.univ_nonempty
        fun γ : ∀ i : Bool, CommPrescription sys.State i ↦
          ρ * (∑ x : ∀ i : Bool, sys.State i,
            (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
              ((π false (x false)).toReal * (π true (x true)).toReal)) +
            sys.probNoiselessObsNone π γ *
              sys.noiselessDPValueAfter ρ ⟨k, hk⟩
                (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probNoiselessObsSome π γ xObs *
                sys.noiselessDPValueAfter ρ ⟨k, hk⟩ (fun i ↦ PMF.pure (xObs i)) := by
  rw [noiselessDPValueBefore, sys.stateDepDPValueBefore_lt (fun _ ↦ ρ) hk π]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum]
  simp only [noiselessDPValueAfter, mul_assoc]

/-! ### Bellman-Greedy Policy Synthesis and Global Optimality -/

/-- Bellman-minimizing post-communication control prescription pair at stage $t$ and belief pair
$\pi^+$. -/
noncomputable def optStateDepCtrlPolicy (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    ∀ i : Bool, CtrlPrescription sys.State sys.Action i :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ
      (sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt) πPlus)
      Finset.univ_nonempty

/-- `optStateDepCtrlPolicy` attains the post-communication Bellman minimum `stateDepDPValueAfter`.
-/
lemma ctrlBellmanObj_optStateDepCtrlPolicy (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) :
    sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt) πPlus
        (sys.optStateDepCtrlPolicy ρ t πPlus) =
      sys.stateDepDPValueAfter ρ t πPlus := by
  have hspec := (Classical.choose_spec <|
    Finset.exists_min_image Finset.univ
      (sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt) πPlus)
      Finset.univ_nonempty).2
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun lam hlam ↦ hspec lam hlam)
    (Finset.inf'_le _ (Finset.mem_univ _))

/-- Bellman-minimizing pre-communication prescription pair at stage $t$ and belief pair $\pi$. -/
noncomputable def optStateDepCommPolicy (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    ∀ i : Bool, CommPrescription sys.State i :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ
      (sys.commBellmanObj ρ (sys.stateDepDPValueAfter ρ t) π)
      Finset.univ_nonempty

/-- `optStateDepCommPolicy` attains the pre-communication Bellman minimum `stateDepDPValueBefore`.
-/
lemma commBellmanObj_optStateDepCommPolicy (ρ : (∀ i : Bool, sys.State i) → ℝ) (t : Fin T)
    (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.commBellmanObj ρ (sys.stateDepDPValueAfter ρ t) π
        (sys.optStateDepCommPolicy ρ t π) =
      sys.stateDepDPValueBefore ρ t.1 (Nat.le_of_lt t.isLt) π := by
  have hspec := (Classical.choose_spec <|
    Finset.exists_min_image Finset.univ
      (sys.commBellmanObj ρ (sys.stateDepDPValueAfter ρ t) π)
      Finset.univ_nonempty).2
  rw [sys.stateDepDPValueBefore_lt ρ t.isLt π]
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun γ hγ ↦ hspec γ hγ)
    (Finset.inf'_le _ (Finset.mem_univ _))

/-- Recursive pre-communication belief trajectory induced by Markovian belief-feedback prescription
policies `(commPol, ctrlPol)`. -/
noncomputable def policyBeliefBefore
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    ∀ (k : ℕ), k ≤ T → CommonInfoBefore sys.State k → ∀ i : Bool, PMF (sys.State i)
  | 0, _, _ => sys.initDist
  | k + 1, hk, c =>
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let πPrev := policyBeliefBefore commPol ctrlPol k (Nat.le_of_succ_le hk) cPrev
      let γ := commPol ⟨k, hk⟩ πPrev
      let πPlus : ∀ i : Bool, PMF (sys.State i) :=
        fun i ↦ sys.etaErasure i (πPrev i) (γ i) (c.1 (Fin.last k)) (c.2 (Fin.last k) i)
      let lam := ctrlPol ⟨k, hk⟩ πPlus
      fun i ↦ sys.betaUpdate i ⟨k, hk⟩ (πPlus i) (lam i)

/-- Post-communication belief pair induced by Markovian belief-feedback prescription policies
`(commPol, ctrlPol)`. -/
noncomputable def policyBeliefAfter
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    ∀ i : Bool, PMF (sys.State i) :=
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  let πPrev := sys.policyBeliefBefore commPol ctrlPol t.1 (Nat.le_of_lt t.isLt) cPrev
  let γ := commPol t πPrev
  fun i ↦ sys.etaErasure i (πPrev i) (γ i) (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i)

/-- Centralized coordinator strategy induced by Markovian belief-feedback prescription policies
`(commPol, ctrlPol)`. -/
noncomputable def coordStrategyOfBeliefPolicy
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    CoordinatorStrategy sys.State sys.Action T where
  commPresc t i c :=
    commPol t (sys.policyBeliefBefore commPol ctrlPol t.1 (Nat.le_of_lt t.isLt) c) i
  ctrlPresc t i cPlus :=
    ctrlPol t (sys.policyBeliefAfter commPol ctrlPol t cPlus) i

private lemma coordBeliefBefore_coordStrategyOfBeliefPolicy
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i) :
    ∀ (k : ℕ) (hk : k ≤ T) (c : CommonInfoBefore sys.State k),
      (fun i ↦ sys.coordBeliefBefore (sys.coordStrategyOfBeliefPolicy commPol ctrlPol) i k hk c) =
        sys.policyBeliefBefore commPol ctrlPol k hk c
  | 0, _, _ => rfl
  | k + 1, hk, c => by
      let d := sys.coordStrategyOfBeliefPolicy commPol ctrlPol
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      have ih := coordBeliefBefore_coordStrategyOfBeliefPolicy commPol ctrlPol
        k (Nat.le_of_succ_le hk) cPrev
      funext i
      rw [sys.coordBeliefBefore_succ d i ⟨k, hk⟩ c]
      have hafter : (fun j ↦ sys.coordBeliefAfter d j ⟨k, hk⟩ c) =
          sys.policyBeliefAfter commPol ctrlPol ⟨k, hk⟩ c := by
        funext j
        rw [sys.coordBeliefAfter_def]
        have hcomm : d.commPresc ⟨k, hk⟩ j cPrev =
            commPol ⟨k, hk⟩
              (sys.policyBeliefBefore commPol ctrlPol k (Nat.le_of_succ_le hk) cPrev) j := rfl
        rw [hcomm, congr_fun ih j]
        rfl
      have hctrl : d.ctrlPresc ⟨k, hk⟩ i c =
          ctrlPol ⟨k, hk⟩ (sys.policyBeliefAfter commPol ctrlPol ⟨k, hk⟩ c) i := rfl
      rw [hctrl, congr_fun hafter i]
      rfl

private lemma coordBeliefAfter_coordStrategyOfBeliefPolicy
    (commPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CommPrescription sys.State i)
    (ctrlPol : Fin T → (∀ i : Bool, PMF (sys.State i)) →
      ∀ i : Bool, CtrlPrescription sys.State sys.Action i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    (fun i ↦ sys.coordBeliefAfter (sys.coordStrategyOfBeliefPolicy commPol ctrlPol) i t cPlus) =
      sys.policyBeliefAfter commPol ctrlPol t cPlus := by
  let d := sys.coordStrategyOfBeliefPolicy commPol ctrlPol
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  have ih := sys.coordBeliefBefore_coordStrategyOfBeliefPolicy commPol ctrlPol
    t.1 (Nat.le_of_lt t.isLt) cPrev
  funext i
  rw [sys.coordBeliefAfter_def]
  have hcomm : d.commPresc t i cPrev =
      commPol t (sys.policyBeliefBefore commPol ctrlPol t.1 (Nat.le_of_lt t.isLt) cPrev) i := rfl
  rw [hcomm, congr_fun ih i]
  rfl

/-- Optimal centralized coordinator strategy for state-dependent communication cost $\rho$ in the
noiseless model ($p_e = 0$), obtained by evaluating Bellman-minimizing prescriptions on the
coordinator's recursive belief pair at each stage. -/
noncomputable def optStateDepCoordinatorStrategy
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    CoordinatorStrategy sys.State sys.Action T :=
  sys.coordStrategyOfBeliefPolicy (sys.optStateDepCommPolicy ρ) (sys.optStateDepCtrlPolicy ρ)

/-- `optStateDepCoordinatorStrategy` selects `optStateDepCommPolicy` evaluated at the recursive
belief `coordBeliefBefore` on every history $c$. -/
lemma optStateDepCoordinatorStrategy_commPresc (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (t : Fin T) (c : CommonInfoBefore sys.State t.1) :
    (fun i ↦ (sys.optStateDepCoordinatorStrategy ρ).commPresc t i c) =
      sys.optStateDepCommPolicy ρ t
        (fun i ↦ sys.coordBeliefBefore (sys.optStateDepCoordinatorStrategy ρ) i t.1
          (Nat.le_of_lt t.isLt) c) := by
  dsimp only [optStateDepCoordinatorStrategy]
  rw [sys.coordBeliefBefore_coordStrategyOfBeliefPolicy]
  rfl

/-- `optStateDepCoordinatorStrategy` selects `optStateDepCtrlPolicy` evaluated at the recursive
belief `coordBeliefAfter` on every post-communication history $c^+$. -/
lemma optStateDepCoordinatorStrategy_ctrlPresc (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    (fun i ↦ (sys.optStateDepCoordinatorStrategy ρ).ctrlPresc t i cPlus) =
      sys.optStateDepCtrlPolicy ρ t
        (fun i ↦ sys.coordBeliefAfter (sys.optStateDepCoordinatorStrategy ρ) i t cPlus) := by
  dsimp only [optStateDepCoordinatorStrategy]
  rw [sys.coordBeliefAfter_coordStrategyOfBeliefPolicy]
  rfl

/-- Optimal centralized coordinator strategy for constant communication cost $\rho \in \mathbb{R}$
in the noiseless model ($p_e = 0$). -/
noncomputable def optNoiselessCoordinatorStrategy (ρ : ℝ) :
    CoordinatorStrategy sys.State sys.Action T :=
  sys.optStateDepCoordinatorStrategy (fun _ ↦ ρ)

/-! ### Backward Induction Identity and Optimality Proofs -/

private lemma probCommonBefore_succ_eq_probCommonAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonBefore pe hpe0 hpe1 σ t.isLt cPlus =
      sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  classical
  rw [sys.probCommonBefore_eq_sum_traj, rolloutBefore_succ, sum_pmf_bind_toReal,
    sys.probCommonAfter_eq_sum_traj]
  refine Finset.sum_congr rfl fun τ _ ↦
    congr_arg ((sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal * ·) ?_
  rw [stepPlant_def, sum_pmf_map_toReal]
  by_cases hc : τ.2 = cPlus <;> simp [hc, PMF.sum_toReal_eq_one]

private lemma probCommonBefore_zero_sum_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (f : CommonInfoBefore sys.State 0 → ℝ) :
    (∑ c : CommonInfoBefore sys.State 0,
      sys.probCommonBefore pe hpe0 hpe1 σ (Nat.zero_le T) c * f c) =
      f (Fin.elim0, Fin.elim0) := by
  have huniq : ∀ c : CommonInfoBefore sys.State 0, c = (Fin.elim0, Fin.elim0) := fun c ↦
    Prod.ext (funext fun x ↦ Fin.elim0 x) (funext fun x ↦ Fin.elim0 x)
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
  · have hsum1 :
        sys.probCommonBefore pe hpe0 hpe1 σ (Nat.zero_le T) (Fin.elim0, Fin.elim0) = 1 := by
      have htot : (∑ τ : TrajBefore sys.State sys.Action 0,
          (sys.rolloutBefore pe hpe0 hpe1 σ 0 (Nat.zero_le T) τ).toReal) = 1 :=
        PMF.sum_toReal_eq_one _
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
        at htot
      · rw [probCommonBefore_def]
        simp_rw [probBefore_def]
        exact htot
      · intro c _ hne; exact absurd (huniq c) hne
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [hsum1, one_mul]
  · intro c _ hne; exact absurd (huniq c) hne
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma stageExpectedStateDepCost_coord_eq (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (d : CoordinatorStrategy sys.State sys.Action T)
    (t : Fin T) :
    sys.stageExpectedStateDepCost pe hpe0 hpe1 ρ d.toJointStrategy t =
      (∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          ∑ x : ∀ i : Bool, sys.State i,
            ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
              ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
      (∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus *
          ∑ x : ∀ i : Bool, sys.State i,
            sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
              ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                (sys.coordBeliefAfter d true t cPlus (x true)).toReal)) := by
  rw [stageExpectedStateDepCost_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [rolloutAfter_def, sum_pmf_bind_toReal]
    have hcomm : ∀ τ₀ : TrajBefore sys.State sys.Action t.1,
        (∑ τ : TrajAfter sys.State sys.Action t.1,
          (sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ τ).toReal *
            (ρ τ.currJointState * (if commOr τ.currCommAct = 1 then 1 else 0))) =
          ρ τ₀.currJointState *
            (if commOr (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) = 1 then 1 else 0) := by
      intro τ₀
      rw [stepCommCtrl_def, sum_pmf_map_toReal]
      let m₀ : Bool → CommAct := fun j ↦ (d.toJointStrategy j).comm t (τ₀.agentInfo j)
      let g : CommMsg sys.State → TrajAfter sys.State sys.Action t.1 := fun z ↦
        (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2
          ((d.toJointStrategy i).ctrl t (τ₀.1 i, appendCommonInfo τ₀.2 z m₀))),
          appendCommonInfo τ₀.2 z m₀)
      have hconst : ∀ z : CommMsg sys.State,
          ρ (g z).currJointState * (if commOr (g z).currCommAct = 1 then (1 : ℝ) else 0) =
            ρ τ₀.currJointState *
              (if commOr (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) = 1
                then 1 else 0) := by
        intro z
        have hm : (g z).currCommAct = fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i) := by
          funext i
          simp [g, m₀, TrajAfter.currCommAct_apply]
        rw [hm]
        rfl
      change (∑ z : CommMsg sys.State,
        (channelPMF pe hpe0 hpe1 τ₀.currJointState m₀ z).toReal *
          (ρ (g z).currJointState * (if commOr (g z).currCommAct = 1 then 1 else 0))) = _
      simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp_rw [hcomm]
    rw [sys.sum_trajBefore_currState_common pe hpe0 hpe1 d.toJointStrategy (Nat.le_of_lt t.isLt)
      (fun x c ↦ ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sys.probJointStateCommonBefore_eq_coordBelief_mul]
    ring
  · have hact : ∀ τ : TrajAfter sys.State sys.Action t.1,
        (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal *
          sys.controlCost t τ.currJointState τ.currJointAction =
        (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal *
          sys.controlCost t τ.currJointState
            (fun i ↦ d.ctrlPresc t i τ.2 (τ.currJointState i)) := by
      intro τ
      by_cases hzero : (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ).toReal = 0
      · rw [hzero, zero_mul, zero_mul]
      · have hsum_ne :
            (∑ τ₀ : TrajBefore sys.State sys.Action t.1,
              (sys.rolloutBefore pe hpe0 hpe1 d.toJointStrategy t.1 (Nat.le_of_lt t.isLt) τ₀ *
                sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ τ)) ≠ 0 := by
          intro hs0
          apply hzero
          rw [rolloutAfter_def, PMF.bind_apply, tsum_fintype, hs0, ENNReal.toReal_zero]
        obtain ⟨τ₀, _, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hstep_ne : sys.stepCommCtrl pe hpe0 hpe1 d.toJointStrategy t τ₀ τ ≠ 0 :=
          right_ne_zero_of_mul hterm_ne
        rw [stepCommCtrl_def, PMF.map_apply, tsum_fintype] at hstep_ne
        obtain ⟨z, _, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hstep_ne
        split_ifs at hz_ne with hτeq
        · subst hτeq
          let m₀ : Bool → CommAct := fun j ↦ (d.toJointStrategy j).comm t (τ₀.agentInfo j)
          let τ₁ : TrajAfter sys.State sys.Action t.1 :=
            (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2
              ((d.toJointStrategy i).ctrl t (τ₀.1 i, appendCommonInfo τ₀.2 z m₀))),
              appendCommonInfo τ₀.2 z m₀)
          have hu : τ₁.currJointAction =
              fun i ↦ d.ctrlPresc t i (appendCommonInfo τ₀.2 z m₀) (τ₀.currJointState i) := by
            funext i
            simp [τ₁, TrajAfter.currJointAction_apply, TrajBefore.currJointState_apply]
          change (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ₁).toReal *
              sys.controlCost t τ₁.currJointState τ₁.currJointAction =
            (sys.rolloutAfter pe hpe0 hpe1 d.toJointStrategy t τ₁).toReal *
              sys.controlCost t τ₁.currJointState
                (fun i ↦ d.ctrlPresc t i τ₁.2 (τ₁.currJointState i))
          rw [hu]
          rfl
        · exact absurd rfl hz_ne
    simp_rw [hact]
    rw [sys.sum_trajAfter_currState_common pe hpe0 hpe1 d.toJointStrategy t
      (fun x cPlus ↦ sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)))]
    refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sys.probJointStateCommonAfter_eq_coordBelief_mul]
    ring

private def commonInfoAfterEquiv (k : ℕ) :
    CommonInfoBefore sys.State k × CommMsg sys.State × (Bool → CommAct) ≃
      CommonInfoAfter sys.State k where
  toFun p := appendCommonInfo p.1 p.2.1 p.2.2
  invFun cPlus := ((Fin.init cPlus.1, Fin.init cPlus.2), cPlus.1 (Fin.last k), cPlus.2 (Fin.last k))
  left_inv p := by simp [appendCommonInfo_def]
  right_inv cPlus := by simp [appendCommonInfo_def]

private lemma sum_probCommonAfter_noiseless_value_eq
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (VAfter : (∀ i : Bool, PMF (sys.State i)) → ℝ) :
    (∑ cPlus : CommonInfoAfter sys.State t.1,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
        VAfter (fun i ↦ sys.coordBeliefAfter d i t cPlus)) =
      ∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (sys.probNoiselessObsNone
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
              (fun i ↦ d.commPresc t i c) *
            VAfter (fun i ↦ sys.etaNoiseless i
              (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
              (d.commPresc t i c) none) +
            ∑ xObs : ∀ i : Bool, sys.State i,
              sys.probNoiselessObsSome
                (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
                (fun i ↦ d.commPresc t i c) xObs *
              VAfter (fun i ↦ PMF.pure (xObs i))) := by
  rw [← (sys.commonInfoAfterEquiv t.1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ z : CommMsg sys.State, ∀ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c z m)) =
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (fun i ↦ sys.etaNoiseless i
          (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (d.commPresc t i c) z) := by
    intro z m
    by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c z m)
    · congr 2
      funext i
      have heta := sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t i (appendCommonInfo c z m) hpos
      simpa [appendCommonInfo_def] using heta
    · have hzero : sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
          (appendCommonInfo c z m) = 0 :=
        le_antisymm (not_lt.mp hpos) (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one _ t _)
      rw [hzero, zero_mul, zero_mul]
  change (∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c z m) *
        VAfter (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c z m))) = _
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Fintype.sum_option, sys.noiseless_sum_probCommonAfter_none_eq]
  simp_rw [sys.noiseless_sum_probCommonAfter_some_eq, etaNoiseless_some]
  have hfactor : ∀ xObs : ∀ i : Bool, sys.State i,
      (sys.probNoiselessObsSome
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs *
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c) *
        VAfter (fun i ↦ PMF.pure (xObs i)) =
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        (sys.probNoiselessObsSome
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs *
          VAfter (fun i ↦ PMF.pure (xObs i))) := fun _ ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  ring

private lemma noiseless_stage_step_decomp
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (d : CoordinatorStrategy sys.State sys.Action T)
    (t : Fin T) :
    sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy t +
      (∑ cNext : CommonInfoBefore sys.State (t.1 + 1),
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy t.isLt cNext *
          sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt
            (fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) t.isLt cNext)) =
    (∑ c : CommonInfoBefore sys.State t.1,
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        ∑ x : ∀ i : Bool, sys.State i,
          ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
            ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
              (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
    ∑ cPlus : CommonInfoAfter sys.State t.1,
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
        sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) := by
  rw [sys.stageExpectedStateDepCost_coord_eq 0 le_rfl zero_le_one ρ d t, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
  rw [sys.probCommonBefore_succ_eq_probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus,
    ← mul_add]
  rfl

private lemma weighted_stateDepDPValueBefore_le
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (d : CoordinatorStrategy sys.State sys.Action T) :
    ∀ (r k : ℕ) (hkr : k + r = T),
      (∑ c : CommonInfoBefore sys.State k,
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (by omega) c *
          sys.stateDepDPValueBefore ρ k (by omega)
            (fun i ↦ sys.coordBeliefBefore d i k (by omega) c)) ≤
        ∑ j : Fin r,
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy
            ⟨k + j.1, by omega⟩
  | 0, k, hkr => by
      have hkT : k = T := by omega
      subst hkT; simp
  | r + 1, k, hkr => by
      have hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      have ih := weighted_stateDepDPValueBefore_le ρ d r (k + 1) (by omega)
      have hfin : (∑ j : Fin (r + 1),
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy
            ⟨k + j.1, by omega⟩) =
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy t +
            ∑ j : Fin r,
              sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy
                ⟨k + 1 + j.1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          congr 1; ext; simp [Nat.add_assoc, Nat.add_comm 1 j.1]
      have h1 : (∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            sys.stateDepDPValueBefore ρ t.1 (Nat.le_of_lt t.isLt)
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)) ≤
          (∑ c : CommonInfoBefore sys.State t.1,
            sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              ∑ x : ∀ i : Bool, sys.State i,
                ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                  ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                    (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
              sys.stateDepDPValueAfter ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus) := by
        rw [sys.sum_probCommonAfter_noiseless_value_eq d t (sys.stateDepDPValueAfter ρ t),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_
          (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one _ (Nat.le_of_lt t.isLt) c)
        rw [sys.stateDepDPValueBefore_lt ρ t.isLt, ← add_assoc]
        exact Finset.inf'_le _ (Finset.mem_univ (fun i ↦ d.commPresc t i c))
      have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            sys.stateDepDPValueAfter ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus)) ≤
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
              sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt)
                (fun i ↦ sys.coordBeliefAfter d i t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) :=
        Finset.sum_le_sum fun cPlus _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le _ (Finset.mem_univ _))
          (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one _ t cPlus)
      have hstep := sys.noiseless_stage_step_decomp ρ d t
      rw [hfin]
      linarith

private lemma weighted_stateDepDPValueBefore_opt_eq
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    ∀ (r k : ℕ) (hkr : k + r = T),
      (∑ c : CommonInfoBefore sys.State k,
        sys.probCommonBefore 0 le_rfl zero_le_one
            (sys.optStateDepCoordinatorStrategy ρ).toJointStrategy (by omega) c *
          sys.stateDepDPValueBefore ρ k (by omega)
            (fun i ↦ sys.coordBeliefBefore (sys.optStateDepCoordinatorStrategy ρ) i k
              (by omega) c)) =
        ∑ j : Fin r,
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ
            (sys.optStateDepCoordinatorStrategy ρ).toJointStrategy ⟨k + j.1, by omega⟩
  | 0, k, hkr => by
      have hkT : k = T := by omega
      subst hkT; simp
  | r + 1, k, hkr => by
      have hk : k < T := by omega
      let t : Fin T := ⟨k, hk⟩
      let d := sys.optStateDepCoordinatorStrategy ρ
      have ih := weighted_stateDepDPValueBefore_opt_eq ρ r (k + 1) (by omega)
      have hfin : (∑ j : Fin (r + 1),
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy
            ⟨k + j.1, by omega⟩) =
          sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy t +
            ∑ j : Fin r,
              sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy
                ⟨k + 1 + j.1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          congr 1; ext; simp [Nat.add_assoc, Nat.add_comm 1 j.1]
      have h1 : (∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            sys.stateDepDPValueBefore ρ t.1 (Nat.le_of_lt t.isLt)
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)) =
          (∑ c : CommonInfoBefore sys.State t.1,
            sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
              ∑ x : ∀ i : Bool, sys.State i,
                ρ x * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then (1 : ℝ) else 0) *
                  ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                    (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) +
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
              sys.stateDepDPValueAfter ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus) := by
        rw [sys.sum_probCommonAfter_noiseless_value_eq d t (sys.stateDepDPValueAfter ρ t),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← mul_add]; congr 1
        have hopt := sys.commBellmanObj_optStateDepCommPolicy ρ t
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        rw [← sys.optStateDepCoordinatorStrategy_commPresc ρ t c] at hopt
        rw [← hopt, commBellmanObj, add_assoc]
      have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            sys.stateDepDPValueAfter ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus)) =
          ∑ cPlus : CommonInfoAfter sys.State t.1,
            sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
              sys.ctrlBellmanObj t (sys.stateDepDPValueBefore ρ (t.1 + 1) t.isLt)
                (fun i ↦ sys.coordBeliefAfter d i t cPlus) (fun i ↦ d.ctrlPresc t i cPlus) := by
        refine Finset.sum_congr rfl fun cPlus _ ↦ congr_arg _ ?_
        have hopt := sys.ctrlBellmanObj_optStateDepCtrlPolicy ρ t
          (fun i ↦ sys.coordBeliefAfter d i t cPlus)
        rw [← sys.optStateDepCoordinatorStrategy_ctrlPresc ρ t cPlus] at hopt
        exact hopt.symm
      have hstep := sys.noiseless_stage_step_decomp ρ d t
      change (∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            sys.stateDepDPValueBefore ρ t.1 (Nat.le_of_lt t.isLt)
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)) = _
      rw [hfin]
      linarith

/-- For every coordinator strategy $d$, the initial dynamic programming value
`stateDepDPValueBefore ρ 0 _ sys.initDist` lower-bounds `coordExpectedStateDepCost` in the
noiseless model ($p_e = 0$). -/
theorem stateDepDPValueBefore_le_coordExpectedStateDepCost
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.stateDepDPValueBefore ρ 0 (Nat.zero_le T) sys.initDist ≤
      sys.coordExpectedStateDepCost 0 le_rfl zero_le_one ρ d := by
  have h0 := sys.weighted_stateDepDPValueBefore_le ρ d T 0 (Nat.zero_add T)
  rw [sys.probCommonBefore_zero_sum_eq] at h0
  have hinit : (fun i ↦ sys.coordBeliefBefore d i 0 (Nat.zero_le T) (Fin.elim0, Fin.elim0)) =
      sys.initDist := rfl
  have hcost : (∑ j : Fin T,
      sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ d.toJointStrategy ⟨0 + j.1, by omega⟩) =
      sys.coordExpectedStateDepCost 0 le_rfl zero_le_one ρ d := by
    rw [coordExpectedStateDepCost_def, expectedStateDepTotalCost_def,
      ← CoordinatorStrategy.toJointStrategy_def]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext; simp
  rwa [hinit, hcost] at h0

/-- The Bellman-greedy coordinator strategy `optStateDepCoordinatorStrategy ρ` achieves expected
total cost equal to `stateDepDPValueBefore ρ 0 _ sys.initDist` in the noiseless model ($p_e = 0$).
-/
theorem coordExpectedStateDepCost_optStateDepCoordinatorStrategy_eq
    (ρ : (∀ i : Bool, sys.State i) → ℝ) :
    sys.coordExpectedStateDepCost 0 le_rfl zero_le_one ρ (sys.optStateDepCoordinatorStrategy ρ) =
      sys.stateDepDPValueBefore ρ 0 (Nat.zero_le T) sys.initDist := by
  have h0 := sys.weighted_stateDepDPValueBefore_opt_eq ρ T 0 (Nat.zero_add T)
  rw [sys.probCommonBefore_zero_sum_eq] at h0
  have hinit : (fun i ↦ sys.coordBeliefBefore (sys.optStateDepCoordinatorStrategy ρ) i 0
      (Nat.zero_le T) (Fin.elim0, Fin.elim0)) = sys.initDist := rfl
  have hcost : (∑ j : Fin T,
      sys.stageExpectedStateDepCost 0 le_rfl zero_le_one ρ
        (sys.optStateDepCoordinatorStrategy ρ).toJointStrategy ⟨0 + j.1, by omega⟩) =
      sys.coordExpectedStateDepCost 0 le_rfl zero_le_one ρ
        (sys.optStateDepCoordinatorStrategy ρ) := by
    rw [coordExpectedStateDepCost_def, expectedStateDepTotalCost_def,
      ← CoordinatorStrategy.toJointStrategy_def]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext; simp
  rw [hinit, hcost] at h0
  exact h0.symm

/-- Global optimality of `optStateDepCoordinatorStrategy ρ` over all full-history decentralized
`JointStrategy` profiles in the noiseless model ($p_e = 0$) with state-dependent communication cost
$\rho$. -/
theorem expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.expectedStateDepTotalCost 0 le_rfl zero_le_one ρ
        (sys.optStateDepCoordinatorStrategy ρ).toJointStrategy ≤
      sys.expectedStateDepTotalCost 0 le_rfl zero_le_one ρ σ := by
  rw [CoordinatorStrategy.toJointStrategy_def]
  refine (sys.coordExpectedStateDepCost_le_forall_jointStrategy_iff 0 le_rfl zero_le_one ρ
    (sys.optStateDepCoordinatorStrategy ρ)).mp (fun d ↦ ?_) σ
  rw [sys.coordExpectedStateDepCost_optStateDepCoordinatorStrategy_eq]
  exact sys.stateDepDPValueBefore_le_coordExpectedStateDepCost ρ d

/-- For every coordinator strategy $d$, `noiselessDPValueBefore ρ 0 _ sys.initDist` lower-bounds
`noiselessCoordExpectedCost ρ d`. -/
theorem noiselessDPValueBefore_le_noiselessCoordExpectedCost (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.noiselessDPValueBefore ρ 0 (Nat.zero_le T) sys.initDist ≤
      sys.noiselessCoordExpectedCost ρ d := by
  rw [noiselessDPValueBefore, noiselessCoordExpectedCost_def, noiselessExpectedTotalCost_def,
    expectedTotalCost_def, ← coordExpectedStateDepCost_def]
  exact sys.stateDepDPValueBefore_le_coordExpectedStateDepCost (fun _ ↦ ρ) d

/-- `optNoiselessCoordinatorStrategy ρ` achieves expected total cost equal to
`noiselessDPValueBefore ρ 0 _ sys.initDist`. -/
theorem noiselessCoordExpectedCost_optNoiselessCoordinatorStrategy_eq (ρ : ℝ) :
    sys.noiselessCoordExpectedCost ρ (sys.optNoiselessCoordinatorStrategy ρ) =
      sys.noiselessDPValueBefore ρ 0 (Nat.zero_le T) sys.initDist := by
  rw [noiselessDPValueBefore, optNoiselessCoordinatorStrategy, noiselessCoordExpectedCost_def,
    noiselessExpectedTotalCost_def, expectedTotalCost_def, ← coordExpectedStateDepCost_def]
  exact sys.coordExpectedStateDepCost_optStateDepCoordinatorStrategy_eq (fun _ ↦ ρ)

/-- Global optimality of `optNoiselessCoordinatorStrategy ρ` over all full-history decentralized
`JointStrategy` profiles in the noiseless model ($p_e = 0$) with constant communication cost
$\rho \in \mathbb{R}$. -/
theorem noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.noiselessExpectedTotalCost ρ (sys.optNoiselessCoordinatorStrategy ρ).toJointStrategy ≤
      sys.noiselessExpectedTotalCost ρ σ := by
  rw [noiselessExpectedTotalCost_def, expectedTotalCost_def, noiselessExpectedTotalCost_def,
    expectedTotalCost_def, optNoiselessCoordinatorStrategy]
  exact sys.expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le (fun _ ↦ ρ) σ

attribute [irreducible] stateDepDPValueAux

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
