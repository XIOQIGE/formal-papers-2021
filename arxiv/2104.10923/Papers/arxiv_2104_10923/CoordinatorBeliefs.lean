module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.ConditionalIndependence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coordinator Reformulation, Sequential Belief Updates, and Belief Factorization

This module formalizes the centralized coordinator reformulation, sequential belief updates, belief
factorization, and channel observation probabilities from Section 4 and Section 5
(`Coordinator.tex`, lines 1–240), Appendix C (`AN_AppC_v2.tex`), and Appendix D.3
(`AN_App_erasure.tex`, lines 278–354) of Sudhakara, Kartik, Jain, and Nayyar, "Optimal
communication and control strategies in a multi-agent MDP problem" (`arXiv:2104.10923v1`).

In the common-information approach, a fictitious coordinator observes only the common information
$C_t = (Z_{1:t-1}, M^{1,2}_{1:t-1})$ before communication and $C_{t^+} = (Z_{1:t}, M^{1,2}_{1:t})$
after communication, selecting communication prescriptions $\Gamma^i_t : \mathcal{X}^i \to \{0, 1\}$
and control prescriptions $\Lambda^i_t : \mathcal{X}^i \to \mathcal{U}^i$ for each agent $i$.
Coordinator strategies stand in canonical bijection with `SimplifiedJointStrategy`, preserving
expected cumulative cost for every erasure probability $p_e \in [0, 1]$ and state-dependent
communication cost $\rho$.

Conditioned on any positive-probability common-information realization, the coordinator's joint
posterior over $(X^1_t, X^2_t)$ factorizes into independent marginals $\Pi^1_t \otimes \Pi^2_t$
before communication and $\Pi^1_{t^+} \otimes \Pi^2_{t^+}$ after communication, which evolve
recursively via local Bayesian conditioning (`etaErasure` / `etaNoiseless`) and local Markov
pushforward (`betaUpdate`).

## Main declarations

- `Papers.arxiv_2104_10923.CommPrescription`, `Papers.arxiv_2104_10923.CtrlPrescription`,
  `Papers.arxiv_2104_10923.CoordinatorStrategy`: single-agent prescriptions and centralized
  coordinator strategies $(d^1_t, d^2_t, d^1_{t^+}, d^2_{t^+})_{t=1}^T$.
- `Papers.arxiv_2104_10923.coordinatorEquivSimplified`: canonical equivalence between
  `CoordinatorStrategy` and `SimplifiedJointStrategy`.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordExpectedStateDepCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordExpectedCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiselessCoordExpectedCost`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordExpectedStateDepCost_le_forall_iff`: coordinator
  expected costs and optimality equivalence with simplified agent strategies (extended to all
  full-history `JointStrategy` profiles in `CoordinatorDP.lean`).
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.etaErasure`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.etaNoiseless`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.betaUpdate`: post-communication Bayesian belief updates
  and post-control Markov transition belief update on `PMF (sys.State i)`.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordBeliefBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordBeliefAfter`: recursive coordinator belief
  trajectories along common information.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.condJointStateProbBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condAgentStateProbBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condJointStateProbAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condAgentStateProbAfter`: true conditional state
  posteriors given $C_t$ and $C_{t^+}$ under `rolloutBefore` and `rolloutAfter`.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.toReal_coordBeliefBefore_eq_condAgentStateProb`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.toReal_coordBeliefAfter_eq_condAgentStateProb`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condJointStateProbBefore_eq_prod_coordBelief`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condJointStateProbAfter_eq_prod_coordBelief`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.coordBeliefAfter_eq_etaNoiseless_of_pos`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiseless_condAgentStateProbAfter_eq_etaNoiseless`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.condAgentStateProbBefore_succ_eq_betaUpdate`: exact
  posterior identification, belief factorization, and sequential belief update theorems.

## Source correspondence

- `Coordinator.tex`:
  - Equations `` (line 11) and `` (line 16), and coordinator
    strategies (lines 18–23): `CommPrescription`, `CtrlPrescription`, `CoordinatorStrategy`.
  - Lemma 2 (``, lines 26–32): `coordinatorEquivSimplified`,
    `TwoAgentCommMDP.coordExpectedStateDepCost_le_forall_iff`,
    `TwoAgentCommMDP.coordExpectedCost_le_forall_iff`,
    `TwoAgentCommMDP.noiselessCoordExpectedCost_le_forall_iff` (full-history `JointStrategy`
    equivalences in `CoordinatorDP.lean`).
  - Coordinator belief definitions and factorizations (lines 41–56):
    `TwoAgentCommMDP.condJointStateProbBefore`, `TwoAgentCommMDP.condJointStateProbAfter`,
    `TwoAgentCommMDP.condJointStateProbBefore_eq_prod_coordBelief`,
    `TwoAgentCommMDP.condJointStateProbAfter_eq_prod_coordBelief`.
  - Lemma 3 (``, lines 57–67) and Appendix C (`AN_AppC_v2.tex`
    ``, ``–``):
    `TwoAgentCommMDP.etaNoiseless`, `TwoAgentCommMDP.betaUpdate`,
    `TwoAgentCommMDP.coordBeliefAfter_eq_etaNoiseless_of_pos`,
    `TwoAgentCommMDP.noiseless_condAgentStateProbAfter_eq_etaNoiseless`,
    `TwoAgentCommMDP.condAgentStateProbBefore_succ_eq_betaUpdate`.
  - Section 5 Lemma 4 (``, lines 178–188) and Appendix D.3 (`AN_App_erasure.tex`
    ``, ``–``, eq. (132) on lines
    320–326): `TwoAgentCommMDP.etaErasure`, `TwoAgentCommMDP.etaErasure_zero`,
    `TwoAgentCommMDP.toReal_coordBeliefAfter_eq_condAgentStateProb`.

## Formalization notes

In `arXiv:2104.10923v1`, Lemma 4 (`Coordinator.tex`, ``, line 181) and the
summary display in Appendix D.3 (`AN_App_erasure.tex`, line 329) write the erasure belief update as
$\Pi^i_{t^+} = \eta^{\mathrm{er}_i}_t(\Pi^i_t, \Gamma^i_t, Z^{\mathrm{er}}_t)$, omitting the
realized communication action $M^i_t$ from the arguments of $\eta^{\mathrm{er}_i}_t$. However,
because $C_{t^+} = (Z^{\mathrm{er}}_{1:t}, M^{1,2}_{1:t})$ includes $M^{1,2}_t$, the appendix proof
itself (`AN_App_erasure.tex`, Case II, line 304, and eq. (132), line 323) derives for
$Z^{\mathrm{er}}_t = \phi$ that
$\pi^i_{t^+}(x^i_t) = \mathbf{1}_{\{\gamma^i_t(x^i_t) = m^i_t\}} \pi^i_t(x^i_t) /
\sum_{\hat{x}^i_t} \mathbf{1}_{\{\gamma^i_t(\hat{x}^i_t) = m^i_t\}} \pi^i_t(\hat{x}^i_t)$,
which explicitly depends on $m^i_t \in \{0, 1\}$ whenever $p_e > 0$ (unlike the noiseless case
$p_e = 0$, where $Z_t = \phi$ forces $M^{1,2}_t = (0, 0)$). We formalize eq. (132) faithfully as
`TwoAgentCommMDP.etaErasure` taking `(πi, γi, z, mi)` (satisfying `etaErasure_zero :
etaErasure i πi γi z 0 = etaNoiseless i πi γi z`), while the noiseless specialization
`coordBeliefAfter_eq_etaNoiseless_of_pos` eliminates $M^i_t$ when $p_e = 0$.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

section Prescriptions

/-- Communication prescription $\Gamma^i_t : \mathcal{X}^i \to \{0, 1\}$ assigning a binary
communication decision to each local state of agent $i$. -/
abbrev CommPrescription (X : Bool → Type u) (i : Bool) : Type u := X i → CommAct

/-- Control prescription $\Lambda^i_t : \mathcal{X}^i \to \mathcal{U}^i$ assigning a local control
action to each local state of agent $i$. -/
abbrev CtrlPrescription (X U : Bool → Type u) (i : Bool) : Type u := X i → U i

/-- Centralized coordinator strategy $(d^1_t, d^2_t, d^1_{t^+}, d^2_{t^+})_{t=0}^{T-1}$ mapping
pre-communication common information $C_t$ to communication prescriptions $\Gamma^i_t$ and
post-communication common information $C_{t^+}$ to control prescriptions $\Lambda^i_t$. -/
@[ext]
structure CoordinatorStrategy (X U : Bool → Type u) (T : ℕ) : Type u where
  /-- Coordinator's communication prescription law
  $d^i_t : C_t \to (\mathcal{X}^i \to \{0, 1\})$. -/
  commPresc : ∀ (t : Fin T) (i : Bool), CommonInfoBefore X t.1 → CommPrescription X i
  /-- Coordinator's control prescription law
  $d^i_{t^+} : C_{t^+} \to (\mathcal{X}^i \to \mathcal{U}^i)$. -/
  ctrlPresc : ∀ (t : Fin T) (i : Bool), CommonInfoAfter X t.1 → CtrlPrescription X U i

/-- Canonical bijection between centralized coordinator strategies `CoordinatorStrategy X U T` and
joint simplified agent strategies `SimplifiedJointStrategy X U T`, obtained by currying/uncurrying
the local state $x^i_t$ and common information $c_t$ (resp. $c_{t^+}$). -/
def coordinatorEquivSimplified {X U : Bool → Type u} {T : ℕ} :
    CoordinatorStrategy X U T ≃ SimplifiedJointStrategy X U T where
  toFun d i :=
    { comm := fun t xi c ↦ d.commPresc t i c xi
      ctrl := fun t xi cPlus ↦ d.ctrlPresc t i cPlus xi }
  invFun s :=
    { commPresc := fun t i c xi ↦ (s i).comm t xi c
      ctrlPresc := fun t i cPlus xi ↦ (s i).ctrl t xi cPlus }
  left_inv _ := by ext t i c xi <;> rfl
  right_inv _ := by funext i; rfl

/-- Unfolding formula for `coordinatorEquivSimplified`. -/
lemma coordinatorEquivSimplified_def {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) :
    coordinatorEquivSimplified d = fun i ↦
      { comm := fun t xi c ↦ d.commPresc t i c xi
        ctrl := fun t xi cPlus ↦ d.ctrlPresc t i cPlus xi } := rfl

@[simp, grind =]
lemma coordinatorEquivSimplified_apply_comm {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) (i : Bool) (t : Fin T) (xi : X i) (c : CommonInfoBefore X t.1) :
    (coordinatorEquivSimplified d i).comm t xi c = d.commPresc t i c xi := rfl

@[simp, grind =]
lemma coordinatorEquivSimplified_apply_ctrl {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) (i : Bool) (t : Fin T) (xi : X i)
    (cPlus : CommonInfoAfter X t.1) :
    (coordinatorEquivSimplified d i).ctrl t xi cPlus = d.ctrlPresc t i cPlus xi := rfl

@[simp, grind =]
lemma coordinatorEquivSimplified_symm_apply_commPresc {X U : Bool → Type u} {T : ℕ}
    (s : SimplifiedJointStrategy X U T) (t : Fin T) (i : Bool)
    (c : CommonInfoBefore X t.1) (xi : X i) :
    (coordinatorEquivSimplified.symm s).commPresc t i c xi = (s i).comm t xi c := rfl

@[simp, grind =]
lemma coordinatorEquivSimplified_symm_apply_ctrlPresc {X U : Bool → Type u} {T : ℕ}
    (s : SimplifiedJointStrategy X U T) (t : Fin T) (i : Bool)
    (cPlus : CommonInfoAfter X t.1) (xi : X i) :
    (coordinatorEquivSimplified.symm s).ctrlPresc t i cPlus xi = (s i).ctrl t xi cPlus := rfl

/-- Induced full-history joint agent strategy associated with a coordinator strategy `d`. -/
def CoordinatorStrategy.toJointStrategy {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) : JointStrategy X U T :=
  (coordinatorEquivSimplified d).toJointStrategy

/-- Unfolding formula for `CoordinatorStrategy.toJointStrategy`. -/
lemma CoordinatorStrategy.toJointStrategy_def {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) :
    d.toJointStrategy = (coordinatorEquivSimplified d).toJointStrategy := rfl

@[simp, grind =]
lemma CoordinatorStrategy.toJointStrategy_comm {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) (i : Bool) (t : Fin T) (info : AgentInfoBefore X U i t.1) :
    (d.toJointStrategy i).comm t info = d.commPresc t i info.2 (info.1.1 (Fin.last t.1)) := rfl

@[simp, grind =]
lemma CoordinatorStrategy.toJointStrategy_ctrl {X U : Bool → Type u} {T : ℕ}
    (d : CoordinatorStrategy X U T) (i : Bool) (t : Fin T) (info : AgentInfoAfter X U i t.1) :
    (d.toJointStrategy i).ctrl t info = d.ctrlPresc t i info.2 (info.1.1 (Fin.last t.1)) := rfl

end Prescriptions

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Expected cumulative cost of a coordinator strategy `d` under erasure probability
$p_e \in [0, 1]$ and state-dependent communication cost $\rho$. -/
noncomputable def coordExpectedStateDepCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) : ℝ :=
  sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ (coordinatorEquivSimplified d).toJointStrategy

/-- Unfolding formula for `coordExpectedStateDepCost`. -/
lemma coordExpectedStateDepCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ d =
      sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
        (coordinatorEquivSimplified d).toJointStrategy := rfl

/-- Expected cumulative cost of a coordinator strategy `d` under erasure probability
$p_e \in [0, 1]$ and constant communication cost $\rho \in \mathbb{R}$. -/
noncomputable def coordExpectedCost (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) : ℝ :=
  sys.expectedTotalCost pe hpe0 hpe1 ρ (coordinatorEquivSimplified d).toJointStrategy

/-- Unfolding formula for `coordExpectedCost`. -/
lemma coordExpectedCost_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.coordExpectedCost pe hpe0 hpe1 ρ d =
      sys.expectedTotalCost pe hpe0 hpe1 ρ (coordinatorEquivSimplified d).toJointStrategy := rfl

/-- Noiseless ($p_e = 0$) expected cumulative cost of a coordinator strategy `d` with constant
communication cost $\rho \in \mathbb{R}$. -/
noncomputable def noiselessCoordExpectedCost (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) : ℝ :=
  sys.noiselessExpectedTotalCost ρ (coordinatorEquivSimplified d).toJointStrategy

/-- Unfolding formula for `noiselessCoordExpectedCost`. -/
lemma noiselessCoordExpectedCost_def (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.noiselessCoordExpectedCost ρ d =
      sys.noiselessExpectedTotalCost ρ (coordinatorEquivSimplified d).toJointStrategy := rfl

/-- Coordinator-to-simplified strategy optimality equivalence for general erasure probability
$p_e \in [0, 1]$ and state-dependent communication cost $\rho$: a coordinator strategy $d^*$
minimizes `coordExpectedStateDepCost` over all `CoordinatorStrategy` if and only if the induced
simplified strategy profile `coordinatorEquivSimplified d*` minimizes `expectedStateDepTotalCost`
over all `SimplifiedJointStrategy`. -/
theorem coordExpectedStateDepCost_le_forall_iff (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (ρ : (∀ i : Bool, sys.State i) → ℝ) (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ dStar ≤
          sys.coordExpectedStateDepCost pe hpe0 hpe1 ρ d) ↔
      (∀ s : SimplifiedJointStrategy sys.State sys.Action T,
        sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ
            (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.expectedStateDepTotalCost pe hpe0 hpe1 ρ s.toJointStrategy) := by
  simp only [coordExpectedStateDepCost_def]
  exact ⟨fun hd s ↦ by simpa using hd (coordinatorEquivSimplified.symm s),
    fun hs d ↦ hs (coordinatorEquivSimplified d)⟩

/-- Coordinator-to-simplified strategy optimality equivalence for constant communication cost
$\rho \in \mathbb{R}$ and erasure probability $p_e \in [0, 1]$. -/
theorem coordExpectedCost_le_forall_iff (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1) (ρ : ℝ)
    (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.coordExpectedCost pe hpe0 hpe1 ρ dStar ≤
          sys.coordExpectedCost pe hpe0 hpe1 ρ d) ↔
      (∀ s : SimplifiedJointStrategy sys.State sys.Action T,
        sys.expectedTotalCost pe hpe0 hpe1 ρ
            (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.expectedTotalCost pe hpe0 hpe1 ρ s.toJointStrategy) := by
  simp only [coordExpectedCost_def, expectedTotalCost_def]
  exact sys.coordExpectedStateDepCost_le_forall_iff pe hpe0 hpe1 (fun _ ↦ ρ) dStar

/-- Noiseless ($p_e = 0$) coordinator-to-simplified strategy optimality equivalence: $d^*$ is
optimal for the coordinator's expected total cost if and only if `coordinatorEquivSimplified d*`
is optimal among all simplified joint strategies. -/
theorem noiselessCoordExpectedCost_le_forall_iff (ρ : ℝ)
    (dStar : CoordinatorStrategy sys.State sys.Action T) :
    (∀ d : CoordinatorStrategy sys.State sys.Action T,
        sys.noiselessCoordExpectedCost ρ dStar ≤ sys.noiselessCoordExpectedCost ρ d) ↔
      (∀ s : SimplifiedJointStrategy sys.State sys.Action T,
        sys.noiselessExpectedTotalCost ρ
            (coordinatorEquivSimplified dStar).toJointStrategy ≤
          sys.noiselessExpectedTotalCost ρ s.toJointStrategy) := by
  simp only [noiselessCoordExpectedCost_def, noiselessExpectedTotalCost_def]
  exact sys.coordExpectedCost_le_forall_iff 0 le_rfl zero_le_one ρ dStar

/-! ### Bayesian and Markov Belief Updates -/

/-- Total prior probability mass assigned by belief $\pi^i$ to local states where prescription
$\gamma^i$ selects communication action $m^i$:
$\sum_{\hat{x}^i} \mathbf{1}_{\{\gamma^i(\hat{x}^i) = m^i\}} \pi^i(\hat{x}^i)$. -/
noncomputable def prescMatchMass (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct) : ℝ :=
  ∑ x : sys.State i, (if γi x = mi then (1 : ℝ) else 0) * (πi x).toReal

/-- Unfolding formula for `prescMatchMass`. -/
lemma prescMatchMass_def (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct) :
    sys.prescMatchMass i πi γi mi =
      ∑ x : sys.State i, (if γi x = mi then (1 : ℝ) else 0) * (πi x).toReal :=
  rfl

/-- `prescMatchMass` is always nonnegative. -/
lemma prescMatchMass_nonneg (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct) :
    0 ≤ sys.prescMatchMass i πi γi mi := by
  rw [prescMatchMass_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ ENNReal.toReal_nonneg
  split_ifs <;> norm_num

/-- Post-communication erasure belief update $\eta^{\mathrm{er}_i}$ for agent $i$:
- if $z = \mathrm{some}\,\tilde{x}$, collapses to the Dirac point mass `PMF.pure (xObs i)`;
- if $z = \mathrm{none}$ ($\phi$), performs Bayes conditioning of $\pi^i$ on the event
  $\{x^i \mid \gamma^i(x^i) = m^i\}$ when that event has positive prior mass
  `0 < sys.prescMatchMass i πi γi mi`, and returns the prior $\pi^i$ when that mass is $0$. -/
noncomputable def etaErasure (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (z : CommMsg sys.State) (mi : CommAct) : PMF (sys.State i) :=
  match z with
  | some xObs => PMF.pure (xObs i)
  | none =>
      if hpos : 0 < sys.prescMatchMass i πi γi mi then
        PMF.ofFintype
          (fun x ↦ ENNReal.ofReal
            (((if γi x = mi then (1 : ℝ) else 0) * (πi x).toReal) /
              sys.prescMatchMass i πi γi mi))
          (by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg
              (mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) (le_of_lt hpos))]
            rw [← Finset.sum_div, ← prescMatchMass_def, div_self (ne_of_gt hpos),
              ENNReal.ofReal_one])
      else
        πi

/-- Unfolding formula for `etaErasure` at `some xObs`. -/
@[simp, grind =]
lemma etaErasure_some (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (xObs : ∀ j : Bool, sys.State j) (mi : CommAct) :
    sys.etaErasure i πi γi (some xObs) mi = PMF.pure (xObs i) :=
  rfl

/-- Evaluating `(sys.etaErasure i πi γi (some xObs) mi xi).toReal`. -/
lemma toReal_etaErasure_some (i : Bool) [DecidableEq (sys.State i)] (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (xObs : ∀ j : Bool, sys.State j) (mi : CommAct)
    (xi : sys.State i) :
    (sys.etaErasure i πi γi (some xObs) mi xi).toReal = if xi = xObs i then 1 else 0 := by
  rw [etaErasure_some, PMF.pure_apply]
  split_ifs <;> simp

/-- Evaluating `(sys.etaErasure i πi γi none mi xi).toReal` when `0 < prescMatchMass`. -/
lemma toReal_etaErasure_none_of_pos (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct)
    (hpos : 0 < sys.prescMatchMass i πi γi mi) (xi : sys.State i) :
    (sys.etaErasure i πi γi none mi xi).toReal =
      ((if γi xi = mi then (1 : ℝ) else 0) * (πi xi).toReal) /
        sys.prescMatchMass i πi γi mi := by
  rw [etaErasure, dite_eq_left_of_eq_true (eq_true hpos), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) (le_of_lt hpos)

/-- Fallback evaluation of `etaErasure` at `none` when `prescMatchMass = 0`. -/
lemma etaErasure_none_of_eq_zero (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct)
    (hzero : sys.prescMatchMass i πi γi mi = 0) :
    sys.etaErasure i πi γi none mi = πi := by
  rw [etaErasure, dite_eq_right_of_eq_false (eq_false (by linarith))]

/-- Unnormalized Bayes identity for `etaErasure` at `none`: for **every** prior $\pi^i$,
prescription $\gamma^i$, and action $m^i$ (whether `prescMatchMass` is positive or zero!),
multiplying `(etaErasure i πi γi none mi xi).toReal` by `prescMatchMass i πi γi mi` equals
$\mathbf{1}_{\{\gamma^i(x^i) = m^i\}} \pi^i(x^i)$. -/
lemma toReal_etaErasure_none_mul_prescMatchMass (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct) (xi : sys.State i) :
    (sys.etaErasure i πi γi none mi xi).toReal * sys.prescMatchMass i πi γi mi =
      (if γi xi = mi then (1 : ℝ) else 0) * (πi xi).toReal := by
  by_cases hpos : 0 < sys.prescMatchMass i πi γi mi
  · rw [sys.toReal_etaErasure_none_of_pos i πi γi mi hpos xi,
      div_mul_cancel₀ _ (ne_of_gt hpos)]
  · have hzero : sys.prescMatchMass i πi γi mi = 0 :=
      le_antisymm (not_lt.mp hpos) (sys.prescMatchMass_nonneg i πi γi mi)
    have hnn : ∀ x : sys.State i, 0 ≤ (if γi x = mi then (1 : ℝ) else 0) * (πi x).toReal :=
      fun x ↦ mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    have hle : (if γi xi = mi then (1 : ℝ) else 0) * (πi xi).toReal ≤
        sys.prescMatchMass i πi γi mi := by
      rw [prescMatchMass_def]
      exact Finset.single_le_sum (fun x _ ↦ hnn x) (Finset.mem_univ xi)
    have hterm_zero :
        (if γi xi = mi then (1 : ℝ) else 0) * (πi xi).toReal = 0 :=
      le_antisymm (hle.trans_eq hzero) (hnn xi)
    rw [hzero, mul_zero, hterm_zero]

/-- Post-communication noiseless belief update $\eta^i$ for agent $i$:
- if $z = \mathrm{some}\,\tilde{x}$, collapses to `PMF.pure (xObs i)`;
- if $z = \mathrm{none}$ ($\phi$), conditions $\pi^i$ via Bayes' rule on
  $\{x^i \mid \gamma^i(x^i) = 0\}$ when that set has positive prior probability, and returns
  $\pi^i$ otherwise. -/
noncomputable def etaNoiseless (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (z : CommMsg sys.State) : PMF (sys.State i) :=
  match z with
  | some xObs => PMF.pure (xObs i)
  | none =>
      if hpos : 0 < sys.prescMatchMass i πi γi 0 then
        PMF.ofFintype
          (fun x ↦ ENNReal.ofReal
            (((if γi x = 0 then (1 : ℝ) else 0) * (πi x).toReal) /
              sys.prescMatchMass i πi γi 0))
          (by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg
              (mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) (le_of_lt hpos))]
            rw [← Finset.sum_div, ← prescMatchMass_def, div_self (ne_of_gt hpos),
              ENNReal.ofReal_one])
      else
        πi

/-- At $m^i = 0$, the erasure belief update `etaErasure` coincides identically with the noiseless
belief update `etaNoiseless`. -/
@[simp, grind =]
lemma etaErasure_zero (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (z : CommMsg sys.State) :
    sys.etaErasure i πi γi z 0 = sys.etaNoiseless i πi γi z := by
  cases z <;> rfl

/-- Unfolding `etaNoiseless` at `some xObs`. -/
@[simp, grind =]
lemma etaNoiseless_some (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (xObs : ∀ j : Bool, sys.State j) :
    sys.etaNoiseless i πi γi (some xObs) = PMF.pure (xObs i) :=
  rfl

/-- Evaluating `(sys.etaNoiseless i πi γi none xi).toReal` when the silent set
$\{x^i \mid \gamma^i(x^i) = 0\}$ has positive prior probability. -/
lemma toReal_etaNoiseless_none_of_pos (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct)
    (hpos : 0 < sys.prescMatchMass i πi γi 0) (xi : sys.State i) :
    (sys.etaNoiseless i πi γi none xi).toReal =
      ((if γi xi = 0 then (1 : ℝ) else 0) * (πi xi).toReal) /
        sys.prescMatchMass i πi γi 0 := by
  rw [← etaErasure_zero]
  exact sys.toReal_etaErasure_none_of_pos i πi γi 0 hpos xi

/-- Post-control plant transition belief update $\beta^i_t(\pi^i_{t^+}, \lambda^i_t)$ pushing
post-communication belief $\pi^i_{t^+}$ forward through agent $i$'s local transition kernel under
control prescription $\lambda^i_t$. -/
noncomputable def betaUpdate (i : Bool) (t : Fin T) (πiPlus : PMF (sys.State i))
    (lam : sys.State i → sys.Action i) : PMF (sys.State i) :=
  πiPlus.bind fun xi ↦ sys.localKernel i t xi (lam xi)

/-- Unfolding formula for `betaUpdate`. -/
lemma betaUpdate_def (i : Bool) (t : Fin T) (πiPlus : PMF (sys.State i))
    (lam : sys.State i → sys.Action i) :
    sys.betaUpdate i t πiPlus lam = πiPlus.bind fun xi ↦ sys.localKernel i t xi (lam xi) :=
  rfl

/-- Explicit real-valued law of total probability formula for `betaUpdate`:
$(\beta^i_t(\pi^i_{t^+}, \lambda^i)(x')) =
\sum_{x^i} \pi^i_{t^+}(x^i) P(X^i_{t+1} = x' \mid x^i, \lambda^i(x^i))$. -/
@[simp, grind =]
theorem toReal_betaUpdate (i : Bool) (t : Fin T) (πiPlus : PMF (sys.State i))
    (lam : sys.State i → sys.Action i) (xNext : sys.State i) :
    (sys.betaUpdate i t πiPlus lam xNext).toReal =
      ∑ xi : sys.State i,
        (πiPlus xi).toReal * (sys.localKernel i t xi (lam xi) xNext).toReal := by
  rw [betaUpdate_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum
      (fun xi _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]

/-! ### Recursive Coordinator Belief Trajectories -/

/-- Coordinator's recursive belief $\Pi^i_{k+1} \in \mathrm{PMF}(\mathcal{X}^i)$ on agent $i$'s
state before communication at 0-indexed step $k \le T$ along common information $c \in C_{k+1}$. -/
noncomputable def coordBeliefBefore (d : CoordinatorStrategy sys.State sys.Action T) (i : Bool) :
    ∀ (k : ℕ), k ≤ T → CommonInfoBefore sys.State k → PMF (sys.State i)
  | 0, _, _ => sys.initDist i
  | k + 1, hk, c =>
      let cPrev : CommonInfoBefore sys.State k := (Fin.init c.1, Fin.init c.2)
      let zk : CommMsg sys.State := c.1 (Fin.last k)
      let mk : Bool → CommAct := c.2 (Fin.last k)
      let πPrev := coordBeliefBefore d i k (Nat.le_of_succ_le hk) cPrev
      let πPlus := sys.etaErasure i πPrev (d.commPresc ⟨k, hk⟩ i cPrev) zk (mk i)
      sys.betaUpdate i ⟨k, hk⟩ πPlus (d.ctrlPresc ⟨k, hk⟩ i c)

/-- Coordinator's recursive belief $\Pi^i_{(t+1)^+} \in \mathrm{PMF}(\mathcal{X}^i)$ on agent $i$'s
state after communication at stage $t \in \mathrm{Fin}\,T$ along post-communication common
information $c^+ \in C_{(t+1)^+}$. -/
noncomputable def coordBeliefAfter (d : CoordinatorStrategy sys.State sys.Action T) (i : Bool)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) : PMF (sys.State i) :=
  let cPrev : CommonInfoBefore sys.State t.1 := (Fin.init cPlus.1, Fin.init cPlus.2)
  let zt : CommMsg sys.State := cPlus.1 (Fin.last t.1)
  let mt : Bool → CommAct := cPlus.2 (Fin.last t.1)
  sys.etaErasure i (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) cPrev)
    (d.commPresc t i cPrev) zt (mt i)

/-- At initial stage $k = 0$ (paper $t = 1$), `coordBeliefBefore` equals the prior `initDist i`. -/
@[simp, grind =]
lemma coordBeliefBefore_zero (d : CoordinatorStrategy sys.State sys.Action T) (i : Bool)
    (c : CommonInfoBefore sys.State 0) :
    sys.coordBeliefBefore d i 0 (Nat.zero_le T) c = sys.initDist i := rfl

/-- Unfolding formula for `coordBeliefAfter` in terms of `coordBeliefBefore` and `etaErasure`. -/
lemma coordBeliefAfter_def (d : CoordinatorStrategy sys.State sys.Action T) (i : Bool)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.coordBeliefAfter d i t cPlus =
      sys.etaErasure i
        (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) (Fin.init cPlus.1, Fin.init cPlus.2))
        (d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2))
        (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1) i) := rfl

/-- Sequential transition of `coordBeliefBefore` from step $t$ to step $t + 1$ via `betaUpdate`
applied to `coordBeliefAfter`. -/
@[simp, grind =]
lemma coordBeliefBefore_succ (d : CoordinatorStrategy sys.State sys.Action T) (i : Bool)
    (t : Fin T) (c : CommonInfoBefore sys.State (t.1 + 1)) :
    sys.coordBeliefBefore d i (t.1 + 1) t.isLt c =
      sys.betaUpdate i t (sys.coordBeliefAfter d i t c) (d.ctrlPresc t i c) := rfl

/-! ### Conditional State Distributions, Posterior Matching, and Belief Factorization -/

/-- Joint probability $P(X_{k+1} = x, C_{k+1} = c)$ before communication at step $k \le T$. -/
noncomputable def probJointStateCommonBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) : ℝ :=
  ((sys.rolloutBefore pe hpe0 hpe1 σ k hk).map (fun τ ↦ (τ.currJointState, τ.2)) (x, c)).toReal

/-- Unfolding formula for `probJointStateCommonBefore`. -/
lemma probJointStateCommonBefore_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c =
      ((sys.rolloutBefore pe hpe0 hpe1 σ k hk).map
        (fun τ ↦ (τ.currJointState, τ.2)) (x, c)).toReal := rfl

/-- Conditional joint state posterior $P(X_{k+1} = x \mid C_{k+1} = c)$ before communication. -/
noncomputable def condJointStateProbBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) : ℝ :=
  sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c /
    sys.probCommonBefore pe hpe0 hpe1 σ hk c

/-- Unfolding formula for `condJointStateProbBefore`. -/
lemma condJointStateProbBefore_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.condJointStateProbBefore pe hpe0 hpe1 σ hk x c =
      sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c /
        sys.probCommonBefore pe hpe0 hpe1 σ hk c := rfl

/-- Joint probability $P(X^i_{k+1} = x^i, C_{k+1} = c)$ for agent $i$ before communication. -/
noncomputable def probAgentStateCommonBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (xi : sys.State i) (c : CommonInfoBefore sys.State k) : ℝ :=
  ((sys.rolloutBefore pe hpe0 hpe1 σ k hk).map
    (fun τ ↦ (τ.currJointState i, τ.2)) (xi, c)).toReal

/-- Conditional single-agent state posterior $P(X^i_{k+1} = x^i \mid C_{k+1} = c)$ before
communication. -/
noncomputable def condAgentStateProbBefore (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (xi : sys.State i) (c : CommonInfoBefore sys.State k) : ℝ :=
  sys.probAgentStateCommonBefore pe hpe0 hpe1 σ hk i xi c /
    sys.probCommonBefore pe hpe0 hpe1 σ hk c

/-- Joint probability $P(X_{t+1} = x, C_{(t+1)^+} = c^+)$ after communication at stage $t$. -/
noncomputable def probJointStateCommonAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  ((sys.rolloutAfter pe hpe0 hpe1 σ t).map (fun τ ↦ (τ.currJointState, τ.2)) (x, cPlus)).toReal

/-- Unfolding formula for `probJointStateCommonAfter`. -/
lemma probJointStateCommonAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus =
      ((sys.rolloutAfter pe hpe0 hpe1 σ t).map
        (fun τ ↦ (τ.currJointState, τ.2)) (x, cPlus)).toReal := rfl

/-- Conditional joint state posterior $P(X_{t+1} = x \mid C_{(t+1)^+} = c^+)$ after
communication. -/
noncomputable def condJointStateProbAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus /
    sys.probCommonAfter pe hpe0 hpe1 σ t cPlus

/-- Unfolding formula for `condJointStateProbAfter`. -/
lemma condJointStateProbAfter_def (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.condJointStateProbAfter pe hpe0 hpe1 σ t x cPlus =
      sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus /
        sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := rfl

/-- Joint probability $P(X^i_{t+1} = x^i, C_{(t+1)^+} = c^+)$ for agent $i$ after
communication. -/
noncomputable def probAgentStateCommonAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  ((sys.rolloutAfter pe hpe0 hpe1 σ t).map
    (fun τ ↦ (τ.currJointState i, τ.2)) (xi, cPlus)).toReal

/-- Conditional single-agent state posterior $P(X^i_{t+1} = x^i \mid C_{(t+1)^+} = c^+)$ after
communication. -/
noncomputable def condAgentStateProbAfter (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  sys.probAgentStateCommonAfter pe hpe0 hpe1 σ t i xi cPlus /
    sys.probCommonAfter pe hpe0 hpe1 σ t cPlus

private lemma sum_boolPi_eq_prod {α : Bool → Type*} [∀ i, Fintype (α i)]
    (w0 : α false → ℝ) (w1 : α true → ℝ) :
    (∑ h : ∀ i : Bool, α i, w0 (h false) * w1 (h true)) =
      (∑ h0 : α false, w0 h0) * (∑ h1 : α true, w1 h1) := by
  let e : (∀ i : Bool, α i) ≃ α false × α true :=
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p i ↦ Bool.rec p.1 p.2 i
      left_inv := fun f ↦ by ext i; cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h0 _ ↦ ?_; rw [Finset.mul_sum]; rfl

private noncomputable def stateWeightBefore (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i) {k : ℕ} (hk : k ≤ T)
    (xi : sys.State i) (c : CommonInfoBefore sys.State k) : ℝ :=
  let _ := Classical.decEq (sys.State i)
  ∑ hi : LocalHistBefore sys.State sys.Action i k,
    if hi.1 (Fin.last k) = xi then sys.localWeightBefore i σi hk hi c else 0

private noncomputable def stateWeightAfter (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i) (t : Fin T)
    (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) : ℝ :=
  let _ := Classical.decEq (sys.State i)
  ∑ hi : LocalHistAfter sys.State sys.Action i t.1,
    if hi.1 (Fin.last t.1) = xi then sys.localWeightAfter i σi t hi cPlus else 0

private lemma sum_stateWeightBefore (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) :
    (∑ xi : sys.State i, sys.stateWeightBefore i σi hk xi c) =
      sys.sumLocalWeightBefore i σi hk c := by
  classical
  simp only [stateWeightBefore]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hi _ ↦ ?_; simp

private lemma sum_stateWeightAfter (i : Bool) (σi : AgentStrategy sys.State sys.Action T i)
    (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) :
    (∑ xi : sys.State i, sys.stateWeightAfter i σi t xi cPlus) =
      sys.sumLocalWeightAfter i σi t cPlus := by
  classical
  simp only [stateWeightAfter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hi _ ↦ ?_; simp

private lemma msgLocalMatch_none' {X : Bool → Type u} (i : Bool) (xi : X i) :
    msgLocalMatch i (none : CommMsg X) xi = 1 := rfl

private lemma msgLocalMatch_some_self {X : Bool → Type u} (i : Bool)
    (xObs : ∀ j : Bool, X j) :
    msgLocalMatch i (some xObs) (xObs i) = 1 := by
  classical
  change (let d := Classical.decEq (X i); @ite ℝ (xObs i = xObs i) (d _ _) 1 0) = 1
  simp

private lemma msgLocalMatch_some_ne {X : Bool → Type u} (i : Bool)
    (xObs : ∀ j : Bool, X j) {xi : X i} (hne : xi ≠ xObs i) :
    msgLocalMatch i (some xObs) xi = 0 := by
  classical
  change (let d := Classical.decEq (X i); @ite ℝ (xi = xObs i) (d _ _) 1 0) = 0
  simp [hne]

private lemma localWeightBefore_zero_eq (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i)
    (hi : LocalHistBefore sys.State sys.Action i 0) (c : CommonInfoBefore sys.State 0) :
    sys.localWeightBefore i σi (Nat.zero_le T) hi c = (sys.initDist i (hi.1 0)).toReal := rfl

private lemma localWeightBefore_snoc_eq (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i) (t : Fin T)
    (hiAfter : LocalHistAfter sys.State sys.Action i t.1) (xNext : sys.State i)
    (c : CommonInfoBefore sys.State (t.1 + 1)) :
    sys.localWeightBefore i σi t.isLt (Fin.snoc hiAfter.1 xNext, hiAfter.2) c =
      sys.localWeightAfter i σi t hiAfter c *
        (sys.localKernel i t (hiAfter.1 (Fin.last t.1))
          (hiAfter.2 (Fin.last t.1)) xNext).toReal := by
  let s : Fin (t.1 + 2) → sys.State i := Fin.snoc hiAfter.1 xNext
  change sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) (Fin.init s, Fin.init hiAfter.2)
      (Fin.init c.1, Fin.init c.2) *
      (if c.2 (Fin.last t.1) i = σi.comm t ((Fin.init s, Fin.init hiAfter.2),
        (Fin.init c.1, Fin.init c.2)) then 1 else 0) *
      msgLocalMatch i (c.1 (Fin.last t.1)) ((Fin.init s) (Fin.last t.1)) *
      (let d := Classical.decEq (sys.Action i);
        @ite ℝ (hiAfter.2 (Fin.last t.1) = σi.ctrl t ((Fin.init s, Fin.init hiAfter.2), c))
          (d _ _) 1 0) *
      (sys.localKernel i t ((Fin.init s) (Fin.last t.1))
        (hiAfter.2 (Fin.last t.1)) (s (Fin.last (t.1 + 1)))).toReal = _
  have hs0 : Fin.init s = hiAfter.1 := Fin.init_snoc _ _
  have hs1 : s (Fin.last (t.1 + 1)) = xNext := Fin.snoc_last _ _
  rw [hs0, hs1]; rfl

private lemma localWeightAfter_snoc_eq (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i) (t : Fin T)
    (hiPrev : LocalHistBefore sys.State sys.Action i t.1) (u : sys.Action i)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.localWeightAfter i σi t (hiPrev.1, Fin.snoc hiPrev.2 u) cPlus =
      let d := Classical.decEq (sys.Action i)
      sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) hiPrev
          (Fin.init cPlus.1, Fin.init cPlus.2) *
        (if cPlus.2 (Fin.last t.1) i =
            σi.comm t (hiPrev, (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
        msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hiPrev.1 (Fin.last t.1)) *
        @ite ℝ (u = σi.ctrl t (hiPrev, cPlus)) (d _ _) 1 0 := by
  let a : Fin (t.1 + 1) → sys.Action i := Fin.snoc hiPrev.2 u
  change sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) (hiPrev.1, Fin.init a)
      (Fin.init cPlus.1, Fin.init cPlus.2) *
      (if cPlus.2 (Fin.last t.1) i = σi.comm t ((hiPrev.1, Fin.init a),
        (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
      msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hiPrev.1 (Fin.last t.1)) *
      (let d := Classical.decEq (sys.Action i);
        @ite ℝ (a (Fin.last t.1) = σi.ctrl t ((hiPrev.1, Fin.init a), cPlus)) (d _ _) 1 0) = _
  have ha0 : Fin.init a = hiPrev.2 := Fin.init_snoc _ _
  have ha1 : a (Fin.last t.1) = u := Fin.snoc_last _ _
  rw [ha0, ha1]

private lemma localWeightAfter_ctrl_ne_zero (i : Bool)
    (σi : AgentStrategy sys.State sys.Action T i) (t : Fin T)
    (hi : LocalHistAfter sys.State sys.Action i t.1)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hctrl : hi.2 (Fin.last t.1) ≠ σi.ctrl t ((hi.1, Fin.init hi.2), cPlus)) :
    sys.localWeightAfter i σi t hi cPlus = 0 := by
  classical
  change sys.localWeightBefore i σi (Nat.le_of_lt t.isLt) (hi.1, Fin.init hi.2)
      (Fin.init cPlus.1, Fin.init cPlus.2) *
      (if cPlus.2 (Fin.last t.1) i = σi.comm t ((hi.1, Fin.init hi.2),
        (Fin.init cPlus.1, Fin.init cPlus.2)) then 1 else 0) *
      msgLocalMatch i (cPlus.1 (Fin.last t.1)) (hi.1 (Fin.last t.1)) *
      (let d := Classical.decEq (sys.Action i);
        @ite ℝ (hi.2 (Fin.last t.1) = σi.ctrl t ((hi.1, Fin.init hi.2), cPlus))
          (d _ _) 1 0) = 0
  simp [hctrl]

private lemma stateWeightAfter_step (d : CoordinatorStrategy sys.State sys.Action T)
    (i : Bool) (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1) (xi : sys.State i) :
    sys.stateWeightAfter i (d.toJointStrategy i) t xi cPlus =
      (if cPlus.2 (Fin.last t.1) i = d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi
        then (1 : ℝ) else 0) *
        msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
        sys.stateWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) xi
          (Fin.init cPlus.1, Fin.init cPlus.2) := by
  classical
  let e : LocalHistAfter sys.State sys.Action i t.1 ≃
      LocalHistBefore sys.State sys.Action i t.1 × sys.Action i :=
    { toFun := fun hi ↦ ((hi.1, Fin.init hi.2), hi.2 (Fin.last t.1))
      invFun := fun p ↦ (p.1.1, Fin.snoc p.1.2 p.2)
      left_inv := fun hi ↦ by ext j <;> [rfl; exact congr_fun (Fin.snoc_init_self hi.2) j]
      right_inv := fun p ↦ by simp }
  rw [stateWeightAfter, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hsum_u : ∀ hiPrev : LocalHistBefore sys.State sys.Action i t.1,
      (∑ u : sys.Action i,
        if (e.symm (hiPrev, u)).1 (Fin.last t.1) = xi then
          sys.localWeightAfter i (d.toJointStrategy i) t (e.symm (hiPrev, u)) cPlus
        else 0) =
        ((if cPlus.2 (Fin.last t.1) i =
              d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi then (1 : ℝ) else 0) *
            msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi) *
          (if hiPrev.1 (Fin.last t.1) = xi then
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) hiPrev
              (Fin.init cPlus.1, Fin.init cPlus.2) else 0) := by
    intro hiPrev
    have hterm : ∀ u : sys.Action i,
        (if (e.symm (hiPrev, u)).1 (Fin.last t.1) = xi then
            sys.localWeightAfter i (d.toJointStrategy i) t (e.symm (hiPrev, u)) cPlus
          else 0) =
          if u = d.ctrlPresc t i cPlus (hiPrev.1 (Fin.last t.1)) then
            (if cPlus.2 (Fin.last t.1) i =
                d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi then (1 : ℝ) else 0) *
              msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
              (if hiPrev.1 (Fin.last t.1) = xi then
                sys.localWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) hiPrev
                  (Fin.init cPlus.1, Fin.init cPlus.2) else 0)
          else 0 := by
      intro u
      change (if hiPrev.1 (Fin.last t.1) = xi then
          sys.localWeightAfter i (d.toJointStrategy i) t (hiPrev.1, Fin.snoc hiPrev.2 u) cPlus
        else 0) = _
      by_cases hxi : hiPrev.1 (Fin.last t.1) = xi
      · have hlwa :
            sys.localWeightAfter i (d.toJointStrategy i) t (hiPrev.1, Fin.snoc hiPrev.2 u) cPlus =
              sys.localWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) hiPrev
                  (Fin.init cPlus.1, Fin.init cPlus.2) *
                (if cPlus.2 (Fin.last t.1) i =
                    d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi then (1 : ℝ) else 0) *
                msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
                (if u = d.ctrlPresc t i cPlus (hiPrev.1 (Fin.last t.1)) then 1 else 0) := by
          rw [localWeightAfter_snoc_eq, CoordinatorStrategy.toJointStrategy_comm,
            CoordinatorStrategy.toJointStrategy_ctrl, hxi]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxi h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hxi h), hlwa]
        split_ifs with hu <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxi), mul_zero, ite_self]
    have hu : (∑ u : sys.Action i,
          if (e.symm (hiPrev, u)).1 (Fin.last t.1) = xi then
            sys.localWeightAfter i (d.toJointStrategy i) t (e.symm (hiPrev, u)) cPlus
          else 0) =
        ∑ u : sys.Action i,
          if u = d.ctrlPresc t i cPlus (hiPrev.1 (Fin.last t.1)) then
            (if cPlus.2 (Fin.last t.1) i =
                d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi then (1 : ℝ) else 0) *
              msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi *
              (if hiPrev.1 (Fin.last t.1) = xi then
                sys.localWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) hiPrev
                  (Fin.init cPlus.1, Fin.init cPlus.2) else 0)
          else 0 := Finset.sum_congr rfl fun u _ ↦ hterm u
    rw [hu, Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h)
  have hsum_hi : (∑ hiPrev : LocalHistBefore sys.State sys.Action i t.1, ∑ u : sys.Action i,
        if (e.symm (hiPrev, u)).1 (Fin.last t.1) = xi then
          sys.localWeightAfter i (d.toJointStrategy i) t (e.symm (hiPrev, u)) cPlus
        else 0) =
      ∑ hiPrev : LocalHistBefore sys.State sys.Action i t.1,
        ((if cPlus.2 (Fin.last t.1) i =
              d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) xi then (1 : ℝ) else 0) *
            msgLocalMatch i (cPlus.1 (Fin.last t.1)) xi) *
          (if hiPrev.1 (Fin.last t.1) = xi then
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) hiPrev
              (Fin.init cPlus.1, Fin.init cPlus.2) else 0) :=
    Finset.sum_congr rfl fun hiPrev _ ↦ hsum_u hiPrev
  rw [hsum_hi, ← Finset.mul_sum]
  rfl

private lemma sumLocalWeightAfter_eq_coord (d : CoordinatorStrategy sys.State sys.Action T)
    (i : Bool) (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1)
    (hbefore : ∀ xi : sys.State i,
      sys.stateWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) xi
        (Fin.init cPlus.1, Fin.init cPlus.2) =
      (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
          (Fin.init cPlus.1, Fin.init cPlus.2) xi).toReal *
        sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt)
          (Fin.init cPlus.1, Fin.init cPlus.2)) :
    sys.sumLocalWeightAfter i (d.toJointStrategy i) t cPlus =
      (match cPlus.1 (Fin.last t.1) with
        | none =>
            sys.prescMatchMass i
              (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
                (Fin.init cPlus.1, Fin.init cPlus.2))
              (d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2))
              (cPlus.2 (Fin.last t.1) i)
        | some xObs =>
            (if cPlus.2 (Fin.last t.1) i =
                d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) (xObs i) then 1 else 0) *
              (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
                (Fin.init cPlus.1, Fin.init cPlus.2) (xObs i)).toReal) *
        sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt)
          (Fin.init cPlus.1, Fin.init cPlus.2) := by
  classical
  rw [← sys.sum_stateWeightAfter i (d.toJointStrategy i) t cPlus]
  have hsum : (∑ x : sys.State i, sys.stateWeightAfter i (d.toJointStrategy i) t x cPlus) =
      ∑ x : sys.State i,
        ((if cPlus.2 (Fin.last t.1) i =
              d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) x then (1 : ℝ) else 0) *
          msgLocalMatch i (cPlus.1 (Fin.last t.1)) x *
          (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
            (Fin.init cPlus.1, Fin.init cPlus.2) x).toReal) *
          sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt)
            (Fin.init cPlus.1, Fin.init cPlus.2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sys.stateWeightAfter_step, hbefore x]
    ring
  rw [hsum, ← Finset.sum_mul]
  congr 1
  cases hz : cPlus.1 (Fin.last t.1) with
  | none =>
      rw [prescMatchMass_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [msgLocalMatch_none', mul_one]
      by_cases hgx :
          d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) x = cPlus.2 (Fin.last t.1) i
      · simp [hgx]
      · have hne : cPlus.2 (Fin.last t.1) i ≠
            d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2) x := fun h ↦ hgx h.symm
        simp [hgx, hne]
  | some xObs =>
      rw [Finset.sum_eq_single (xObs i)]
      · rw [msgLocalMatch_some_self, mul_one]
      · intro x _ hx
        rw [msgLocalMatch_some_ne i xObs hx, mul_zero, zero_mul]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma stateWeightAfter_eq_coord (d : CoordinatorStrategy sys.State sys.Action T)
    (i : Bool) (t : Fin T) (cPlus : CommonInfoAfter sys.State t.1)
    (hbefore : ∀ xi : sys.State i,
      sys.stateWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt) xi
        (Fin.init cPlus.1, Fin.init cPlus.2) =
      (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
          (Fin.init cPlus.1, Fin.init cPlus.2) xi).toReal *
        sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt)
          (Fin.init cPlus.1, Fin.init cPlus.2)) :
    ∀ xi : sys.State i,
      sys.stateWeightAfter i (d.toJointStrategy i) t xi cPlus =
        (sys.coordBeliefAfter d i t cPlus xi).toReal *
          sys.sumLocalWeightAfter i (d.toJointStrategy i) t cPlus := by
  classical
  intro xi
  rw [sys.stateWeightAfter_step, hbefore xi, sys.sumLocalWeightAfter_eq_coord d i t cPlus hbefore,
    coordBeliefAfter_def]
  cases hz : cPlus.1 (Fin.last t.1) with
  | none =>
      rw [msgLocalMatch_none', mul_one]
      let πPrev := sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt)
        (Fin.init cPlus.1, Fin.init cPlus.2)
      let γi := d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2)
      let mi := cPlus.2 (Fin.last t.1) i
      let W := sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt t.isLt)
        (Fin.init cPlus.1, Fin.init cPlus.2)
      change (if mi = γi xi then (1 : ℝ) else 0) * ((πPrev xi).toReal * W) =
        (sys.etaErasure i πPrev γi none mi xi).toReal * (sys.prescMatchMass i πPrev γi mi * W)
      have hmul :
          (sys.etaErasure i πPrev γi none mi xi).toReal * (sys.prescMatchMass i πPrev γi mi * W) =
            ((sys.etaErasure i πPrev γi none mi xi).toReal *
              sys.prescMatchMass i πPrev γi mi) * W := by ring
      rw [hmul, sys.toReal_etaErasure_none_mul_prescMatchMass i πPrev γi mi xi]
      by_cases hgx : γi xi = mi
      · simp [hgx]
      · have hne : mi ≠ γi xi := fun h ↦ hgx h.symm
        simp [hgx, hne]
  | some xObs =>
      rw [sys.toReal_etaErasure_some]
      by_cases hxi : xi = xObs i
      · subst hxi
        rw [msgLocalMatch_some_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, one_mul]
        ring
      · rw [msgLocalMatch_some_ne i xObs hxi, ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
        ring

private lemma stateWeightBefore_succ_eq_coord (d : CoordinatorStrategy sys.State sys.Action T)
    (i : Bool) (t : Fin T) (c : CommonInfoBefore sys.State (t.1 + 1))
    (hafter : ∀ xi : sys.State i,
      sys.stateWeightAfter i (d.toJointStrategy i) t xi c =
        (sys.coordBeliefAfter d i t c xi).toReal *
          sys.sumLocalWeightAfter i (d.toJointStrategy i) t c) :
    ∀ xNext : sys.State i,
      sys.stateWeightBefore i (d.toJointStrategy i) t.isLt xNext c =
        (sys.coordBeliefBefore d i (t.1 + 1) t.isLt c xNext).toReal *
          sys.sumLocalWeightBefore i (d.toJointStrategy i) t.isLt c := by
  classical
  let lam := d.ctrlPresc t i c
  let e : LocalHistBefore sys.State sys.Action i (t.1 + 1) ≃
      LocalHistAfter sys.State sys.Action i t.1 × sys.State i :=
    { toFun := fun hi ↦ ((Fin.init hi.1, hi.2), hi.1 (Fin.last (t.1 + 1)))
      invFun := fun p ↦ (Fin.snoc p.1.1 p.2, p.1.2)
      left_inv := fun hi ↦ by ext j <;> [exact congr_fun (Fin.snoc_init_self hi.1) j; rfl]
      right_inv := fun p ↦ by simp }
  have hstep : ∀ xNext : sys.State i,
      sys.stateWeightBefore i (d.toJointStrategy i) t.isLt xNext c =
        ∑ xi : sys.State i,
          sys.stateWeightAfter i (d.toJointStrategy i) t xi c *
            (sys.localKernel i t xi (lam xi) xNext).toReal := by
    intro xNext
    rw [stateWeightBefore, ← e.symm.sum_comp]
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    have hsum_single : ∀ hiAfter : LocalHistAfter sys.State sys.Action i t.1,
        (∑ y : sys.State i,
          if (Fin.snoc hiAfter.1 y : Fin (t.1 + 2) → sys.State i) (Fin.last (t.1 + 1)) = xNext
          then
            sys.localWeightBefore i (d.toJointStrategy i) t.isLt (Fin.snoc hiAfter.1 y, hiAfter.2) c
          else 0) =
          sys.localWeightAfter i (d.toJointStrategy i) t hiAfter c *
            (sys.localKernel i t (hiAfter.1 (Fin.last t.1))
              (lam (hiAfter.1 (Fin.last t.1))) xNext).toReal := by
      intro hiAfter
      have hterm : ∀ y : sys.State i,
          (if (Fin.snoc hiAfter.1 y : Fin (t.1 + 1 + 1) → sys.State i) (Fin.last (t.1 + 1)) = xNext
          then
            sys.localWeightBefore i (d.toJointStrategy i) t.isLt
              (Fin.snoc hiAfter.1 y, hiAfter.2) c
          else 0) =
            if y = xNext then
              sys.localWeightAfter i (d.toJointStrategy i) t hiAfter c *
                (sys.localKernel i t (hiAfter.1 (Fin.last t.1))
                  (hiAfter.2 (Fin.last t.1)) xNext).toReal
            else 0 := by
        intro y
        rw [Fin.snoc_last]
        by_cases hy : y = xNext
        · subst hy
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            localWeightBefore_snoc_eq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ xNext) h)]
      by_cases hctrl : hiAfter.2 (Fin.last t.1) = lam (hiAfter.1 (Fin.last t.1))
      · rw [hctrl]
      · have hzero := sys.localWeightAfter_ctrl_ne_zero i (d.toJointStrategy i) t hiAfter c hctrl
        rw [hzero, zero_mul, zero_mul]
    rw [← Fintype.sum_prod_type' (fun x x_1 ↦ ∑ y,
        if (Fin.snoc x y : Fin (t.1 + 1 + 1) → sys.State i) (Fin.last (t.1 + 1)) = xNext then
          sys.localWeightBefore i (d.toJointStrategy i) t.isLt (Fin.snoc x y, x_1) c else 0)]
    rw [Finset.sum_congr rfl fun hiAfter _ ↦ hsum_single hiAfter]
    have hgroup : ∀ xi : sys.State i,
        sys.stateWeightAfter i (d.toJointStrategy i) t xi c *
            (sys.localKernel i t xi (lam xi) xNext).toReal =
          ∑ hiAfter : LocalHistAfter sys.State sys.Action i t.1,
            if hiAfter.1 (Fin.last t.1) = xi then
              sys.localWeightAfter i (d.toJointStrategy i) t hiAfter c *
                (sys.localKernel i t (hiAfter.1 (Fin.last t.1))
                  (lam (hiAfter.1 (Fin.last t.1))) xNext).toReal
            else 0 := by
      intro xi; rw [stateWeightAfter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun hiAfter _ ↦ ?_
      split_ifs with hxi
      · rw [hxi]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun xi _ ↦ hgroup xi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hiAfter _ ↦ ?_
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
  have hsum_eq : sys.sumLocalWeightBefore i (d.toJointStrategy i) t.isLt c =
      sys.sumLocalWeightAfter i (d.toJointStrategy i) t c := by
    rw [← sys.sum_stateWeightBefore i (d.toJointStrategy i) t.isLt c,
      ← sys.sum_stateWeightAfter i (d.toJointStrategy i) t c]
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xi _ ↦ ?_
    rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  intro xNext; rw [hstep xNext, hsum_eq, coordBeliefBefore_succ, toReal_betaUpdate, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xi _ ↦ ?_; rw [hafter xi]; ring

private lemma stateWeightBefore_eq_coord (d : CoordinatorStrategy sys.State sys.Action T)
    (i : Bool) :
    ∀ {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k) (xi : sys.State i),
      sys.stateWeightBefore i (d.toJointStrategy i) hk xi c =
        (sys.coordBeliefBefore d i k hk c xi).toReal *
          sys.sumLocalWeightBefore i (d.toJointStrategy i) hk c
  | 0, _, c, xi => by
      classical
      let e : LocalHistBefore sys.State sys.Action i 0 ≃ sys.State i :=
        { toFun := fun hi ↦ hi.1 0
          invFun := fun x0 ↦ (fun _ ↦ x0, Fin.elim0)
          left_inv := fun hi ↦ by
            refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ Fin.elim0 j)
            fin_cases j
            rfl
          right_inv := fun _ ↦ rfl }
      have hsum1 : sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.zero_le T) c = 1 := by
        change (∑ hi : LocalHistBefore sys.State sys.Action i 0,
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.zero_le T) hi c) = 1
        rw [← e.symm.sum_comp]
        have hterm : ∀ x0 : sys.State i,
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.zero_le T) (e.symm x0) c =
              (sys.initDist i x0).toReal := fun x0 ↦ localWeightBefore_zero_eq _ _ _ _ _
        rw [Finset.sum_congr rfl fun x0 _ ↦ hterm x0, PMF.sum_toReal_eq_one]
      rw [hsum1, mul_one, coordBeliefBefore_zero, stateWeightBefore, ← e.symm.sum_comp,
        Finset.sum_eq_single xi]
      · change (if xi = xi then
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.zero_le T) (e.symm xi) c
          else 0) = (sys.initDist i xi).toReal
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), localWeightBefore_zero_eq]
        rfl
      · intro x0 _ hx0
        change (if x0 = xi then
            sys.localWeightBefore i (d.toJointStrategy i) (Nat.zero_le T) (e.symm x0) c
          else 0) = 0
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  | k + 1, hk, c, xi => by
      have ih : ∀ x0 : sys.State i,
          sys.stateWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt hk) x0
              (Fin.init c.1, Fin.init c.2) =
            (sys.coordBeliefBefore d i k (Nat.le_of_lt hk)
                (Fin.init c.1, Fin.init c.2) x0).toReal *
              sys.sumLocalWeightBefore i (d.toJointStrategy i) (Nat.le_of_lt hk)
                (Fin.init c.1, Fin.init c.2) :=
        fun x0 ↦ stateWeightBefore_eq_coord d i (Nat.le_of_lt hk) (Fin.init c.1, Fin.init c.2) x0
      exact sys.stateWeightBefore_succ_eq_coord d i ⟨k, hk⟩ c
        (sys.stateWeightAfter_eq_coord d i ⟨k, hk⟩ c ih) xi

private lemma probJointStateCommonBefore_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore pe hpe0 hpe1 σ hk x c =
      channelTraceWeight pe c *
        sys.stateWeightBefore false (σ false) hk (x false) c *
        sys.stateWeightBefore true (σ true) hk (x true) c := by
  classical
  rw [probJointStateCommonBefore, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · have hrew : ∀ h : ∀ i : Bool, LocalHistBefore sys.State sys.Action i k,
        (if (x, c) = (TrajBefore.currJointState (h, c), (h, c).2) then
          (sys.rolloutBefore pe hpe0 hpe1 σ k hk (h, c)) else 0).toReal =
          channelTraceWeight pe c *
            ((if (h false).1 (Fin.last k) = x false then
              sys.localWeightBefore false (σ false) hk (h false) c else 0) *
            (if (h true).1 (Fin.last k) = x true then
              sys.localWeightBefore true (σ true) hk (h true) c else 0)) := by
      intro h; by_cases heq : (x, c) = (TrajBefore.currJointState (h, c), (h, c).2)
      · have h0 : (h false).1 (Fin.last k) = x false := (congr_fun (Prod.mk.inj heq).1 false).symm
        have h1 : (h true).1 (Fin.last k) = x true := (congr_fun (Prod.mk.inj heq).1 true).symm
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd heq hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
        change sys.probBefore pe hpe0 hpe1 σ hk h c = _
        rw [sys.probBefore_eq_mul_weights]; ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp heq), ENNReal.toReal_zero]
        by_cases h0 : (h false).1 (Fin.last k) = x false
        · have h1 : (h true).1 (Fin.last k) ≠ x true := fun h1 ↦
            heq (Prod.ext (funext fun i ↦ Bool.rec h0.symm h1.symm i) rfl)
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), mul_zero, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun h _ ↦ by convert hrew h, ← Finset.mul_sum]
    have hprod := @sum_boolPi_eq_prod (fun j ↦ LocalHistBefore sys.State sys.Action j k) _
      (fun h0 ↦ let _ := Classical.decEq (sys.State false)
        if h0.1 (Fin.last k) = x false then sys.localWeightBefore false (σ false) hk h0 c else 0)
      (fun h1 ↦ let _ := Classical.decEq (sys.State true)
        if h1.1 (Fin.last k) = x true then sys.localWeightBefore true (σ true) hk h1 c else 0)
    have hmul : (∑ h : ∀ j : Bool, LocalHistBefore sys.State sys.Action j k,
          (if (h false).1 (Fin.last k) = x false then
            sys.localWeightBefore false (σ false) hk (h false) c else 0) *
          (if (h true).1 (Fin.last k) = x true then
            sys.localWeightBefore true (σ true) hk (h true) c else 0)) =
        sys.stateWeightBefore false (σ false) hk (x false) c *
          sys.stateWeightBefore true (σ true) hk (x true) c := by
      rw [hprod]; rfl
    rw [Finset.sum_congr rfl fun h _ ↦ by congr! 1, hmul, ← mul_assoc]
  · intro c' _ hc'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq
    · exact absurd (Prod.mk.inj heq).2.symm hc'
    · simp
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probAgentStateCommonBefore_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (xi : sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probAgentStateCommonBefore pe hpe0 hpe1 σ hk i xi c =
      channelTraceWeight pe c *
        sys.stateWeightBefore i (σ i) hk xi c *
        sys.sumLocalWeightBefore (!i) (σ (!i)) hk c := by
  classical
  rw [probAgentStateCommonBefore, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · have hrew : ∀ h : ∀ j : Bool, LocalHistBefore sys.State sys.Action j k,
        (if (xi, c) = (TrajBefore.currJointState (h, c) i, (h, c).2) then
          (sys.rolloutBefore pe hpe0 hpe1 σ k hk (h, c)) else 0).toReal =
          channelTraceWeight pe c *
            ((let _ := Classical.decEq (sys.State i)
              if (h i).1 (Fin.last k) = xi then
                sys.localWeightBefore i (σ i) hk (h i) c else 0) *
            sys.localWeightBefore (!i) (σ (!i)) hk (h (!i)) c) := by
      intro h; dsimp only; split_ifs with hp hxi hxi'
      · change sys.probBefore pe hpe0 hpe1 σ hk h c = _; rw [sys.probBefore_eq_mul_weights]
        cases i <;> [exact mul_assoc _ _ _;
          exact (mul_assoc _ _ _).trans (congr_arg _ (mul_comm _ _))]
      · exact absurd (Prod.mk.inj hp).1.symm hxi
      · exact absurd (Prod.ext hxi'.symm (rfl : c = c)) hp
      · simp
    rw [Finset.sum_congr rfl fun h _ ↦ by convert hrew h, ← Finset.mul_sum, mul_assoc]
    refine congr_arg (channelTraceWeight pe c * ·) ?_
    cases i
    · exact @sum_boolPi_eq_prod (fun j ↦ LocalHistBefore sys.State sys.Action j k) _
        (fun h0 ↦ let _ := Classical.decEq (sys.State false)
          if h0.1 (Fin.last k) = xi then sys.localWeightBefore false (σ false) hk h0 c else 0)
        (fun h1 ↦ sys.localWeightBefore true (σ true) hk h1 c)
    · change (∑ h : ∀ j : Bool, LocalHistBefore sys.State sys.Action j k,
          (let _ := Classical.decEq (sys.State true)
            if (h true).1 (Fin.last k) = xi then
              sys.localWeightBefore true (σ true) hk (h true) c else 0) *
          sys.localWeightBefore false (σ false) hk (h false) c) =
        sys.stateWeightBefore true (σ true) hk xi c *
          sys.sumLocalWeightBefore false (σ false) hk c
      rw [Finset.sum_congr rfl fun h _ ↦ mul_comm _ _,
        @sum_boolPi_eq_prod (fun j ↦ LocalHistBefore sys.State sys.Action j k) _
          (fun h0 ↦ sys.localWeightBefore false (σ false) hk h0 c)
          (fun h1 ↦ let _ := Classical.decEq (sys.State true)
            if h1.1 (Fin.last k) = xi then sys.localWeightBefore true (σ true) hk h1 c else 0),
        mul_comm]; rfl
  · intro c' _ hc'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq
    · exact absurd (Prod.mk.inj heq).2.symm hc'
    · simp
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probJointStateCommonAfter_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probJointStateCommonAfter pe hpe0 hpe1 σ t x cPlus =
      channelTraceWeight pe cPlus *
        sys.stateWeightAfter false (σ false) t (x false) cPlus *
        sys.stateWeightAfter true (σ true) t (x true) cPlus := by
  classical
  rw [probJointStateCommonAfter, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
  · have hrew : ∀ h : ∀ i : Bool, LocalHistAfter sys.State sys.Action i t.1,
        (if (x, cPlus) = (TrajAfter.currJointState (h, cPlus), (h, cPlus).2) then
          (sys.rolloutAfter pe hpe0 hpe1 σ t (h, cPlus)) else 0).toReal =
          channelTraceWeight pe cPlus *
            ((if (h false).1 (Fin.last t.1) = x false then
              sys.localWeightAfter false (σ false) t (h false) cPlus else 0) *
            (if (h true).1 (Fin.last t.1) = x true then
              sys.localWeightAfter true (σ true) t (h true) cPlus else 0)) := by
      intro h; by_cases heq : (x, cPlus) = (TrajAfter.currJointState (h, cPlus), (h, cPlus).2)
      · have h0 : (h false).1 (Fin.last t.1) = x false := (congr_fun (Prod.mk.inj heq).1 false).symm
        have h1 : (h true).1 (Fin.last t.1) = x true := (congr_fun (Prod.mk.inj heq).1 true).symm
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd heq hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
        change sys.probAfter pe hpe0 hpe1 σ t h cPlus = _
        rw [sys.probAfter_eq_mul_weights]; ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp heq), ENNReal.toReal_zero]
        by_cases h0 : (h false).1 (Fin.last t.1) = x false
        · have h1 : (h true).1 (Fin.last t.1) ≠ x true := fun h1 ↦
            heq (Prod.ext (funext fun i ↦ Bool.rec h0.symm h1.symm i) rfl)
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), mul_zero, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun h _ ↦ by convert hrew h, ← Finset.mul_sum]
    have hprod := @sum_boolPi_eq_prod (fun j ↦ LocalHistAfter sys.State sys.Action j t.1) _
      (fun h0 ↦ let _ := Classical.decEq (sys.State false)
        if h0.1 (Fin.last t.1) = x false then
          sys.localWeightAfter false (σ false) t h0 cPlus else 0)
      (fun h1 ↦ let _ := Classical.decEq (sys.State true)
        if h1.1 (Fin.last t.1) = x true then
          sys.localWeightAfter true (σ true) t h1 cPlus else 0)
    have hmul : (∑ h : ∀ j : Bool, LocalHistAfter sys.State sys.Action j t.1,
          (if (h false).1 (Fin.last t.1) = x false then
            sys.localWeightAfter false (σ false) t (h false) cPlus else 0) *
          (if (h true).1 (Fin.last t.1) = x true then
            sys.localWeightAfter true (σ true) t (h true) cPlus else 0)) =
        sys.stateWeightAfter false (σ false) t (x false) cPlus *
          sys.stateWeightAfter true (σ true) t (x true) cPlus := by
      rw [hprod]; rfl
    rw [Finset.sum_congr rfl fun h _ ↦ by congr! 1, hmul, ← mul_assoc]
  · intro c' _ hc'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq
    · exact absurd (Prod.mk.inj heq).2.symm hc'
    · simp
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probAgentStateCommonAfter_eq_mul_weights (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probAgentStateCommonAfter pe hpe0 hpe1 σ t i xi cPlus =
      channelTraceWeight pe cPlus *
        sys.stateWeightAfter i (σ i) t xi cPlus *
        sys.sumLocalWeightAfter (!i) (σ (!i)) t cPlus := by
  classical
  rw [probAgentStateCommonAfter, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun τ _ ↦ by split_ifs; exacts [PMF.apply_ne_top _ _, by simp]),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single cPlus]
  · have hrew : ∀ h : ∀ j : Bool, LocalHistAfter sys.State sys.Action j t.1,
        (if (xi, cPlus) = (TrajAfter.currJointState (h, cPlus) i, (h, cPlus).2) then
          (sys.rolloutAfter pe hpe0 hpe1 σ t (h, cPlus)) else 0).toReal =
          channelTraceWeight pe cPlus *
            ((let _ := Classical.decEq (sys.State i)
              if (h i).1 (Fin.last t.1) = xi then
                sys.localWeightAfter i (σ i) t (h i) cPlus else 0) *
            sys.localWeightAfter (!i) (σ (!i)) t (h (!i)) cPlus) := by
      intro h; dsimp only; split_ifs with hp hxi hxi'
      · change sys.probAfter pe hpe0 hpe1 σ t h cPlus = _; rw [sys.probAfter_eq_mul_weights]
        cases i <;> [exact mul_assoc _ _ _;
          exact (mul_assoc _ _ _).trans (congr_arg _ (mul_comm _ _))]
      · exact absurd (Prod.mk.inj hp).1.symm hxi
      · exact absurd (Prod.ext hxi'.symm (rfl : cPlus = cPlus)) hp
      · simp
    rw [Finset.sum_congr rfl fun h _ ↦ by convert hrew h, ← Finset.mul_sum, mul_assoc]
    refine congr_arg (channelTraceWeight pe cPlus * ·) ?_
    cases i
    · exact @sum_boolPi_eq_prod (fun j ↦ LocalHistAfter sys.State sys.Action j t.1) _
        (fun h0 ↦ let _ := Classical.decEq (sys.State false)
          if h0.1 (Fin.last t.1) = xi then sys.localWeightAfter false (σ false) t h0 cPlus else 0)
        (fun h1 ↦ sys.localWeightAfter true (σ true) t h1 cPlus)
    · change (∑ h : ∀ j : Bool, LocalHistAfter sys.State sys.Action j t.1,
          (let _ := Classical.decEq (sys.State true)
            if (h true).1 (Fin.last t.1) = xi then
              sys.localWeightAfter true (σ true) t (h true) cPlus else 0) *
          sys.localWeightAfter false (σ false) t (h false) cPlus) =
        sys.stateWeightAfter true (σ true) t xi cPlus *
          sys.sumLocalWeightAfter false (σ false) t cPlus
      rw [Finset.sum_congr rfl fun h _ ↦ mul_comm _ _,
        @sum_boolPi_eq_prod (fun j ↦ LocalHistAfter sys.State sys.Action j t.1) _
          (fun h0 ↦ sys.localWeightAfter false (σ false) t h0 cPlus)
          (fun h1 ↦ let _ := Classical.decEq (sys.State true)
            if h1.1 (Fin.last t.1) = xi then sys.localWeightAfter true (σ true) t h1 cPlus else 0),
        mul_comm]; rfl
  · intro c' _ hc'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq
    · exact absurd (Prod.mk.inj heq).2.symm hc'
    · simp
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- **Exact Posterior Identification Before Communication**: for every erasure probability
$p_e \in [0, 1]$, coordinator strategy $d$, stage $k \le T$, agent $i$, local state $x^i$, and
positive-probability common information $c \in C_{k+1}$, the recursive coordinator belief
`(coordBeliefBefore d i k hk c xi).toReal` equals the true conditional posterior
$P(X^i_{k+1} = x^i \mid C_{k+1} = c)$ under `rolloutBefore`. -/
theorem toReal_coordBeliefBefore_eq_condAgentStateProb (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (i : Bool) (xi : sys.State i) (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c) :
    (sys.coordBeliefBefore d i k hk c xi).toReal =
      sys.condAgentStateProbBefore pe hpe0 hpe1 d.toJointStrategy hk i xi c := by
  have hne : sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonBefore_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightBefore false (d.toJointStrategy false) hk c ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightBefore true (d.toJointStrategy true) hk c ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  rw [condAgentStateProbBefore, sys.probAgentStateCommonBefore_eq_mul_weights,
    sys.probCommonBefore_eq_mul_sums, sys.stateWeightBefore_eq_coord d i hk c xi]
  cases i
  · change _ = (channelTraceWeight pe c * ((sys.coordBeliefBefore d false k hk c xi).toReal *
        sys.sumLocalWeightBefore false (d.toJointStrategy false) hk c) *
        sys.sumLocalWeightBefore true (d.toJointStrategy true) hk c) / _
    field_simp [h0ne, hfne, htne]
  · change _ = (channelTraceWeight pe c * ((sys.coordBeliefBefore d true k hk c xi).toReal *
        sys.sumLocalWeightBefore true (d.toJointStrategy true) hk c) *
        sys.sumLocalWeightBefore false (d.toJointStrategy false) hk c) / _
    field_simp [h0ne, hfne, htne]

/-- **Exact Posterior Identification After Communication**: for every erasure probability
$p_e \in [0, 1]$, coordinator strategy $d$, stage $t \in \mathrm{Fin}\,T$, agent $i$, local state
$x^i$, and positive-probability post-communication common information $c^+ \in C_{(t+1)^+}$, the
recursive coordinator belief `(coordBeliefAfter d i t cPlus xi).toReal` equals the true conditional
posterior $P(X^i_{t+1} = x^i \mid C_{(t+1)^+} = c^+)$ under `rolloutAfter`. -/
theorem toReal_coordBeliefAfter_eq_condAgentStateProb (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus) :
    (sys.coordBeliefAfter d i t cPlus xi).toReal =
      sys.condAgentStateProbAfter pe hpe0 hpe1 d.toJointStrategy t i xi cPlus := by
  have hne : sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonAfter_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightAfter false (d.toJointStrategy false) t cPlus ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightAfter true (d.toJointStrategy true) t cPlus ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have hafter := sys.stateWeightAfter_eq_coord d i t cPlus
    (fun x0 ↦ sys.stateWeightBefore_eq_coord d i (Nat.le_of_lt t.isLt)
      (Fin.init cPlus.1, Fin.init cPlus.2) x0)
  rw [condAgentStateProbAfter, sys.probAgentStateCommonAfter_eq_mul_weights,
    sys.probCommonAfter_eq_mul_sums, hafter xi]
  cases i
  · change _ = (channelTraceWeight pe cPlus * ((sys.coordBeliefAfter d false t cPlus xi).toReal *
        sys.sumLocalWeightAfter false (d.toJointStrategy false) t cPlus) *
        sys.sumLocalWeightAfter true (d.toJointStrategy true) t cPlus) / _
    field_simp [h0ne, hfne, htne]
  · change _ = (channelTraceWeight pe cPlus * ((sys.coordBeliefAfter d true t cPlus xi).toReal *
        sys.sumLocalWeightAfter true (d.toJointStrategy true) t cPlus) *
        sys.sumLocalWeightAfter false (d.toJointStrategy false) t cPlus) / _
    field_simp [h0ne, hfne, htne]

/-- Conditioned on any positive-probability common information $c \in C_{k+1}$, the joint
conditional state distribution $P(X_{k+1} = x \mid C_{k+1} = c)$ factors as the product of the two
agents' recursive coordinator beliefs $\prod_{i \in \{1, 2\}} \Pi^i_{k+1}(x^i)$. -/
theorem condJointStateProbBefore_eq_prod_coordBelief (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c) :
    sys.condJointStateProbBefore pe hpe0 hpe1 d.toJointStrategy hk x c =
      ∏ i : Bool, (sys.coordBeliefBefore d i k hk c (x i)).toReal := by
  have hne : sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy hk c ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonBefore_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightBefore false (d.toJointStrategy false) hk c ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightBefore true (d.toJointStrategy true) hk c ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  rw [condJointStateProbBefore, sys.probJointStateCommonBefore_eq_mul_weights,
    sys.probCommonBefore_eq_mul_sums, sys.stateWeightBefore_eq_coord d false hk c (x false),
    sys.stateWeightBefore_eq_coord d true hk c (x true), Fintype.prod_bool]
  field_simp [h0ne, hfne, htne]

/-- Conditioned on any positive-probability post-communication common information
$c^+ \in C_{(t+1)^+}$, the joint conditional state distribution
$P(X_{t+1} = x \mid C_{(t+1)^+} = c^+)$ factors as the product of the two agents' recursive
post-communication coordinator beliefs $\prod_{i \in \{1, 2\}} \Pi^i_{(t+1)^+}(x^i)$. -/
theorem condJointStateProbAfter_eq_prod_coordBelief (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (x : ∀ i : Bool, sys.State i) (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus) :
    sys.condJointStateProbAfter pe hpe0 hpe1 d.toJointStrategy t x cPlus =
      ∏ i : Bool, (sys.coordBeliefAfter d i t cPlus (x i)).toReal := by
  have hne : sys.probCommonAfter pe hpe0 hpe1 d.toJointStrategy t cPlus ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonAfter_eq_mul_sums] at hne
  have h0ne : channelTraceWeight pe cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hfne : sys.sumLocalWeightAfter false (d.toJointStrategy false) t cPlus ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have htne : sys.sumLocalWeightAfter true (d.toJointStrategy true) t cPlus ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  have hf := sys.stateWeightAfter_eq_coord d false t cPlus
    (fun x0 ↦ sys.stateWeightBefore_eq_coord d false (Nat.le_of_lt t.isLt)
      (Fin.init cPlus.1, Fin.init cPlus.2) x0) (x false)
  have ht := sys.stateWeightAfter_eq_coord d true t cPlus
    (fun x0 ↦ sys.stateWeightBefore_eq_coord d true (Nat.le_of_lt t.isLt)
      (Fin.init cPlus.1, Fin.init cPlus.2) x0) (x true)
  rw [condJointStateProbAfter, sys.probJointStateCommonAfter_eq_mul_weights,
    sys.probCommonAfter_eq_mul_sums, hf, ht, Fintype.prod_bool]
  field_simp [h0ne, hfne, htne]

/-- In the noiseless model ($p_e = 0$), whenever post-communication common information $c^+$ has
positive probability and $Z_t = \phi$ (`cPlus.1 (Fin.last t.1) = none`), necessarily both agents
chose $0$ at stage $t$ (`cPlus.2 (Fin.last t.1) i = 0`). -/
lemma noiseless_commAct_eq_zero_of_msg_none (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one σ t cPlus)
    (hz : cPlus.1 (Fin.last t.1) = none) (i : Bool) : cPlus.2 (Fin.last t.1) i = 0 := by
  have hne : sys.probCommonAfter 0 le_rfl zero_le_one σ t cPlus ≠ 0 := ne_of_gt hpos
  rw [sys.probCommonAfter_eq_mul_sums] at hne
  have hctw : channelTraceWeight 0 cPlus ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hstep_ne : channelStepScalar 0 (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1)) ≠ 0 := by
    intro h0; apply hctw
    change channelTraceWeight 0 (Fin.init cPlus.1, Fin.init cPlus.2) *
        channelStepScalar 0 (cPlus.1 (Fin.last t.1)) (cPlus.2 (Fin.last t.1)) = 0
    simp [h0]
  rw [hz] at hstep_ne
  change (if commOr (cPlus.2 (Fin.last t.1)) = 1 then (0 : ℝ) else 1) ≠ 0 at hstep_ne
  have hm0 : commOr (cPlus.2 (Fin.last t.1)) = 0 := by
    rcases commOr_eq_zero_or_one (cPlus.2 (Fin.last t.1)) with h0 | h1
    · exact h0
    · exact absurd (by simp [h1]) hstep_ne
  rw [commOr_eq_zero_iff] at hm0; cases i <;> [exact hm0.1; exact hm0.2]

/-- In the noiseless model ($p_e = 0$), on every positive-probability post-communication realization
$c^+ \in C_{(t+1)^+}$, the post-communication belief `coordBeliefAfter` evolves purely via
`etaNoiseless` as a function of $(\Pi^i_t, \Gamma^i_t, Z_t)$, with no dependence on $M^i_t$. -/
theorem coordBeliefAfter_eq_etaNoiseless_of_pos (d : CoordinatorStrategy sys.State sys.Action T)
    (t : Fin T) (i : Bool) (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus) :
    sys.coordBeliefAfter d i t cPlus = sys.etaNoiseless i
      (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) (Fin.init cPlus.1, Fin.init cPlus.2))
      (d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2)) (cPlus.1 (Fin.last t.1)) := by
  cases hz : cPlus.1 (Fin.last t.1) with
  | some xObs => rw [coordBeliefAfter_def, hz, etaErasure_some, etaNoiseless_some]
  | none =>
      rw [coordBeliefAfter_def, hz,
        sys.noiseless_commAct_eq_zero_of_msg_none d.toJointStrategy t cPlus hpos hz i,
        etaErasure_zero]

/-- Conditional state probability after communication in the noiseless model ($p_e = 0$) evolves via
`etaNoiseless` as a function of $(\Pi^i_t, \Gamma^i_t, Z_t)$. -/
theorem noiseless_condAgentStateProbAfter_eq_etaNoiseless
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xi : sys.State i) (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus) :
    sys.condAgentStateProbAfter 0 le_rfl zero_le_one d.toJointStrategy t i xi cPlus =
      (sys.etaNoiseless i
        (sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) (Fin.init cPlus.1, Fin.init cPlus.2))
        (d.commPresc t i (Fin.init cPlus.1, Fin.init cPlus.2))
        (cPlus.1 (Fin.last t.1)) xi).toReal := by
  rw [← sys.toReal_coordBeliefAfter_eq_condAgentStateProb 0 le_rfl zero_le_one d t i xi cPlus hpos,
    sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t i cPlus hpos]

/-- Conditional state probability before communication at step $t + 1$ equals `betaUpdate` applied
to the post-communication coordinator belief $\Pi^i_{t^+}$ and control prescription
$\Lambda^i_t$. -/
theorem condAgentStateProbBefore_succ_eq_betaUpdate (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (i : Bool) (xNext : sys.State i) (c : CommonInfoBefore sys.State (t.1 + 1))
    (hpos : 0 < sys.probCommonBefore pe hpe0 hpe1 d.toJointStrategy t.isLt c) :
    sys.condAgentStateProbBefore pe hpe0 hpe1 d.toJointStrategy t.isLt i xNext c =
      (sys.betaUpdate i t (sys.coordBeliefAfter d i t c) (d.ctrlPresc t i c) xNext).toReal := by
  rw [← sys.toReal_coordBeliefBefore_eq_condAgentStateProb pe hpe0 hpe1 d t.isLt i xNext c hpos,
    coordBeliefBefore_succ]

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
