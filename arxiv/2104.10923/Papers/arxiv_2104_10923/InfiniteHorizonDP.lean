module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2104_10923.CoordinatorDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Infinite-Horizon Time-Invariant Discounted Coordinator Dynamic Program

Formalization of Remark 1 (`Coordinator.tex`, ``, lines 136–138) and
Section 7 (`experiments.tex`, lines 54–64) of Sudhakara, Kartik, Jain, and Nayyar,
"Optimal communication and control strategies in a multi-agent MDP problem" (`arXiv:2104.10923v1`),
under standard Lean axioms.

## Main declarations

- `card_commPrescription`, `card_jointCommPrescription`, `card_ctrlPrescription`,
  `card_jointCtrlPrescription`: exact exponential prescription space cardinalities.
- `InfiniteAgentStrategy`, `InfiniteJointStrategy`, `InfiniteCoordinatorStrategy`: infinite-horizon
  full-history and coordinator strategies with finite-horizon truncations `.take n`.
- `BeliefValueSpace`, `TimeInvariantTwoAgentCommMDP`, `toDiscountedMDP`, `asOneStage`:
  supremum-norm Banach space (`lp _ ⊤`) and time-invariant two-agent stochastic control model.
- `infiniteHorizonCtrlBellmanOp`, `infiniteHorizonBellmanOp`,
  `lipschitzWith_infiniteHorizonBellmanOp`, `contractingWith_infiniteHorizonBellmanOp`: two-phase
  discounted Bellman operator and $\vartheta$-contraction on `BeliefValueSpace`.
- `infiniteHorizonOptValue`, `infiniteHorizonOptValue_isFixedPt`,
  `infiniteHorizonOptValue_unique`, `tendsto_iterate_infiniteHorizonBellmanOp`,
  `dist_iterate_infiniteHorizonBellmanOp_le`, `dist_iterate_zero_infiniteHorizonBellmanOp_le`:
  unique Banach fixed point and geometric value-iteration convergence (including from $V_0 = 0$).
- `optInfiniteHorizonCtrlPolicy`, `infiniteHorizonCtrlBellmanOp_optCtrlPolicy_eq`,
  `optInfiniteHorizonCommPolicy`, `infiniteHorizonBellmanOp_optCommPolicy_eq`: stationary greedy
  optimal policies attaining `infiniteHorizonOptValue`.

See `Papers.arxiv_2104_10923.InfiniteHorizonOptimality` for the $n$-stage discounted coordinator
reduction, $O(\vartheta^n)$ finite-horizon error bound, and global optimality of the stationary
Bellman-greedy coordinator strategy.

## Source correspondence

- `Coordinator.tex` Remark 1 (``,
  lines 136–138): `BeliefValueSpace`, `TimeInvariantTwoAgentCommMDP`, `infiniteHorizonBellmanOp`,
  `contractingWith_infiniteHorizonBellmanOp`, `infiniteHorizonOptValue`,
  `infiniteHorizonOptValue_isFixedPt`, `infiniteHorizonOptValue_unique`,
  `optInfiniteHorizonCtrlPolicy`, `optInfiniteHorizonCommPolicy`, `InfiniteAgentStrategy`,
  `InfiniteJointStrategy`, `InfiniteCoordinatorStrategy`.
- `experiments.tex` Section 7 (lines 54–64): `toDiscountedMDP`,
  `tendsto_iterate_infiniteHorizonBellmanOp`, `dist_iterate_infiniteHorizonBellmanOp_le`,
  `dist_iterate_zero_infiniteHorizonBellmanOp_le`, and Remark 2 (`card_commPrescription`,
  `card_jointCommPrescription`, `card_ctrlPrescription`, `card_jointCtrlPrescription`).

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### Finite Infimum and Product-PMF Helpers -/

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

private lemma abs_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {B : ℝ}
    (hB : ∀ a ∈ s, |f a| ≤ B) : |s.inf' hs f| ≤ B := by
  let ⟨a₀, ha₀⟩ := hs
  exact abs_le.mpr ⟨Finset.le_inf' hs _ fun a ha ↦ (neg_le_neg (hB a ha)).trans (neg_abs_le _),
    (Finset.inf'_le f ha₀).trans ((le_abs_self _).trans (hB a₀ ha₀))⟩

private lemma abs_inf'_sub_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f g : α → ℝ)
    {L : ℝ} (hL : ∀ a ∈ s, |f a - g a| ≤ L) : |s.inf' hs f - s.inf' hs g| ≤ L := by
  have h1 : s.inf' hs g - L ≤ s.inf' hs f := Finset.le_inf' hs f fun a ha ↦ by
    have hg := Finset.inf'_le g ha; have hd := (abs_le.mp (hL a ha)).1; linarith
  have h2 : s.inf' hs f - L ≤ s.inf' hs g := Finset.le_inf' hs g fun a ha ↦ by
    have hf := Finset.inf'_le f ha; have hd := (abs_le.mp (hL a ha)).2; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Prescription Space Cardinalities (`experiments.tex`, Remark 2) -/

/-- Exact cardinality $2^{|\mathcal{X}^i|}$ of the single-agent communication prescription space.
-/
theorem card_commPrescription {X : Bool → Type u} (i : Bool) [Fintype (X i)]
    [Fintype (CommPrescription X i)] :
    Fintype.card (CommPrescription X i) = 2 ^ Fintype.card (X i) := by
  classical
  convert Fintype.card_fun (α := X i) (β := CommAct)
  exact (Fintype.card_fin 2).symm

/-- Exact cardinality $2^{|\mathcal{X}^1| + |\mathcal{X}^2|}$ of the joint communication
prescription space. -/
theorem card_jointCommPrescription {X : Bool → Type u} [∀ i, Fintype (X i)]
    [∀ i, Fintype (CommPrescription X i)] :
    Fintype.card (∀ i : Bool, CommPrescription X i) =
      2 ^ (Fintype.card (X false) + Fintype.card (X true)) := by
  rw [Fintype.card_pi, Fintype.prod_bool, card_commPrescription, card_commPrescription,
    ← pow_add, add_comm]

/-- Exact cardinality $|\mathcal{U}^i|^{|\mathcal{X}^i|}$ of the single-agent control prescription
space. -/
theorem card_ctrlPrescription {X U : Bool → Type u} (i : Bool) [Fintype (X i)] [Fintype (U i)]
    [Fintype (CtrlPrescription X U i)] :
    Fintype.card (CtrlPrescription X U i) = (Fintype.card (U i)) ^ Fintype.card (X i) := by
  classical
  convert Fintype.card_fun (α := X i) (β := U i)

/-- Exact cardinality $|\mathcal{U}^1|^{|\mathcal{X}^1|} \cdot |\mathcal{U}^2|^{|\mathcal{X}^2|}$
of the joint control prescription space. -/
theorem card_jointCtrlPrescription {X U : Bool → Type u} [∀ i, Fintype (X i)]
    [∀ i, Fintype (U i)] [∀ i, Fintype (CtrlPrescription X U i)] :
    Fintype.card (∀ i : Bool, CtrlPrescription X U i) =
      (Fintype.card (U false)) ^ Fintype.card (X false) *
        (Fintype.card (U true)) ^ Fintype.card (X true) := by
  rw [Fintype.card_pi, Fintype.prod_bool, card_ctrlPrescription, card_ctrlPrescription, mul_comm]

/-! ### Infinite-Horizon Full-History and Coordinator Strategies -/

/-- Infinite-horizon full-history strategy $(f^i, g^i)$ for agent $i$. -/
structure InfiniteAgentStrategy (X U : Bool → Type u) (i : Bool) : Type u where
  /-- Communication decision law $f^i_t : I^i_t \to \{0, 1\}$. -/
  comm : ∀ t : ℕ, AgentInfoBefore X U i t → CommAct
  /-- Control decision law $g^i_t : I^i_{t^+} \to \mathcal{U}^i$. -/
  ctrl : ∀ t : ℕ, AgentInfoAfter X U i t → U i

/-- Truncate an infinite-horizon agent strategy to a finite $n$-stage `AgentStrategy`. -/
def InfiniteAgentStrategy.take {X U : Bool → Type u} {i : Bool}
    (σi : InfiniteAgentStrategy X U i) (n : ℕ) : AgentStrategy X U n i where
  comm t := σi.comm t.1; ctrl t := σi.ctrl t.1

@[simp, grind =] lemma InfiniteAgentStrategy.take_comm {X U : Bool → Type u} {i : Bool}
    (σi : InfiniteAgentStrategy X U i) (n : ℕ) (t : Fin n) (info : AgentInfoBefore X U i t.1) :
    (σi.take n).comm t info = σi.comm t.1 info := rfl

@[simp, grind =] lemma InfiniteAgentStrategy.take_ctrl {X U : Bool → Type u} {i : Bool}
    (σi : InfiniteAgentStrategy X U i) (n : ℕ) (t : Fin n) (info : AgentInfoAfter X U i t.1) :
    (σi.take n).ctrl t info = σi.ctrl t.1 info := rfl

/-- Infinite-horizon joint full-history strategy profile $((f^1, g^1), (f^2, g^2))$. -/
abbrev InfiniteJointStrategy (X U : Bool → Type u) : Type u :=
    ∀ i : Bool, InfiniteAgentStrategy X U i

/-- Truncate an infinite-horizon joint strategy to a finite $n$-stage `JointStrategy`. -/
def InfiniteJointStrategy.take {X U : Bool → Type u} (σ : InfiniteJointStrategy X U) (n : ℕ) :
    JointStrategy X U n := fun i ↦ (σ i).take n

@[simp, grind =] lemma InfiniteJointStrategy.take_apply {X U : Bool → Type u}
    (σ : InfiniteJointStrategy X U) (n : ℕ) (i : Bool) : σ.take n i = (σ i).take n := rfl

/-- Infinite-horizon centralized coordinator strategy mapping common information to prescriptions.
-/
@[ext] structure InfiniteCoordinatorStrategy (X U : Bool → Type u) : Type u where
  /-- Communication prescription map $d^i_t : C_t \to (\mathcal{X}^i \to \{0, 1\})$. -/
  commPresc : ∀ (t : ℕ) (i : Bool), CommonInfoBefore X t → CommPrescription X i
  /-- Control prescription map $d^i_{t^+} : C_{t^+} \to (\mathcal{X}^i \to \mathcal{U}^i)$. -/
  ctrlPresc : ∀ (t : ℕ) (i : Bool), CommonInfoAfter X t → CtrlPrescription X U i

/-- Truncate an infinite-horizon coordinator strategy to a finite $n$-stage
`CoordinatorStrategy`. -/
def InfiniteCoordinatorStrategy.take {X U : Bool → Type u}
    (d : InfiniteCoordinatorStrategy X U) (n : ℕ) : CoordinatorStrategy X U n where
  commPresc t := d.commPresc t.1; ctrlPresc t := d.ctrlPresc t.1

@[simp, grind =] lemma InfiniteCoordinatorStrategy.take_commPresc {X U : Bool → Type u}
    (d : InfiniteCoordinatorStrategy X U) (n : ℕ) (t : Fin n) (i : Bool)
    (c : CommonInfoBefore X t.1) : (d.take n).commPresc t i c = d.commPresc t.1 i c := rfl

@[simp, grind =] lemma InfiniteCoordinatorStrategy.take_ctrlPresc {X U : Bool → Type u}
    (d : InfiniteCoordinatorStrategy X U) (n : ℕ) (t : Fin n) (i : Bool)
    (cPlus : CommonInfoAfter X t.1) : (d.take n).ctrlPresc t i cPlus = d.ctrlPresc t.1 i cPlus :=
      rfl

/-- Induced infinite-horizon full-history joint strategy of an `InfiniteCoordinatorStrategy`. -/
def InfiniteCoordinatorStrategy.toInfiniteJointStrategy {X U : Bool → Type u}
    (d : InfiniteCoordinatorStrategy X U) : InfiniteJointStrategy X U := fun i ↦
  { comm := fun t info ↦ d.commPresc t i info.2 (info.1.1 (Fin.last t))
    ctrl := fun t info ↦ d.ctrlPresc t i info.2 (info.1.1 (Fin.last t)) }

lemma InfiniteCoordinatorStrategy.toInfiniteJointStrategy_take {X U : Bool → Type u}
    (d : InfiniteCoordinatorStrategy X U) (n : ℕ) :
    d.toInfiniteJointStrategy.take n = (d.take n).toJointStrategy := rfl

/-! ### Infinite-Horizon Time-Invariant Discounted Bellman Contraction -/

/-- Supremum-norm Banach space (`lp _ ⊤`) of bounded functions on factorized belief pairs. -/
abbrev BeliefValueSpace (X : Bool → Type u) : Type u :=
  lp (fun _ : (∀ i : Bool, PMF (X i)) ↦ ℝ) ⊤

/-- Time-invariant two-agent stochastic control model for the infinite-horizon discounted setting.
-/
structure TimeInvariantTwoAgentCommMDP : Type (u + 1) where
  /-- Local state space $\mathcal{X}^i$ for agent $i \in \mathrm{Bool}$. -/
  State : Bool → Type u
  /-- Local control action space $\mathcal{U}^i$ for agent $i \in \mathrm{Bool}$. -/
  Action : Bool → Type u
  /-- Local disturbance space $\mathcal{W}^i$ for agent $i \in \mathrm{Bool}$. -/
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
  /-- Time-invariant disturbance distributions $P_{W^i} \in \mathrm{PMF}(\mathcal{W}^i)$. -/
  disturbDist : ∀ i : Bool, PMF (Disturb i)
  /-- Time-invariant local state dynamics $k^i : \mathcal{X}^i \to \mathcal{U}^i \to
  \mathcal{W}^i \to \mathcal{X}^i$. -/
  dyn : ∀ i : Bool, State i → Action i → Disturb i → State i
  /-- Time-invariant stage control cost $c(X^1_t, X^2_t, U^1_t, U^2_t)$. -/
  controlCost : (∀ i : Bool, State i) → (∀ i : Bool, Action i) → ℝ

/-- Scoped `Fintype` instance for `ti.State i`. -/
scoped instance instFintypeTimeInvariantState (ti : TimeInvariantTwoAgentCommMDP.{u}) (i : Bool) :
    Fintype (ti.State i) := ti.stateFintype i
/-- Scoped `Nonempty` instance for `ti.State i`. -/
scoped instance instNonemptyTimeInvariantState (ti : TimeInvariantTwoAgentCommMDP.{u})
    (i : Bool) : Nonempty (ti.State i) := ti.stateNonempty i
/-- Scoped `Fintype` instance for `ti.Action i`. -/
scoped instance instFintypeTimeInvariantAction (ti : TimeInvariantTwoAgentCommMDP.{u}) (i : Bool) :
    Fintype (ti.Action i) := ti.actionFintype i
/-- Scoped `Nonempty` instance for `ti.Action i`. -/
scoped instance instNonemptyTimeInvariantAction (ti : TimeInvariantTwoAgentCommMDP.{u})
    (i : Bool) : Nonempty (ti.Action i) := ti.actionNonempty i
/-- Scoped `Fintype` instance for `ti.Disturb i`. -/
scoped instance instFintypeTimeInvariantDisturb (ti : TimeInvariantTwoAgentCommMDP.{u})
    (i : Bool) : Fintype (ti.Disturb i) := ti.disturbFintype i

namespace TimeInvariantTwoAgentCommMDP

variable (ti : TimeInvariantTwoAgentCommMDP.{u})

/-- Scoped `Fintype` instance for prescription function spaces `ti.State i → β`. -/
noncomputable scoped instance instFintypeFromState (i : Bool) {β : Type*} [Fintype β] :
    Fintype (ti.State i → β) := by
  classical
  infer_instance

/-- Finite-horizon $T$-stage discounted `TwoAgentCommMDP` induced by `ti`. -/
noncomputable def toDiscountedMDP (T : ℕ) (ϑ : ℝ) : TwoAgentCommMDP.{u} T where
  State := ti.State; Action := ti.Action; Disturb := ti.Disturb
  stateFintype := ti.stateFintype; stateNonempty := ti.stateNonempty
  actionFintype := ti.actionFintype; actionNonempty := ti.actionNonempty
  disturbFintype := ti.disturbFintype; initDist := ti.initDist; disturbDist := ti.disturbDist
  dyn i _ := ti.dyn i; controlCost t x u := ϑ ^ t.1 * ti.controlCost x u

/-- One-stage undiscounted `TwoAgentCommMDP` sharing single-step kernels and belief updates. -/
noncomputable def asOneStage : TwoAgentCommMDP.{u} 1 := ti.toDiscountedMDP 1 1

/-- Time-invariant local transition kernel $P(X^i_+ = \cdot \mid X^i = x, U^i = u)$. -/
noncomputable def localKernel (i : Bool) (x : ti.State i) (u : ti.Action i) : PMF (ti.State i) :=
  (ti.disturbDist i).map (ti.dyn i x u)

lemma localKernel_def (i : Bool) (x : ti.State i) (u : ti.Action i) :
    ti.localKernel i x u = (ti.disturbDist i).map (ti.dyn i x u) := rfl

/-- Time-invariant post-control belief update $\beta^i(\pi^i_+, \lambda^i)$. -/
noncomputable def betaUpdate (i : Bool) (πiPlus : PMF (ti.State i))
    (lam : CtrlPrescription ti.State ti.Action i) : PMF (ti.State i) :=
  ti.asOneStage.betaUpdate i 0 πiPlus lam

lemma betaUpdate_def (i : Bool) (πiPlus : PMF (ti.State i))
    (lam : CtrlPrescription ti.State ti.Action i) :
    ti.betaUpdate i πiPlus lam = ti.asOneStage.betaUpdate i 0 πiPlus lam := rfl

/-- Time-invariant post-communication noiseless belief update $\eta^i(\pi^i, \gamma^i, z)$. -/
noncomputable def etaNoiseless (i : Bool) (πi : PMF (ti.State i))
    (γi : CommPrescription ti.State i) (z : CommMsg ti.State) : PMF (ti.State i) :=
  ti.asOneStage.etaNoiseless i πi γi z

lemma etaNoiseless_def (i : Bool) (πi : PMF (ti.State i))
    (γi : CommPrescription ti.State i) (z : CommMsg ti.State) :
    ti.etaNoiseless i πi γi z = ti.asOneStage.etaNoiseless i πi γi z := rfl

/-- Noiseless observation probability $P(Z = \phi \mid \pi^{1,2}, \gamma^{1,2})$ for `ti`. -/
noncomputable def probNoiselessObsNone (π : ∀ i : Bool, PMF (ti.State i))
    (γ : ∀ i : Bool, CommPrescription ti.State i) : ℝ := ti.asOneStage.probNoiselessObsNone π γ

lemma probNoiselessObsNone_def (π : ∀ i : Bool, PMF (ti.State i))
    (γ : ∀ i : Bool, CommPrescription ti.State i) :
    ti.probNoiselessObsNone π γ = ti.asOneStage.probNoiselessObsNone π γ := rfl

/-- Noiseless observation probability $P(Z = x_{\mathrm{obs}} \mid \pi^{1,2}, \gamma^{1,2})$. -/
noncomputable def probNoiselessObsSome (π : ∀ i : Bool, PMF (ti.State i))
    (γ : ∀ i : Bool, CommPrescription ti.State i) (xObs : ∀ i : Bool, ti.State i) : ℝ :=
  ti.asOneStage.probNoiselessObsSome π γ xObs

lemma probNoiselessObsSome_def (π : ∀ i : Bool, PMF (ti.State i))
    (γ : ∀ i : Bool, CommPrescription ti.State i) (xObs : ∀ i : Bool, ti.State i) :
    ti.probNoiselessObsSome π γ xObs = ti.asOneStage.probNoiselessObsSome π γ xObs := rfl

/-- Maximum absolute stage control cost $\max_{x, u} |c(x, u)|$. -/
noncomputable def maxControlCostNorm : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun p : (∀ i : Bool, ti.State i) × (∀ i : Bool, ti.Action i) ↦ |ti.controlCost p.1 p.2|

private lemma expectedControlCost_abs_le (πPlus : ∀ i : Bool, PMF (ti.State i))
    (lam : ∀ i : Bool, CtrlPrescription ti.State ti.Action i) :
    |∑ x : ∀ i : Bool, ti.State i, ti.controlCost x (fun i ↦ lam i (x i)) *
        ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)| ≤
      ti.maxControlCostNorm := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (x : ∀ i : Bool, ti.State i) :
      |ti.controlCost x (fun i ↦ lam i (x i)) *
          ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)| ≤
        ti.maxControlCostNorm * ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)
          := by
    have hnn : 0 ≤ (πPlus false (x false)).toReal * (πPlus true (x true)).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun p : (∀ i : Bool, ti.State i) ×
      (∀ i : Bool, ti.Action i) ↦ |ti.controlCost p.1 p.2|)
      (Finset.mem_univ (x, fun i ↦ lam i (x i)))) hnn
  refine (Finset.sum_le_sum fun x _ ↦ ht x).trans_eq ?_
  rw [← Finset.mul_sum, sum_prod_pmf_bool_eq_one πPlus, mul_one]

/-- Post-communication control Bellman objective evaluated at prescription $\lambda$. -/
noncomputable def ctrlBellmanVal (ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i))
    (lam : ∀ i : Bool, CtrlPrescription ti.State ti.Action i) : ℝ :=
  (∑ x : ∀ i : Bool, ti.State i, ti.controlCost x (fun i ↦ lam i (x i)) *
      ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
    ϑ * W (fun i ↦ ti.betaUpdate i (πPlus i) (lam i))

lemma ctrlBellmanVal_def (ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i))
    (lam : ∀ i : Bool, CtrlPrescription ti.State ti.Action i) :
    ti.ctrlBellmanVal ϑ W πPlus lam =
      (∑ x : ∀ i : Bool, ti.State i, ti.controlCost x (fun i ↦ lam i (x i)) *
          ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
        ϑ * W (fun i ↦ ti.betaUpdate i (πPlus i) (lam i)) := rfl

/-- Pointwise post-communication discounted control Bellman step at belief $\pi^+$. -/
noncomputable def ctrlStepRaw (ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (ti.ctrlBellmanVal ϑ V πPlus)

private lemma abs_ctrlStepRaw_le (ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    |ti.ctrlStepRaw ϑ V πPlus| ≤ ti.maxControlCostNorm + |ϑ| * ‖V‖ := by
  refine abs_inf'_le Finset.univ_nonempty _ fun lam _ ↦
    (abs_add_le _ _).trans (add_le_add (ti.expectedControlCost_abs_le πPlus lam) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero V _) (abs_nonneg ϑ)

lemma memℓp_ctrlStepRaw (ϑ : ℝ) (V : BeliefValueSpace ti.State) : Memℓp (ti.ctrlStepRaw ϑ V) ⊤ :=
  memℓp_infty ⟨ti.maxControlCostNorm + |ϑ| * ‖V‖, by
    rintro _ ⟨πPlus, rfl⟩; exact ti.abs_ctrlStepRaw_le ϑ V πPlus⟩

private lemma abs_ctrlStepRaw_sub_le {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ)
    (V₁ V₂ : BeliefValueSpace ti.State) (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    |ti.ctrlStepRaw ϑ V₁ πPlus - ti.ctrlStepRaw ϑ V₂ πPlus| ≤ ϑ * dist V₁ V₂ := by
  refine abs_inf'_sub_inf'_le Finset.univ_nonempty _ _ fun lam _ ↦ ?_
  have hsub : ti.ctrlBellmanVal ϑ V₁ πPlus lam - ti.ctrlBellmanVal ϑ V₂ πPlus lam =
      ϑ * ((V₁ - V₂) (fun i ↦ ti.betaUpdate i (πPlus i) (lam i))) := by
    simp only [ctrlBellmanVal, lp.coeFn_sub, Pi.sub_apply]; ring
  rw [hsub, abs_mul, abs_of_nonneg hϑ0, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁ - V₂) _) hϑ0

/-- Post-communication discounted control Bellman operator on `BeliefValueSpace ti.State`. -/
noncomputable def infiniteHorizonCtrlBellmanOp (ϑ : ℝ) (V : BeliefValueSpace ti.State) :
    BeliefValueSpace ti.State := ⟨ti.ctrlStepRaw ϑ V, ti.memℓp_ctrlStepRaw ϑ V⟩

private lemma infiniteHorizonCtrlBellmanOp_eq_raw (ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    ti.infiniteHorizonCtrlBellmanOp ϑ V πPlus = ti.ctrlStepRaw ϑ V πPlus := rfl

@[simp, grind =] lemma infiniteHorizonCtrlBellmanOp_apply (ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    ti.infiniteHorizonCtrlBellmanOp ϑ V πPlus =
      Finset.univ.inf' Finset.univ_nonempty (ti.ctrlBellmanVal ϑ V πPlus) := rfl

/-- Pre-communication Bellman objective evaluated at prescription $\gamma$. -/
noncomputable def commBellmanVal (ρ ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) (γ : ∀ i : Bool, CommPrescription ti.State i) : ℝ :=
  ρ * (∑ x : ∀ i : Bool, ti.State i,
      (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) +
    ti.probNoiselessObsNone π γ *
      ti.infiniteHorizonCtrlBellmanOp ϑ W (fun i ↦ ti.etaNoiseless i (π i) (γ i) none) +
    ∑ xObs : ∀ i : Bool, ti.State i,
      ti.probNoiselessObsSome π γ xObs *
        ti.infiniteHorizonCtrlBellmanOp ϑ W (fun i ↦ PMF.pure (xObs i))

lemma commBellmanVal_def (ρ ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) (γ : ∀ i : Bool, CommPrescription ti.State i) :
    ti.commBellmanVal ρ ϑ W π γ =
      ρ * (∑ x : ∀ i : Bool, ti.State i,
          (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
            ((π false (x false)).toReal * (π true (x true)).toReal)) +
        ti.probNoiselessObsNone π γ *
          ti.infiniteHorizonCtrlBellmanOp ϑ W (fun i ↦ ti.etaNoiseless i (π i) (γ i) none) +
        ∑ xObs : ∀ i : Bool, ti.State i,
          ti.probNoiselessObsSome π γ xObs *
            ti.infiniteHorizonCtrlBellmanOp ϑ W (fun i ↦ PMF.pure (xObs i)) := rfl

/-- Pointwise two-phase infinite-horizon discounted Bellman step at belief $\pi$. -/
noncomputable def infiniteHorizonBellmanRaw (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (ti.commBellmanVal ρ ϑ V π)

private lemma abs_obs_combo_le (π : ∀ i : Bool, PMF (ti.State i))
    (γ : ∀ i : Bool, CommPrescription ti.State i) (a0 : ℝ) (as : (∀ i : Bool, ti.State i) → ℝ)
    {B : ℝ} (ha0 : |a0| ≤ B) (has : ∀ xObs, |as xObs| ≤ B) :
    |ti.probNoiselessObsNone π γ * a0 +
        ∑ xObs : ∀ i : Bool, ti.State i, ti.probNoiselessObsSome π γ xObs * as xObs| ≤ B := by
  have hp0 : 0 ≤ ti.probNoiselessObsNone π γ := ti.asOneStage.probNoiselessObsNone_nonneg π γ
  have hps : ∀ xObs, 0 ≤ ti.probNoiselessObsSome π γ xObs :=
    fun xObs ↦ ti.asOneStage.probNoiselessObsSome_nonneg π γ xObs
  have hsum1 : ti.probNoiselessObsNone π γ + ∑ xObs, ti.probNoiselessObsSome π γ xObs = 1 :=
    ti.asOneStage.probNoiselessObsNone_add_sum_some_eq_one π γ
  have h1 : |ti.probNoiselessObsNone π γ * a0| ≤ ti.probNoiselessObsNone π γ * B := by
    rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_mul_of_nonneg_left ha0 hp0
  have h2 : |∑ xObs, ti.probNoiselessObsSome π γ xObs * as xObs| ≤
      (∑ xObs, ti.probNoiselessObsSome π γ xObs) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun xObs _ ↦ by
      rw [abs_mul, abs_of_nonneg (hps xObs)]; exact mul_le_mul_of_nonneg_left (has xObs) (hps xObs)
  calc
    _ ≤ |ti.probNoiselessObsNone π γ * a0| +
          |∑ xObs, ti.probNoiselessObsSome π γ xObs * as xObs| := abs_add_le _ _
    _ ≤ (ti.probNoiselessObsNone π γ + ∑ xObs, ti.probNoiselessObsSome π γ xObs) * B := by
        rw [add_mul]; exact add_le_add h1 h2
    _ = B := by rw [hsum1, one_mul]

private lemma abs_infiniteHorizonBellmanRaw_le (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) :
    |ti.infiniteHorizonBellmanRaw ρ ϑ V π| ≤ |ρ| + (ti.maxControlCostNorm + |ϑ| * ‖V‖) := by
  refine abs_inf'_le Finset.univ_nonempty _ fun γ _ ↦ ?_
  have hcommLe : |ρ * ∑ x : ∀ i : Bool, ti.State i,
      (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)| ≤ |ρ| := by
    have hnn : 0 ≤ ∑ x : ∀ i : Bool, ti.State i,
        (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hle : (∑ x : ∀ i : Bool, ti.State i,
        (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal)) ≤ 1 := by
      refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
        (show (if commOr (fun i ↦ γ i (x i)) = 1 then (1 : ℝ) else 0) ≤ 1 by
          split_ifs <;> norm_num) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq
        ?_
      simp_rw [one_mul]; exact sum_prod_pmf_bool_eq_one π
    rw [abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg ρ)).trans_eq (mul_one |ρ|)
  have hobsLe := ti.abs_obs_combo_le π γ
    (ti.ctrlStepRaw ϑ V (fun i ↦ ti.etaNoiseless i (π i) (γ i) none))
    (fun xObs ↦ ti.ctrlStepRaw ϑ V (fun i ↦ PMF.pure (xObs i)))
    (ti.abs_ctrlStepRaw_le ϑ V _) (fun _ ↦ ti.abs_ctrlStepRaw_le ϑ V _)
  dsimp only [commBellmanVal]; rw [add_assoc]; simp_rw [ti.infiniteHorizonCtrlBellmanOp_eq_raw]
  exact (abs_add_le _ _).trans (add_le_add hcommLe hobsLe)

lemma memℓp_infiniteHorizonBellmanRaw (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State) :
    Memℓp (ti.infiniteHorizonBellmanRaw ρ ϑ V) ⊤ :=
  memℓp_infty ⟨|ρ| + (ti.maxControlCostNorm + |ϑ| * ‖V‖), by
    rintro _ ⟨π, rfl⟩; exact ti.abs_infiniteHorizonBellmanRaw_le ρ ϑ V π⟩

/-- Two-phase infinite-horizon discounted Bellman operator on `BeliefValueSpace ti.State`. -/
noncomputable def infiniteHorizonBellmanOp (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State) :
    BeliefValueSpace ti.State :=
  ⟨ti.infiniteHorizonBellmanRaw ρ ϑ V, ti.memℓp_infiniteHorizonBellmanRaw ρ ϑ V⟩

@[simp, grind =] lemma infiniteHorizonBellmanOp_apply (ρ ϑ : ℝ) (V : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) :
    ti.infiniteHorizonBellmanOp ρ ϑ V π =
      Finset.univ.inf' Finset.univ_nonempty (ti.commBellmanVal ρ ϑ V π) := rfl

/-- For $\vartheta \ge 0$, `infiniteHorizonBellmanOp ρ ϑ` is $\vartheta$-Lipschitz on
`BeliefValueSpace ti.State`. -/
theorem lipschitzWith_infiniteHorizonBellmanOp (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) :
    LipschitzWith ⟨ϑ, hϑ0⟩ (ti.infiniteHorizonBellmanOp ρ ϑ) := by
  refine LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_; rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg hϑ0 dist_nonneg) fun π ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, infiniteHorizonBellmanOp_apply,
    infiniteHorizonBellmanOp_apply]
  refine abs_inf'_sub_inf'_le Finset.univ_nonempty _ _ fun γ _ ↦ ?_
  dsimp only [commBellmanVal]; simp_rw [ti.infiniteHorizonCtrlBellmanOp_eq_raw]
  have hs : (∑ xObs : ∀ i : Bool, ti.State i,
      ti.probNoiselessObsSome π γ xObs * ti.ctrlStepRaw ϑ V₁ (fun i ↦ PMF.pure (xObs i))) -
      ∑ xObs : ∀ i : Bool, ti.State i,
        ti.probNoiselessObsSome π γ xObs * ti.ctrlStepRaw ϑ V₂ (fun i ↦ PMF.pure (xObs i)) =
      ∑ xObs : ∀ i : Bool, ti.State i, ti.probNoiselessObsSome π γ xObs *
        (ti.ctrlStepRaw ϑ V₁ (fun i ↦ PMF.pure (xObs i)) -
          ti.ctrlStepRaw ϑ V₂ (fun i ↦ PMF.pure (xObs i))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcancel : ∀ a b₁ b₂ s₁ s₂ : ℝ, (a + b₁ + s₁) - (a + b₂ + s₂) = (b₁ - b₂) + (s₁ - s₂) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hcancel, ← mul_sub, hs]
  exact ti.abs_obs_combo_le π γ _ _
    (ti.abs_ctrlStepRaw_sub_le hϑ0 V₁ V₂ _) (fun _ ↦ ti.abs_ctrlStepRaw_sub_le hϑ0 V₁ V₂ _)

/-- For $\vartheta \in [0, 1)$, `infiniteHorizonBellmanOp ρ ϑ` is a strict contraction. -/
theorem contractingWith_infiniteHorizonBellmanOp (ρ : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    ContractingWith ⟨ϑ, hϑ0⟩ (ti.infiniteHorizonBellmanOp ρ ϑ) :=
  ⟨Subtype.mk_lt_mk.mpr hϑ1, ti.lipschitzWith_infiniteHorizonBellmanOp ρ hϑ0⟩

/-- Unique infinite-horizon discounted optimal belief value function $V^*$. -/
noncomputable def infiniteHorizonOptValue (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    BeliefValueSpace ti.State :=
  ContractingWith.fixedPoint (ti.infiniteHorizonBellmanOp ρ ϑ)
    (ti.contractingWith_infiniteHorizonBellmanOp ρ hϑ0 hϑ1)

theorem infiniteHorizonOptValue_isFixedPt (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    Function.IsFixedPt (ti.infiniteHorizonBellmanOp ρ ϑ)
      (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) :=
  (ti.contractingWith_infiniteHorizonBellmanOp ρ hϑ0 hϑ1).fixedPoint_isFixedPt

@[simp] theorem infiniteHorizonBellmanOp_infiniteHorizonOptValue (ρ ϑ : ℝ)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    ti.infiniteHorizonBellmanOp ρ ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) =
      ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1 :=
  ti.infiniteHorizonOptValue_isFixedPt ρ ϑ hϑ0 hϑ1

theorem infiniteHorizonOptValue_unique (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    {V : BeliefValueSpace ti.State} (hV : Function.IsFixedPt (ti.infiniteHorizonBellmanOp ρ ϑ) V) :
    V = ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1 :=
  (ti.contractingWith_infiniteHorizonBellmanOp ρ hϑ0 hϑ1).fixedPoint_unique hV

theorem tendsto_iterate_infiniteHorizonBellmanOp (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (V₀ : BeliefValueSpace ti.State) :
    Filter.Tendsto (fun n ↦ (ti.infiniteHorizonBellmanOp ρ ϑ)^[n] V₀)
      Filter.atTop (𝓝 (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)) :=
  (ti.contractingWith_infiniteHorizonBellmanOp ρ hϑ0 hϑ1).tendsto_iterate_fixedPoint V₀

theorem dist_iterate_infiniteHorizonBellmanOp_le (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (V₀ : BeliefValueSpace ti.State) (n : ℕ) :
    dist ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] V₀) (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ≤
      dist V₀ (ti.infiniteHorizonBellmanOp ρ ϑ V₀) * ϑ ^ n / (1 - ϑ) :=
  (ti.contractingWith_infiniteHorizonBellmanOp ρ hϑ0 hϑ1).apriori_dist_iterate_fixedPoint_le V₀ n

/-- Bellman-greedy control prescription policy attaining `infiniteHorizonCtrlBellmanOp ϑ W`. -/
noncomputable def optCtrlPolicyFor (ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) : ∀ i : Bool, CtrlPrescription ti.State ti.Action i :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ (ti.ctrlBellmanVal ϑ W πPlus) Finset.univ_nonempty

lemma infiniteHorizonCtrlBellmanOp_optCtrlPolicyFor_eq (ϑ : ℝ)
    (W : BeliefValueSpace ti.State) (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    ti.ctrlBellmanVal ϑ W πPlus (ti.optCtrlPolicyFor ϑ W πPlus) =
      ti.infiniteHorizonCtrlBellmanOp ϑ W πPlus := by
  have h := Classical.choose_spec
    (Finset.exists_min_image Finset.univ (ti.ctrlBellmanVal ϑ W πPlus) Finset.univ_nonempty)
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ h.2) (Finset.inf'_le _ h.1)

/-- Bellman-greedy communication prescription policy attaining `infiniteHorizonBellmanOp ρ ϑ W`. -/
noncomputable def optCommPolicyFor (ρ ϑ : ℝ) (W : BeliefValueSpace ti.State)
    (π : ∀ i : Bool, PMF (ti.State i)) : ∀ i : Bool, CommPrescription ti.State i :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ (ti.commBellmanVal ρ ϑ W π) Finset.univ_nonempty

lemma infiniteHorizonBellmanOp_optCommPolicyFor_eq (ρ ϑ : ℝ)
    (W : BeliefValueSpace ti.State) (π : ∀ i : Bool, PMF (ti.State i)) :
    ti.commBellmanVal ρ ϑ W π (ti.optCommPolicyFor ρ ϑ W π) =
      ti.infiniteHorizonBellmanOp ρ ϑ W π := by
  have h := Classical.choose_spec
    (Finset.exists_min_image Finset.univ (ti.commBellmanVal ρ ϑ W π) Finset.univ_nonempty)
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ h.2) (Finset.inf'_le _ h.1)

/-- Stationary Bellman-greedy optimal control policy at `infiniteHorizonOptValue`. -/
noncomputable def optInfiniteHorizonCtrlPolicy (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) : ∀ i : Bool, CtrlPrescription ti.State ti.Action i :=
  ti.optCtrlPolicyFor ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) πPlus

theorem infiniteHorizonCtrlBellmanOp_optCtrlPolicy_eq (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (πPlus : ∀ i : Bool, PMF (ti.State i)) :
    (∑ x : ∀ i : Bool, ti.State i,
      ti.controlCost x (fun i ↦ ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1 πPlus i (x i)) *
        ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) +
      ϑ * (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)
        (fun i ↦ ti.betaUpdate i (πPlus i)
          (ti.optInfiniteHorizonCtrlPolicy ρ ϑ hϑ0 hϑ1 πPlus i)) =
      ti.infiniteHorizonCtrlBellmanOp ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) πPlus :=
  ti.infiniteHorizonCtrlBellmanOp_optCtrlPolicyFor_eq ϑ
    (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) πPlus

/-- Stationary Bellman-greedy optimal communication policy at `infiniteHorizonOptValue`. -/
noncomputable def optInfiniteHorizonCommPolicy (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (π : ∀ i : Bool, PMF (ti.State i)) : ∀ i : Bool, CommPrescription ti.State i :=
  ti.optCommPolicyFor ρ ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) π

theorem infiniteHorizonBellmanOp_optCommPolicy_eq (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (π : ∀ i : Bool, PMF (ti.State i)) :
    ρ * (∑ x : ∀ i : Bool, ti.State i,
      (if commOr (fun i ↦ ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1 π i (x i)) = 1
        then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) +
      ti.probNoiselessObsNone π (ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1 π) *
        ti.infiniteHorizonCtrlBellmanOp ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)
          (fun i ↦ ti.etaNoiseless i (π i)
            (ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1 π i) none) +
      ∑ xObs : ∀ i : Bool, ti.State i,
        ti.probNoiselessObsSome π (ti.optInfiniteHorizonCommPolicy ρ ϑ hϑ0 hϑ1 π) xObs *
          ti.infiniteHorizonCtrlBellmanOp ϑ (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)
            (fun i ↦ PMF.pure (xObs i)) =
      (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) π := by
  rw [optInfiniteHorizonCommPolicy]
  exact (ti.infiniteHorizonBellmanOp_optCommPolicyFor_eq ρ ϑ
    (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) π).trans
    (congr_fun (congr_arg Subtype.val
      (ti.infiniteHorizonBellmanOp_infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1)) π)

/-- Explicit finite-horizon value-iteration approximation error bound starting from $V_0 = 0$. -/
theorem dist_iterate_zero_infiniteHorizonBellmanOp_le (ρ ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (n : ℕ) :
    dist ((ti.infiniteHorizonBellmanOp ρ ϑ)^[n] 0) (ti.infiniteHorizonOptValue ρ ϑ hϑ0 hϑ1) ≤
      (|ρ| + ti.maxControlCostNorm) * ϑ ^ n / (1 - ϑ) := by
  have hmaxNonneg : 0 ≤ ti.maxControlCostNorm :=
    (abs_nonneg _).trans (Finset.le_sup' (fun p : (∀ i : Bool, ti.State i) × (∀ i, ti.Action i) ↦
      |ti.controlCost p.1 p.2|) (Finset.mem_univ (fun i ↦ Classical.arbitrary (ti.State i),
        fun i ↦ Classical.arbitrary (ti.Action i))))
  have h0 : dist 0 (ti.infiniteHorizonBellmanOp ρ ϑ 0) ≤ |ρ| + ti.maxControlCostNorm := by
    rw [dist_zero_left]
    refine lp.norm_le_of_forall_le (add_nonneg (abs_nonneg ρ) hmaxNonneg) fun π ↦ ?_
    rw [Real.norm_eq_abs]
    have hb := ti.abs_infiniteHorizonBellmanRaw_le ρ ϑ 0 π
    rw [norm_zero, mul_zero, add_zero] at hb; exact hb
  exact (ti.dist_iterate_infiniteHorizonBellmanOp_le ρ ϑ hϑ0 hϑ1 0 n).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (pow_nonneg hϑ0 n))
      (sub_nonneg.mpr hϑ1.le))


end TimeInvariantTwoAgentCommMDP

end Papers.arxiv_2104_10923
