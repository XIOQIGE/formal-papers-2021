module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.InfiniteHorizonDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Agent Cyber-Defense Model, Kernels, and Parameter Regimes

This module formalizes the two-agent cyber-defense stochastic control model, transition kernels,
stage costs, time-invariant infinite-horizon formulation, and benchmark parameter regimes of
Section 7 (`experiments.tex`, lines 1–116) of Sudhakara, Kartik,
Jain, and Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem"
(`arXiv:2104.10923v1`), under standard Lean axioms.

In the model:
- Each entity $i \in \{\mathrm{false}, \mathrm{true}\}$ has binary state $X^i_t \in \mathrm{Fin}\,2$
  (`0` = safe state, `1` = attack state) and defender control action `DefenderAction` (`.idle` for
  $\aleph$, "do nothing", and `.defend` for $d$, "defend").
- The local disturbance space is `Bool × Bool` distributed as the independent product of
  $\mathrm{Bernoulli}(p^i_a)$ and $\mathrm{Bernoulli}(p^i_v)$:
  - From safe state `0`, entity $i$ transitions to attack state `1` with probability $p^i_a$ and
    stays in `0` with probability $1 - p^i_a$ regardless of the defender's action.
  - From attack state `1`, choosing `.idle` keeps entity $i$ in state `1` deterministically, while
    choosing `.defend` recovers safe state `0` with probability $p^i_v$ and remains in `1` with
    probability $1 - p^i_v$.
- Stage control cost at 0-indexed step $t$ (stage $t + 1$) is $c_t(x, u) = \vartheta^t c(x, u)$,
  where `defenderBaseCost` $c(x, u)$ adds $20$ whenever at least one entity is under attack and
  $150$ whenever both defenders choose `.defend` simultaneously.

## Main declarations

- `Papers.arxiv_2104_10923.DefenderAction`: defender control action space $\{\aleph, d\}$.
- `Papers.arxiv_2104_10923.DefenderRates`: attack arrival rates $p^i_a \in [0, 1]$, defense
  recovery rates $p^i_v \in [0, 1]$, and stage discount factor $\vartheta \in \mathbb{R}$.
- `Papers.arxiv_2104_10923.defenderDisturbPMF`, `Papers.arxiv_2104_10923.defenderDyn`,
  `Papers.arxiv_2104_10923.defenderBaseCost`: independent Bernoulli disturbance distribution,
  local plant transition map, and undiscounted stage control cost $c(x, u)$.
- `Papers.arxiv_2104_10923.defenderMDP`, `Papers.arxiv_2104_10923.defenderDetMDP`: finite-
  horizon `TwoAgentCommMDP` instantiations for general priors and deterministic initial states.
- `Papers.arxiv_2104_10923.defenderTimeInvariantMDP`: infinite-horizon
  `TimeInvariantTwoAgentCommMDP` instantiation starting from safe initial state $(0, 0)$.
- `Papers.arxiv_2104_10923.defenderRatesSymmetric`,
  `Papers.arxiv_2104_10923.defenderRatesAsymmetric`: symmetric and asymmetric parameter regimes.

## Source correspondence

- `experiments.tex`:
  - Problem setup (line 1): `DefenderAction`, `DefenderRates`, `defenderDyn`, `defenderDisturbPMF`,
    `defenderMDP`, `defenderDetMDP`.
  - Table 1 (``, lines 9–28):
    `toReal_defenderMDP_localKernel_zero_idle_zero` through
    `toReal_defenderMDP_localKernel_one_defend_one`, and
    `toReal_defenderTimeInvariantMDP_localKernel_eq`.
  - Table 2 (``, lines 31–52):
    `defenderBaseCost`, `defenderBaseCost_idle_idle_00` through
    `defenderBaseCost_defend_defend_11`, and `defenderMDP_controlCost`.
  - Infinite-horizon discounted POMDP formulation (lines 54–62):
    `defenderTimeInvariantMDP`, `defenderTimeInvariantMDP_toDiscountedMDP`.
  - Table 3 (``, lines 68–90): `defenderRatesSymmetric`.
  - Table 4 (``, lines 92–116): `defenderRatesAsymmetric`.

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### Carriers, Rates, and Two-Agent MDP Constructions -/

/-- Defender control action space at each entity: `.idle` ($\aleph$, do nothing) or `.defend` ($d$,
defend the entity). -/
inductive DefenderAction : Type where
  /-- Do nothing ($\aleph$). -/
  | idle : DefenderAction
  /-- Defend the entity ($d$). -/
  | defend : DefenderAction
  deriving DecidableEq, Inhabited

/-- Equivalence between `DefenderAction` and `Bool` (`false` for `.idle`, `true` for `.defend`).
-/
def defenderActionEquivBool : DefenderAction ≃ Bool where
  toFun u := match u with | .idle => false | .defend => true
  invFun b := if b then .defend else .idle
  left_inv u := by cases u <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite type instance on `DefenderAction` via `defenderActionEquivBool`. -/
instance instFintypeDefenderAction : Fintype DefenderAction :=
  Fintype.ofEquiv Bool defenderActionEquivBool.symm

/-- Sum over `DefenderAction` expands into the sum of `.idle` and `.defend` values. -/
lemma sum_defenderAction {M : Type*} [AddCommMonoid M] (f : DefenderAction → M) :
    (∑ u : DefenderAction, f u) = f .idle + f .defend := by
  rw [← Equiv.sum_comp defenderActionEquivBool.symm, Fintype.sum_bool]
  simp [defenderActionEquivBool, add_comm]

/-- Transition and discount rates for the two-agent cyber-defense model: attack arrival
probabilities $p^i_a \in [0, 1]$ from safe state `0`, defense recovery probabilities
$p^i_v \in [0, 1]$ from attack state `1`, and stage discount factor $\vartheta \in \mathbb{R}$. -/
@[ext]
structure DefenderRates : Type where
  /-- Attack arrival probability $p^i_a$ from safe state `0`. -/
  pa : Bool → ℝ
  /-- Recovery probability $p^i_v$ to safe state `0` when defending in attack state `1`. -/
  pv : Bool → ℝ
  /-- Nonnegativity $0 \le p^i_a$. -/
  hpa0 : ∀ i, 0 ≤ pa i
  /-- Upper bound $p^i_a \le 1$. -/
  hpa1 : ∀ i, pa i ≤ 1
  /-- Nonnegativity $0 \le p^i_v$. -/
  hpv0 : ∀ i, 0 ≤ pv i
  /-- Upper bound $p^i_v \le 1$. -/
  hpv1 : ∀ i, pv i ≤ 1
  /-- Stage cost discount factor $\vartheta$. -/
  discount : ℝ

/-- Bernoulli `PMF Bool` assigning probability $p$ to `true` and $1 - p$ to `false`. -/
noncomputable def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ Bool.rec (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) b)
    (by
      rw [Fintype.sum_bool, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
      simp)

/-- Unfolding formula for `bernoulliBoolPMF`. -/
lemma bernoulliBoolPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolPMF p hp0 hp1 =
      PMF.ofFintype (fun b ↦ Bool.rec (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) b)
        (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]; simp) :=
  rfl

/-- Evaluating `bernoulliBoolPMF` on `b : Bool`. -/
@[simp, grind =]
lemma bernoulliBoolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliBoolPMF p hp0 hp1 b = Bool.rec (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) b :=
  rfl

/-- Real-valued mass of `bernoulliBoolPMF` at `b : Bool`. -/
@[grind =]
lemma toReal_bernoulliBoolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliBoolPMF p hp0 hp1 b).toReal = Bool.rec (1 - p) p b := by
  cases b <;> simp [ENNReal.toReal_ofReal, hp0, sub_nonneg.mpr hp1]

/-- Independent product disturbance `PMF (Bool × Bool)` for agent $i$, combining
$\mathrm{Bernoulli}(p^i_a)$ in the first coordinate and $\mathrm{Bernoulli}(p^i_v)$ in the
second coordinate. -/
noncomputable def defenderDisturbPMF (rates : DefenderRates) (i : Bool) : PMF (Bool × Bool) :=
  (bernoulliBoolPMF (rates.pa i) (rates.hpa0 i) (rates.hpa1 i)).bind fun b₁ ↦
    (bernoulliBoolPMF (rates.pv i) (rates.hpv0 i) (rates.hpv1 i)).map fun b₂ ↦ (b₁, b₂)

/-- Unfolding formula for `defenderDisturbPMF`. -/
lemma defenderDisturbPMF_def (rates : DefenderRates) (i : Bool) :
    defenderDisturbPMF rates i =
      (bernoulliBoolPMF (rates.pa i) (rates.hpa0 i) (rates.hpa1 i)).bind fun b₁ ↦
        (bernoulliBoolPMF (rates.pv i) (rates.hpv0 i) (rates.hpv1 i)).map
          fun b₂ ↦ (b₁, b₂) :=
  rfl

/-- Evaluating `defenderDisturbPMF` on `(b₁, b₂) : Bool × Bool`. -/
@[simp, grind =]
lemma defenderDisturbPMF_apply (rates : DefenderRates) (i : Bool) (w : Bool × Bool) :
    defenderDisturbPMF rates i w =
      bernoulliBoolPMF (rates.pa i) (rates.hpa0 i) (rates.hpa1 i) w.1 *
        bernoulliBoolPMF (rates.pv i) (rates.hpv0 i) (rates.hpv1 i) w.2 := by
  rcases w with ⟨b₁, b₂⟩
  rw [defenderDisturbPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases b₁ <;> cases b₂ <;> simp [PMF.map_apply, tsum_fintype]

/-- Real-valued probability of disturbance `(b₁, b₂)` under `defenderDisturbPMF`. -/
@[grind =]
lemma toReal_defenderDisturbPMF_apply (rates : DefenderRates) (i : Bool) (w : Bool × Bool) :
    (defenderDisturbPMF rates i w).toReal =
      Bool.rec (1 - rates.pa i) (rates.pa i) w.1 *
        Bool.rec (1 - rates.pv i) (rates.pv i) w.2 := by
  rw [defenderDisturbPMF_apply, ENNReal.toReal_mul, toReal_bernoulliBoolPMF_apply,
    toReal_bernoulliBoolPMF_apply]

/-- Local state transition map $k^i(x, u, w)$ on `Fin 2` driven by disturbance `w : Bool × Bool`:
- from safe state `0`: moves to `1` iff `w.1 = true` (attack arrives);
- from attack state `1` with `.idle`: stays at `1`;
- from attack state `1` with `.defend`: recovers to `0` iff `w.2 = true`. -/
def defenderDyn (x : Fin 2) (u : DefenderAction) (w : Bool × Bool) : Fin 2 :=
  if x = 0 then (if w.1 then 1 else 0)
  else match u with
  | .idle => 1
  | .defend => if w.2 then 0 else 1

/-- Unfolding formula for `defenderDyn`. -/
lemma defenderDyn_def (x : Fin 2) (u : DefenderAction) (w : Bool × Bool) :
    defenderDyn x u w =
      if x = 0 then (if w.1 then 1 else 0)
      else match u with
      | .idle => 1
      | .defend => if w.2 then 0 else 1 :=
  rfl

@[simp, grind =]
lemma defenderDyn_zero (u : DefenderAction) (w : Bool × Bool) :
    defenderDyn 0 u w = if w.1 then 1 else 0 :=
  rfl

@[simp, grind =]
lemma defenderDyn_one_idle (w : Bool × Bool) :
    defenderDyn 1 .idle w = 1 :=
  rfl

@[simp, grind =]
lemma defenderDyn_one_defend (w : Bool × Bool) :
    defenderDyn 1 .defend w = if w.2 then 0 else 1 :=
  rfl

/-- Undiscounted stage control cost $c(x, u)$: $20$ if at least one entity is in attack state `1`,
plus $150$ if both defenders choose `.defend` simultaneously. -/
def defenderBaseCost (x : Bool → Fin 2) (u : Bool → DefenderAction) : ℝ :=
  (if x false = 0 ∧ x true = 0 then 0 else 20) +
    (if u false = .defend ∧ u true = .defend then 150 else 0)

/-- Unfolding formula for `defenderBaseCost`. -/
lemma defenderBaseCost_def (x : Bool → Fin 2) (u : Bool → DefenderAction) :
    defenderBaseCost x u =
      (if x false = 0 ∧ x true = 0 then 0 else 20) +
        (if u false = .defend ∧ u true = .defend then 150 else 0) :=
  rfl

/-- Two-agent cyber-defense `TwoAgentCommMDP` over horizon `T`, parameterized by `rates` and
initial local state distributions `initDist`. -/
@[reducible]
noncomputable def defenderMDP (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) : TwoAgentCommMDP.{0} T where
  State := fun _ ↦ Fin 2
  Action := fun _ ↦ DefenderAction
  Disturb := fun _ ↦ Bool × Bool
  stateFintype := fun _ ↦ inferInstance
  stateNonempty := fun _ ↦ inferInstance
  actionFintype := fun _ ↦ inferInstance
  actionNonempty := fun _ ↦ inferInstance
  disturbFintype := fun _ ↦ inferInstance
  initDist := initDist
  disturbDist := defenderDisturbPMF rates
  dyn := fun _ _ ↦ defenderDyn
  controlCost := fun t x u ↦ rates.discount ^ t.1 * defenderBaseCost x u

/-- Deterministic initial-state specialization of `defenderMDP` starting from `initState`. -/
@[reducible]
noncomputable def defenderDetMDP (T : ℕ) (rates : DefenderRates)
    (initState : Bool → Fin 2) : TwoAgentCommMDP.{0} T :=
  defenderMDP T rates (fun i ↦ PMF.pure (initState i))

/-- Unfolding formula for `defenderDetMDP`. -/
lemma defenderDetMDP_def (T : ℕ) (rates : DefenderRates) (initState : Bool → Fin 2) :
    defenderDetMDP T rates initState = defenderMDP T rates (fun i ↦ PMF.pure (initState i)) :=
  rfl

lemma defenderMDP_state (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) :
    (defenderMDP T rates initDist).State i = Fin 2 := rfl

lemma defenderMDP_action (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) :
    (defenderMDP T rates initDist).Action i = DefenderAction := rfl

lemma defenderMDP_initDist (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) :
    (defenderMDP T rates initDist).initDist i = initDist i := rfl

lemma defenderMDP_disturbDist (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) :
    (defenderMDP T rates initDist).disturbDist i = defenderDisturbPMF rates i := rfl

lemma defenderMDP_dyn (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T)
    (x : Fin 2) (u : DefenderAction) (w : Bool × Bool) :
    (defenderMDP T rates initDist).dyn i t x u w = defenderDyn x u w := rfl

lemma defenderMDP_controlCost (T : ℕ) (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (t : Fin T)
    (x : Bool → Fin 2) (u : Bool → DefenderAction) :
    (defenderMDP T rates initDist).controlCost t x u =
      rates.discount ^ t.1 * defenderBaseCost x u := rfl

lemma defenderDetMDP_controlCost (T : ℕ) (rates : DefenderRates)
    (initState : Bool → Fin 2) (t : Fin T)
    (x : Bool → Fin 2) (u : Bool → DefenderAction) :
    (defenderDetMDP T rates initState).controlCost t x u =
      rates.discount ^ t.1 * defenderBaseCost x u := rfl

/-- Time-invariant two-agent cyber-defense `TimeInvariantTwoAgentCommMDP` for the infinite-horizon
discounted setting starting from safe initial state $X_1 = (0, 0)$. -/
@[reducible]
noncomputable def defenderTimeInvariantMDP
    (rates : DefenderRates) : TimeInvariantTwoAgentCommMDP.{0} where
  State := fun _ ↦ Fin 2
  Action := fun _ ↦ DefenderAction
  Disturb := fun _ ↦ Bool × Bool
  stateFintype := fun _ ↦ inferInstance
  stateNonempty := fun _ ↦ inferInstance
  actionFintype := fun _ ↦ inferInstance
  actionNonempty := fun _ ↦ inferInstance
  disturbFintype := fun _ ↦ inferInstance
  initDist := fun i ↦ PMF.pure (Bool.rec 0 0 i)
  disturbDist := defenderDisturbPMF rates
  dyn := fun _ ↦ defenderDyn
  controlCost := defenderBaseCost

/-- Finite-horizon $T$-stage discounted truncation of `defenderTimeInvariantMDP rates` with discount
`rates.discount` coincides identically with `defenderDetMDP T rates (Bool.rec 0 0)`. -/
theorem defenderTimeInvariantMDP_toDiscountedMDP (T : ℕ) (rates : DefenderRates) :
    (defenderTimeInvariantMDP rates).toDiscountedMDP T rates.discount =
      defenderDetMDP T rates (Bool.rec 0 0) :=
  rfl

/-- Initial state distribution of `defenderTimeInvariantMDP` for each agent $i$ is the point mass
at safe state `0`. -/
@[simp]
lemma defenderTimeInvariantMDP_initDist (rates : DefenderRates) (i : Bool) :
    (defenderTimeInvariantMDP rates).initDist i = PMF.pure (0 : Fin 2) := by
  cases i <;> rfl

/-! ### Exact Verification of Local Transition Probabilities -/

private lemma toReal_defenderMDP_localKernel_eq_sum {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T)
    (x : Fin 2) (u : DefenderAction) (y : Fin 2) :
    ((defenderMDP T rates initDist).localKernel i t x u y).toReal =
      ∑ w : Bool × Bool,
        if y = defenderDyn x u w then (defenderDisturbPMF rates i w).toReal else 0 := by
  have hk : ((defenderMDP T rates initDist).localKernel i t x u y).toReal =
      (((defenderDisturbPMF rates i).map (defenderDyn x u)) y).toReal :=
    rfl
  rw [hk, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun w _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

private lemma sum_prod_bool (f : Bool × Bool → ℝ) :
    (∑ w : Bool × Bool, f w) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

/-- Transition probability from safe state $0$ under `.idle` ($\aleph$) to safe state $0$:
$P(0 \mid 0, \aleph) = 1 - p^i_a$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_zero_idle_zero {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (0 : Fin 2)
      DefenderAction.idle (0 : Fin 2)).toReal = 1 - rates.pa i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_zero, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from safe state $0$ under `.idle` ($\aleph$) to attack state $1$:
$P(1 \mid 0, \aleph) = p^i_a$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_zero_idle_one {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (0 : Fin 2)
      DefenderAction.idle (1 : Fin 2)).toReal = rates.pa i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_zero, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from safe state $0$ under `.defend` ($d$) to safe state $0$:
$P(0 \mid 0, d) = 1 - p^i_a$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_zero_defend_zero {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (0 : Fin 2)
      DefenderAction.defend (0 : Fin 2)).toReal = 1 - rates.pa i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_zero, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from safe state $0$ under `.defend` ($d$) to attack state $1$:
$P(1 \mid 0, d) = p^i_a$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_zero_defend_one {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (0 : Fin 2)
      DefenderAction.defend (1 : Fin 2)).toReal = rates.pa i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_zero, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from attack state $1$ under `.idle` ($\aleph$) to safe state $0$:
$P(0 \mid 1, \aleph) = 0$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_one_idle_zero {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (1 : Fin 2)
      DefenderAction.idle (0 : Fin 2)).toReal = 0 := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_one_idle]
  norm_num

/-- Transition probability from attack state $1$ under `.idle` ($\aleph$) to attack state $1$:
$P(1 \mid 1, \aleph) = 1$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_one_idle_one {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (1 : Fin 2)
      DefenderAction.idle (1 : Fin 2)).toReal = 1 := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_one_idle, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from attack state $1$ under `.defend` ($d$) to safe state $0$:
$P(0 \mid 1, d) = p^i_v$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_one_defend_zero {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (1 : Fin 2)
      DefenderAction.defend (0 : Fin 2)).toReal = rates.pv i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_one_defend, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- Transition probability from attack state $1$ under `.defend` ($d$) to attack state $1$:
$P(1 \mid 1, d) = 1 - p^i_v$. -/
@[simp]
lemma toReal_defenderMDP_localKernel_one_defend_one {T : ℕ} (rates : DefenderRates)
    (initDist : ∀ _ : Bool, PMF (Fin 2)) (i : Bool) (t : Fin T) :
    ((defenderMDP T rates initDist).localKernel i t (1 : Fin 2)
      DefenderAction.defend (1 : Fin 2)).toReal = 1 - rates.pv i := by
  rw [toReal_defenderMDP_localKernel_eq_sum, sum_prod_bool]
  simp only [defenderDyn_one_defend, toReal_defenderDisturbPMF_apply]
  norm_num
  ring

/-- The local transition kernel of `defenderTimeInvariantMDP rates` coincides with that of
`defenderDetMDP 1 rates (Bool.rec 0 0)` at stage $0$. -/
lemma toReal_defenderTimeInvariantMDP_localKernel_eq (rates : DefenderRates)
    (i : Bool) (x : Fin 2) (u : DefenderAction) (y : Fin 2) :
    ((defenderTimeInvariantMDP rates).localKernel i x u y).toReal =
      ((defenderDetMDP 1 rates (Bool.rec 0 0)).localKernel i 0 x u y).toReal :=
  rfl

/-! ### Exact Verification of Undiscounted Stage Control Costs -/

@[simp] lemma defenderBaseCost_idle_idle_00 :
    defenderBaseCost (Bool.rec 0 0) (Bool.rec .idle .idle) = 0 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_idle_01 :
    defenderBaseCost (Bool.rec 0 1) (Bool.rec .idle .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_idle_10 :
    defenderBaseCost (Bool.rec 1 0) (Bool.rec .idle .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_idle_11 :
    defenderBaseCost (Bool.rec 1 1) (Bool.rec .idle .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_defend_00 :
    defenderBaseCost (Bool.rec 0 0) (Bool.rec .idle .defend) = 0 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_defend_01 :
    defenderBaseCost (Bool.rec 0 1) (Bool.rec .idle .defend) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_defend_10 :
    defenderBaseCost (Bool.rec 1 0) (Bool.rec .idle .defend) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_idle_defend_11 :
    defenderBaseCost (Bool.rec 1 1) (Bool.rec .idle .defend) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_idle_00 :
    defenderBaseCost (Bool.rec 0 0) (Bool.rec .defend .idle) = 0 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_idle_01 :
    defenderBaseCost (Bool.rec 0 1) (Bool.rec .defend .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_idle_10 :
    defenderBaseCost (Bool.rec 1 0) (Bool.rec .defend .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_idle_11 :
    defenderBaseCost (Bool.rec 1 1) (Bool.rec .defend .idle) = 20 := by simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_defend_00 :
    defenderBaseCost (Bool.rec 0 0) (Bool.rec .defend .defend) = 150 := by
  simp [defenderBaseCost_def]

@[simp] lemma defenderBaseCost_defend_defend_01 :
    defenderBaseCost (Bool.rec 0 1) (Bool.rec .defend .defend) = 170 := by
  simp [defenderBaseCost_def]; norm_num

@[simp] lemma defenderBaseCost_defend_defend_10 :
    defenderBaseCost (Bool.rec 1 0) (Bool.rec .defend .defend) = 170 := by
  simp [defenderBaseCost_def]; norm_num

@[simp] lemma defenderBaseCost_defend_defend_11 :
    defenderBaseCost (Bool.rec 1 1) (Bool.rec .defend .defend) = 170 := by
  simp [defenderBaseCost_def]; norm_num

/-! ### Symmetric and Asymmetric Parameter Regimes -/

/-- Symmetric cyber-defense rate regime with $p^1_a = p^2_a = 3/10$, $p^1_v = p^2_v = 6/10$, and
discount factor $\vartheta = 95/100$. -/
noncomputable def defenderRatesSymmetric : DefenderRates where
  pa _ := 3 / 10
  pv _ := 6 / 10
  hpa0 _ := by norm_num
  hpa1 _ := by norm_num
  hpv0 _ := by norm_num
  hpv1 _ := by norm_num
  discount := 95 / 100

@[simp, grind =]
lemma defenderRatesSymmetric_pa (i : Bool) : defenderRatesSymmetric.pa i = 3 / 10 :=
  rfl

@[simp, grind =]
lemma defenderRatesSymmetric_pv (i : Bool) : defenderRatesSymmetric.pv i = 6 / 10 :=
  rfl

@[simp, grind =]
lemma defenderRatesSymmetric_discount : defenderRatesSymmetric.discount = 95 / 100 :=
  rfl

/-- Nonnegativity $0 \le \vartheta$ for `defenderRatesSymmetric`. -/
lemma defenderRatesSymmetric_discount_nonneg : 0 ≤ defenderRatesSymmetric.discount := by
  rw [defenderRatesSymmetric_discount]
  norm_num

/-- Strict contraction bound $\vartheta < 1$ for `defenderRatesSymmetric`. -/
lemma defenderRatesSymmetric_discount_lt_one : defenderRatesSymmetric.discount < 1 := by
  rw [defenderRatesSymmetric_discount]
  norm_num

/-- Asymmetric cyber-defense rate regime with $p^1_a = 1/2$, $p^1_v = 95/100$, $p^2_a = 1/10$,
$p^2_v = 6/10$, and discount factor $\vartheta = 99/100$. -/
noncomputable def defenderRatesAsymmetric : DefenderRates where
  pa i := if i then 1 / 10 else 1 / 2
  pv i := if i then 6 / 10 else 95 / 100
  hpa0 i := by cases i <;> norm_num
  hpa1 i := by cases i <;> norm_num
  hpv0 i := by cases i <;> norm_num
  hpv1 i := by cases i <;> norm_num
  discount := 99 / 100

@[simp, grind =]
lemma defenderRatesAsymmetric_pa_false : defenderRatesAsymmetric.pa false = 1 / 2 :=
  rfl

@[simp, grind =]
lemma defenderRatesAsymmetric_pa_true : defenderRatesAsymmetric.pa true = 1 / 10 :=
  rfl

@[simp, grind =]
lemma defenderRatesAsymmetric_pv_false : defenderRatesAsymmetric.pv false = 95 / 100 :=
  rfl

@[simp, grind =]
lemma defenderRatesAsymmetric_pv_true : defenderRatesAsymmetric.pv true = 6 / 10 :=
  rfl

@[simp, grind =]
lemma defenderRatesAsymmetric_discount : defenderRatesAsymmetric.discount = 99 / 100 :=
  rfl

/-- Nonnegativity $0 \le \vartheta$ for `defenderRatesAsymmetric`. -/
lemma defenderRatesAsymmetric_discount_nonneg : 0 ≤ defenderRatesAsymmetric.discount := by
  rw [defenderRatesAsymmetric_discount]
  norm_num

/-- Strict contraction bound $\vartheta < 1$ for `defenderRatesAsymmetric`. -/
lemma defenderRatesAsymmetric_discount_lt_one : defenderRatesAsymmetric.discount < 1 := by
  rw [defenderRatesAsymmetric_discount]
  norm_num

end Papers.arxiv_2104_10923
