module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Networked SEIR Epidemic Models with State-Dependent Population Flow

Formalization of Section II of Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael
Stern, and Philip E. Paré, *"The Effect of Population Flow on Epidemic Spread: Analysis and
Control"* (`arXiv:2104.07600v1`), under standard Lean axioms.

## Main declarations

- **State representation**: `PopulationProportions n` (`s`, `e`, `x`, `r`), `nodeMass`,
  `nonInfectedMass`, `meanSusceptible`, `meanExposed`, `meanInfected`, `meanRecovered`, and
  `healthyEquilibriumState`.
- **Continuous-time models & Bayes' rule travel**: `localSeirField`, `seirFlowCountField`,
  `seirFlowPropField`, `outflowRate`, `routingWeight`, `nonInfectedTravelProb`,
  `conditionalTravelProb`, `seirConditionalFlowField`, and `seirFlowContField`, with
  `sum_routingWeight_eq_one`, `flow_eq_outflowRate_mul_routingWeight_mul_pop`,
  `nonInfectedTravelProb_weighted_sum_eq`, `conditionalTravelProb_sum_eq_one`,
  `seirFlowContField_eq_conditional`, and `weightedSum_seirFlowContField_eq_zero`.
- **Discrete-time model & assumptions**: `seirFlowStep`, `seirFlowTraj`, `IsSimplexState`,
  `IsFlowBalanced`, `IsPaperParamAssump`, `IsWellPosedParams`, `isSimplexState_seirFlowTraj`,
  `IsKStronglyConnectedNetwork`, `isKStronglyConnectedNetwork_iff_pos_flow`, and
  `exists_wellPosed_stronglyConnected_network`.

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`, §II)

- `\eqref{eq:seir_standard}`, `\eqref{eq:seir_flows_indv}`, `\eqref{eq:seir_flows_proportion}`,
  `\eqref{eq:seir_p(q|T)}`, `\eqref{eq:probs_sum_to_1}`, `\eqref{eq:bayes}`, `\eqref{eq:gamma}`,
  `\eqref{eq:p_i^T}`, `\eqref{eq:F_ij}`, `\eqref{eq:normalized}`: `localSeirField`,
  `seirFlowCountField`, `seirFlowPropField`, `seirConditionalFlowField`,
  `conditionalTravelProb`, `conditionalTravelProb_sum_eq_one`, `outflowRate`,
  `nonInfectedTravelProb`, `nonInfectedTravelProb_weighted_sum_eq`,
  `flow_eq_outflowRate_mul_routingWeight_mul_pop`, `routingWeight`, `sum_routingWeight_eq_one`
- `\eqref{eq:flows_ind_node_cont}`, `\eqref{eq:flows_ind_node_disc}`,
  ``, ``, ``,
  Definition 1, ``: `seirFlowContField`,
  `seirFlowContField_eq_conditional`, `weightedSum_seirFlowContField_eq_zero`, `seirFlowStep`,
  `seirFlowTraj`, `IsFlowBalanced`, `IsPaperParamAssump`, `IsWellPosedParams`,
  `isSimplexState_seirFlowTraj`, `IsKStronglyConnectedNetwork`,
  `isKStronglyConnectedNetwork_iff_pos_flow`

## Formalization Notes

In ``, the paper writes `h(\delta_i^k + p_i^{T,k}) \leq 1` instead of
`h(\delta_i^k + p_i^{x,k}) \leq 1`, omits `p_i^{x,k} x_i^k \leq \gamma_i^k` and
`s_i^k + e_i^k + r_i^k = 0 \implies p_i^{x,k} x_i^k = \gamma_i^k`, and leaves standing
positivity/non-negativity hypotheses on `h`, `N_i`, `F_{ij}^k`, `F_{ii}^k = 0`, and
`p_i^{x,k} \in [0, 1]` implicit. `IsPaperParamAssump` records the literal condition while
`IsWellPosedParams` supplies the full hypotheses under which `isSimplexState_seirFlowTraj` holds.
-/

@[expose] public section

namespace Papers.arxiv_2104_07600

section StateRepresentation

/-- Compartmental SEIR state vector across `n` sub-populations, storing susceptible (`s`),
exposed (`e`), infected (`x`), and recovered (`r`) values at each node. -/
@[ext]
structure PopulationProportions (n : ℕ) where
  /-- Susceptible proportion (or count) at each sub-population node. -/
  s : Fin n → ℝ
  /-- Exposed proportion (or count) at each sub-population node. -/
  e : Fin n → ℝ
  /-- Infected proportion (or count) at each sub-population node. -/
  x : Fin n → ℝ
  /-- Recovered proportion (or count) at each sub-population node. -/
  r : Fin n → ℝ

variable {n : ℕ}

/-- Total compartmental mass `s i + e i + x i + r i` at sub-population `i`. -/
def nodeMass (z : PopulationProportions n) (i : Fin n) : ℝ := z.s i + z.e i + z.x i + z.r i
lemma nodeMass_def (z : PopulationProportions n) :
    nodeMass z = fun i ↦ z.s i + z.e i + z.x i + z.r i := rfl
@[simp, grind =] theorem nodeMass_apply (z : PopulationProportions n) (i : Fin n) :
    nodeMass z i = z.s i + z.e i + z.x i + z.r i := rfl

/-- Non-infected compartmental mass `s i + e i + r i` at sub-population `i`. -/
def nonInfectedMass (z : PopulationProportions n) (i : Fin n) : ℝ := z.s i + z.e i + z.r i
lemma nonInfectedMass_def (z : PopulationProportions n) :
    nonInfectedMass z = fun i ↦ z.s i + z.e i + z.r i := rfl
@[simp, grind =] theorem nonInfectedMass_apply (z : PopulationProportions n) (i : Fin n) :
    nonInfectedMass z i = z.s i + z.e i + z.r i := rfl

/-- Decomposition of `nodeMass` into `nonInfectedMass` and the infected compartment `x`. -/
theorem nonInfectedMass_add_x (z : PopulationProportions n) (i : Fin n) :
    nonInfectedMass z i + z.x i = nodeMass z i := by simp; ring

/-- Network-wide arithmetic mean of the susceptible compartment across `n` nodes. -/
noncomputable def meanSusceptible (z : PopulationProportions n) : ℝ := (∑ i : Fin n, z.s i) / n
lemma meanSusceptible_def :
    (meanSusceptible (n := n)) = fun z : PopulationProportions n ↦ (∑ i : Fin n, z.s i) / n := rfl
@[simp, grind =] theorem meanSusceptible_apply (z : PopulationProportions n) :
    meanSusceptible z = (∑ i : Fin n, z.s i) / n := rfl

/-- Network-wide arithmetic mean of the exposed compartment across `n` nodes. -/
noncomputable def meanExposed (z : PopulationProportions n) : ℝ := (∑ i : Fin n, z.e i) / n
lemma meanExposed_def :
    (meanExposed (n := n)) = fun z : PopulationProportions n ↦ (∑ i : Fin n, z.e i) / n := rfl
@[simp, grind =] theorem meanExposed_apply (z : PopulationProportions n) :
    meanExposed z = (∑ i : Fin n, z.e i) / n := rfl

/-- Network-wide arithmetic mean of the infected compartment across `n` nodes. -/
noncomputable def meanInfected (z : PopulationProportions n) : ℝ := (∑ i : Fin n, z.x i) / n
lemma meanInfected_def :
    (meanInfected (n := n)) = fun z : PopulationProportions n ↦ (∑ i : Fin n, z.x i) / n := rfl
@[simp, grind =] theorem meanInfected_apply (z : PopulationProportions n) :
    meanInfected z = (∑ i : Fin n, z.x i) / n := rfl

/-- Network-wide arithmetic mean of the recovered compartment across `n` nodes. -/
noncomputable def meanRecovered (z : PopulationProportions n) : ℝ := (∑ i : Fin n, z.r i) / n
lemma meanRecovered_def :
    (meanRecovered (n := n)) = fun z : PopulationProportions n ↦ (∑ i : Fin n, z.r i) / n := rfl
@[simp, grind =] theorem meanRecovered_apply (z : PopulationProportions n) :
    meanRecovered z = (∑ i : Fin n, z.r i) / n := rfl

/-- Homogeneous disease-free equilibrium state with uniform susceptible proportion `α` and
recovered proportion `1 - α` across all `n` sub-populations. -/
def healthyEquilibriumState (α : ℝ) : PopulationProportions n where
  s := fun _ ↦ α; e := fun _ ↦ 0; x := fun _ ↦ 0; r := fun _ ↦ 1 - α
lemma healthyEquilibriumState_def (α : ℝ) : (healthyEquilibriumState (n := n) α) =
    ⟨fun _ ↦ α, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 - α⟩ := rfl
@[simp, grind =] theorem healthyEquilibriumState_s (α : ℝ) (i : Fin n) :
    (healthyEquilibriumState α).s i = α := rfl
@[simp, grind =] theorem healthyEquilibriumState_e (α : ℝ) (i : Fin n) :
    (healthyEquilibriumState α).e i = 0 := rfl
@[simp, grind =] theorem healthyEquilibriumState_x (α : ℝ) (i : Fin n) :
    (healthyEquilibriumState α).x i = 0 := rfl
@[simp, grind =] theorem healthyEquilibriumState_r (α : ℝ) (i : Fin n) :
    (healthyEquilibriumState α).r i = 1 - α := rfl

/-- Every node of `healthyEquilibriumState α` has total compartmental mass `1`. -/
theorem nodeMass_healthyEquilibriumState (α : ℝ) (i : Fin n) :
    nodeMass (healthyEquilibriumState α) i = 1 := by simp

/-- When `0 < n`, the network-wide mean susceptible proportion of `healthyEquilibriumState α`
equals `α`. -/
theorem meanSusceptible_healthyEquilibriumState (hn : 0 < n) (α : ℝ) :
    meanSusceptible (healthyEquilibriumState (n := n) α) = α := by
  simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The network-wide mean exposed proportion of `healthyEquilibriumState α` is `0`. -/
theorem meanExposed_healthyEquilibriumState (α : ℝ) :
    meanExposed (healthyEquilibriumState (n := n) α) = 0 := by simp

/-- The network-wide mean infected proportion of `healthyEquilibriumState α` is `0`. -/
theorem meanInfected_healthyEquilibriumState (α : ℝ) :
    meanInfected (healthyEquilibriumState (n := n) α) = 0 := by simp

/-- When `0 < n`, the network-wide mean recovered proportion of `healthyEquilibriumState α`
equals `1 - α`. -/
theorem meanRecovered_healthyEquilibriumState (hn : 0 < n) (α : ℝ) :
    meanRecovered (healthyEquilibriumState (n := n) α) = 1 - α := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; simp; field_simp

end StateRepresentation

section ContinuousTimeModels

variable {n : ℕ}

private lemma sum_erase_sub_eq_zero (g : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (g i j - g j i) = 0 := by
  simp_rw [fun i : Fin n ↦ Finset.sum_erase (Finset.univ : Finset (Fin n))
    (f := fun j ↦ g i j - g j i) (sub_self (g i i)), Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i), sub_self]

section LocalSeir
variable (N β σ δ : Fin n → ℝ) (Z : PopulationProportions n)

/-- Continuous-time SEIR vector field on compartmental counts `(S, E, I, R)` without network
coupling, for sub-population sizes `N` and rates `β`, `σ`, `δ`. -/
noncomputable def localSeirField : PopulationProportions n where
  s i := -β i * (Z.x i / N i) * Z.s i
  e i := β i * (Z.x i / N i) * Z.s i - σ i * Z.e i
  x i := σ i * Z.e i - δ i * Z.x i
  r i := δ i * Z.x i
lemma localSeirField_def : localSeirField N β σ δ Z =
    ⟨fun i ↦ -β i * (Z.x i / N i) * Z.s i, fun i ↦ β i * (Z.x i / N i) * Z.s i - σ i * Z.e i,
     fun i ↦ σ i * Z.e i - δ i * Z.x i, fun i ↦ δ i * Z.x i⟩ := rfl
@[simp, grind =] theorem localSeirField_s (i : Fin n) :
    (localSeirField N β σ δ Z).s i = -β i * (Z.x i / N i) * Z.s i := rfl
@[simp, grind =] theorem localSeirField_e (i : Fin n) :
    (localSeirField N β σ δ Z).e i = β i * (Z.x i / N i) * Z.s i - σ i * Z.e i := rfl
@[simp, grind =] theorem localSeirField_x (i : Fin n) :
    (localSeirField N β σ δ Z).x i = σ i * Z.e i - δ i * Z.x i := rfl
@[simp, grind =] theorem localSeirField_r (i : Fin n) :
    (localSeirField N β σ δ Z).r i = δ i * Z.x i := rfl

/-- Total count rate of change vanishes at every node for `localSeirField`. -/
theorem nodeMass_localSeirField (i : Fin n) :
    nodeMass (localSeirField N β σ δ Z) i = 0 := by simp; ring

end LocalSeir

section FlowCount
variable (N β σ δ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (Z : PopulationProportions n)

/-- Continuous-time SEIR vector field on compartmental counts `(S, E, I, R)` with
state-independent inter-node flow matrix `F` (where `F i j` flows from `j` to `i`). -/
noncomputable def seirFlowCountField : PopulationProportions n where
  s i := -β i * (Z.x i / N i) * Z.s i +
    ∑ j ∈ Finset.univ.erase i, (F i j * (Z.s j / N j) - F j i * (Z.s i / N i))
  e i := β i * (Z.x i / N i) * Z.s i - σ i * Z.e i +
    ∑ j ∈ Finset.univ.erase i, (F i j * (Z.e j / N j) - F j i * (Z.e i / N i))
  x i := σ i * Z.e i - δ i * Z.x i +
    ∑ j ∈ Finset.univ.erase i, (F i j * (Z.x j / N j) - F j i * (Z.x i / N i))
  r i := δ i * Z.x i +
    ∑ j ∈ Finset.univ.erase i, (F i j * (Z.r j / N j) - F j i * (Z.r i / N i))
lemma seirFlowCountField_def : seirFlowCountField N β σ δ F Z =
    ⟨fun i ↦ -β i * (Z.x i / N i) * Z.s i +
        ∑ j ∈ Finset.univ.erase i, (F i j * (Z.s j / N j) - F j i * (Z.s i / N i)),
     fun i ↦ β i * (Z.x i / N i) * Z.s i - σ i * Z.e i +
        ∑ j ∈ Finset.univ.erase i, (F i j * (Z.e j / N j) - F j i * (Z.e i / N i)),
     fun i ↦ σ i * Z.e i - δ i * Z.x i +
        ∑ j ∈ Finset.univ.erase i, (F i j * (Z.x j / N j) - F j i * (Z.x i / N i)),
     fun i ↦ δ i * Z.x i +
        ∑ j ∈ Finset.univ.erase i, (F i j * (Z.r j / N j) - F j i * (Z.r i / N i))⟩ := rfl
@[simp, grind =] theorem seirFlowCountField_s (i : Fin n) : (seirFlowCountField N β σ δ F Z).s i =
    -β i * (Z.x i / N i) * Z.s i + ∑ j ∈ Finset.univ.erase i, (F i j * (Z.s j / N j) -
      F j i * (Z.s i / N i)) := rfl
@[simp, grind =] theorem seirFlowCountField_e (i : Fin n) : (seirFlowCountField N β σ δ F Z).e i =
    β i * (Z.x i / N i) * Z.s i - σ i * Z.e i + ∑ j ∈ Finset.univ.erase i,
      (F i j * (Z.e j / N j) - F j i * (Z.e i / N i)) := rfl
@[simp, grind =] theorem seirFlowCountField_x (i : Fin n) : (seirFlowCountField N β σ δ F Z).x i =
    σ i * Z.e i - δ i * Z.x i + ∑ j ∈ Finset.univ.erase i, (F i j * (Z.x j / N j) -
      F j i * (Z.x i / N i)) := rfl
@[simp, grind =] theorem seirFlowCountField_r (i : Fin n) : (seirFlowCountField N β σ δ F Z).r i =
    δ i * Z.x i + ∑ j ∈ Finset.univ.erase i, (F i j * (Z.r j / N j) -
      F j i * (Z.r i / N i)) := rfl

/-- Total network population count is conserved by `seirFlowCountField`. -/
theorem sum_nodeMass_seirFlowCountField :
    ∑ i : Fin n, nodeMass (seirFlowCountField N β σ δ F Z) i = 0 := by
  have hterm : ∀ i : Fin n, nodeMass (seirFlowCountField N β σ δ F Z) i = ∑ j ∈ Finset.univ.erase i,
      (F i j * (nodeMass Z j / N j) - F j i * (nodeMass Z i / N i)) := fun i ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show F i j * (nodeMass Z j / N j) -
        F j i * (nodeMass Z i / N i) = (F i j * (Z.s j / N j) - F j i * (Z.s i / N i)) +
          (F i j * (Z.e j / N j) - F j i * (Z.e i / N i)) + (F i j * (Z.x j / N j) -
          F j i * (Z.x i / N i)) + (F i j * (Z.r j / N j) - F j i * (Z.r i / N i)) by
      simp only [nodeMass_apply]; ring]
    simp only [Finset.sum_add_distrib, nodeMass_apply, seirFlowCountField_s,
      seirFlowCountField_e, seirFlowCountField_x, seirFlowCountField_r]; ring
  simp_rw [hterm]; exact sum_erase_sub_eq_zero fun i j ↦ F i j * (nodeMass Z j / N j)

end FlowCount

section FlowProp
variable (N β σ δ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (z : PopulationProportions n)

/-- Continuous-time SEIR vector field on compartmental proportions `(s, e, x, r)` with
state-independent inter-node flow matrix `F`. -/
noncomputable def seirFlowPropField : PopulationProportions n where
  s i := -β i * z.x i * z.s i +
    (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.s j - F j i * z.s i)
  e i := β i * z.x i * z.s i - σ i * z.e i +
    (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.e j - F j i * z.e i)
  x i := σ i * z.e i - δ i * z.x i +
    (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.x j - F j i * z.x i)
  r i := δ i * z.x i +
    (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.r j - F j i * z.r i)
lemma seirFlowPropField_def : seirFlowPropField N β σ δ F z =
    ⟨fun i ↦ -β i * z.x i * z.s i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.s j - F j i * z.s i),
     fun i ↦ β i * z.x i * z.s i - σ i * z.e i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.e j - F j i * z.e i),
     fun i ↦ σ i * z.e i - δ i * z.x i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.x j - F j i * z.x i),
     fun i ↦ δ i * z.x i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.r j - F j i * z.r i)⟩ := rfl
@[simp, grind =] theorem seirFlowPropField_s (i : Fin n) : (seirFlowPropField N β σ δ F z).s i =
    -β i * z.x i * z.s i + (1 / N i) * ∑ j ∈ Finset.univ.erase i,
      (F i j * z.s j - F j i * z.s i) := rfl
@[simp, grind =] theorem seirFlowPropField_e (i : Fin n) : (seirFlowPropField N β σ δ F z).e i =
    β i * z.x i * z.s i - σ i * z.e i + (1 / N i) * ∑ j ∈ Finset.univ.erase i,
      (F i j * z.e j - F j i * z.e i) := rfl
@[simp, grind =] theorem seirFlowPropField_x (i : Fin n) : (seirFlowPropField N β σ δ F z).x i =
    σ i * z.e i - δ i * z.x i + (1 / N i) * ∑ j ∈ Finset.univ.erase i,
      (F i j * z.x j - F j i * z.x i) := rfl
@[simp, grind =] theorem seirFlowPropField_r (i : Fin n) : (seirFlowPropField N β σ δ F z).r i =
    δ i * z.x i + (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * z.r j - F j i * z.r i) := rfl

end FlowProp

/-- Total proportion `γ i = (∑ j ≠ i, F j i) / N i` of sub-population `i` flowing outward. -/
noncomputable def outflowRate (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, F j i) / N i
lemma outflowRate_def (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    outflowRate N F = fun i ↦ (∑ j ∈ Finset.univ.erase i, F j i) / N i := rfl
@[simp, grind =] theorem outflowRate_apply (N : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    outflowRate N F i = (∑ j ∈ Finset.univ.erase i, F j i) / N i := rfl

/-- Non-negativity of `outflowRate` when node population `N i` and outgoing flows are
non-negative. -/
theorem outflowRate_nonneg {N : Fin n → ℝ} {F : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hN : 0 ≤ N i) (hF : ∀ j ∈ Finset.univ.erase i, 0 ≤ F j i) : 0 ≤ outflowRate N F i :=
  div_nonneg (Finset.sum_nonneg hF) hN

/-- Fraction `w i j` of travelers leaving sub-population `j` who travel to sub-population `i`,
with `w i i = 0`. -/
noncomputable def routingWeight (F : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else F i j / ∑ l ∈ Finset.univ.erase j, F l j
lemma routingWeight_def (F : Matrix (Fin n) (Fin n) ℝ) :
    routingWeight F =
      fun i j ↦ if i = j then 0 else F i j / ∑ l ∈ Finset.univ.erase j, F l j := rfl
@[simp, grind =] theorem routingWeight_apply (F : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    routingWeight F i j =
      if i = j then 0 else F i j / ∑ l ∈ Finset.univ.erase j, F l j := rfl

/-- Self-loop routing weights vanish identically. -/
theorem routingWeight_self (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    routingWeight F i i = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Off-diagonal evaluation of `routingWeight`. -/
theorem routingWeight_of_ne (F : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    routingWeight F i j = F i j / ∑ l ∈ Finset.univ.erase j, F l j :=
  ite_eq_right_iff.mpr fun h ↦ (hij h).elim

/-- Non-negativity of `routingWeight` when flows from `j` are non-negative. -/
theorem routingWeight_nonneg {F : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hF : ∀ l ∈ Finset.univ.erase j, 0 ≤ F l j) : 0 ≤ routingWeight F i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [routingWeight_of_ne F hij]
    exact div_nonneg (hF i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)) (Finset.sum_nonneg hF)

/-- For any node `j` with positive total outflow, the off-diagonal routing weights `w i j`
sum to `1`. -/
theorem sum_routingWeight_eq_one {F : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hpos : 0 < ∑ l ∈ Finset.univ.erase j, F l j) :
    ∑ i ∈ Finset.univ.erase j, routingWeight F i j = 1 := by
  rw [Finset.sum_congr rfl fun i hi ↦ routingWeight_of_ne F (Finset.ne_of_mem_erase hi),
    ← Finset.sum_div, div_self hpos.ne']

/-- For any node `j` with positive total outflow, the column sum of `routingWeight` over all
nodes equals `1`. -/
theorem sum_univ_routingWeight_eq_one {F : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hpos : 0 < ∑ l ∈ Finset.univ.erase j, F l j) : ∑ i : Fin n, routingWeight F i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ routingWeight F i j) (Finset.mem_univ j),
    routingWeight_self, zero_add]; exact sum_routingWeight_eq_one hpos

/-- Recovery of inter-node flow `F i j = γ j * w i j * N j` from outflow rate, routing weight,
and source population size. -/
theorem flow_eq_outflowRate_mul_routingWeight_mul_pop {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hN : N j ≠ 0) (hF : ∀ l, 0 ≤ F l j) (hdiag : F j j = 0) :
    F i j = outflowRate N F j * routingWeight F i j * N j := by
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · rw [outflowRate_apply, routingWeight_of_ne F hij]
    by_cases hsum : ∑ l ∈ Finset.univ.erase j, F l j = 0
    · simp [(Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hF l).mp hsum i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), hsum]
    · field_simp

section ConditionalTravel
variable (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (px : Fin n → ℝ)
  (z : PopulationProportions n)

/-- Travel probability `p_i^T = (γ_i - p_i^x x_i) / (s_i + e_i + r_i)` for non-infected
individuals at sub-population `i`. -/
noncomputable def nonInfectedTravelProb (i : Fin n) : ℝ :=
  (outflowRate N F i - px i * z.x i) / nonInfectedMass z i
lemma nonInfectedTravelProb_def : nonInfectedTravelProb N F px z =
    fun i ↦ (outflowRate N F i - px i * z.x i) / nonInfectedMass z i := rfl
@[simp, grind =] theorem nonInfectedTravelProb_apply (i : Fin n) :
    nonInfectedTravelProb N F px z i = (outflowRate N F i - px i * z.x i) / nonInfectedMass z i :=
  rfl

/-- Non-negativity of `nonInfectedTravelProb` when `p_i^x x_i ≤ γ_i` and `0 ≤ s_i + e_i + r_i`.
-/
theorem nonInfectedTravelProb_nonneg {N : Fin n → ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {px : Fin n → ℝ} {z : PopulationProportions n} {i : Fin n}
    (hle : px i * z.x i ≤ outflowRate N F i) (hm : 0 ≤ nonInfectedMass z i) :
    0 ≤ nonInfectedTravelProb N F px z i := div_nonneg (sub_nonneg.mpr hle) hm

/-- Travel-rate conservation identity `p_i^T (s_i + e_i + r_i) + p_i^x x_i = γ_i`. -/
theorem nonInfectedTravelProb_weighted_sum_eq {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n} {i : Fin n}
    (hm : nonInfectedMass z i ≠ 0 ∨ px i * z.x i = outflowRate N F i) :
    nonInfectedTravelProb N F px z i * nonInfectedMass z i + px i * z.x i = outflowRate N F i := by
  by_cases hne : nonInfectedMass z i = 0
  · rw [nonInfectedTravelProb_apply, hne, div_zero, zero_mul, zero_add,
      hm.resolve_left (not_not.mpr hne)]
  · rw [nonInfectedTravelProb_apply, div_mul_cancel₀ _ hne, sub_add_cancel]

/-- Bayes' rule conditional distribution `P(q_i | T_i) = P(T_i | q_i) q_i / γ_i` of
infectious compartments among traveling individuals at each sub-population. -/
noncomputable def conditionalTravelProb : PopulationProportions n where
  s i := nonInfectedTravelProb N F px z i * z.s i / outflowRate N F i
  e i := nonInfectedTravelProb N F px z i * z.e i / outflowRate N F i
  x i := px i * z.x i / outflowRate N F i
  r i := nonInfectedTravelProb N F px z i * z.r i / outflowRate N F i
lemma conditionalTravelProb_def : conditionalTravelProb N F px z =
    ⟨fun i ↦ nonInfectedTravelProb N F px z i * z.s i / outflowRate N F i,
     fun i ↦ nonInfectedTravelProb N F px z i * z.e i / outflowRate N F i,
     fun i ↦ px i * z.x i / outflowRate N F i,
     fun i ↦ nonInfectedTravelProb N F px z i * z.r i / outflowRate N F i⟩ := rfl
@[simp, grind =] theorem conditionalTravelProb_s (i : Fin n) :
    (conditionalTravelProb N F px z).s i =
      nonInfectedTravelProb N F px z i * z.s i / outflowRate N F i := rfl
@[simp, grind =] theorem conditionalTravelProb_e (i : Fin n) :
    (conditionalTravelProb N F px z).e i =
      nonInfectedTravelProb N F px z i * z.e i / outflowRate N F i := rfl
@[simp, grind =] theorem conditionalTravelProb_x (i : Fin n) :
    (conditionalTravelProb N F px z).x i = px i * z.x i / outflowRate N F i := rfl
@[simp, grind =] theorem conditionalTravelProb_r (i : Fin n) :
    (conditionalTravelProb N F px z).r i =
      nonInfectedTravelProb N F px z i * z.r i / outflowRate N F i := rfl

/-- Normalization of the Bayes' rule conditional travel distribution at sub-population `i`:
`P(s_i | T_i) + P(e_i | T_i) + P(x_i | T_i) + P(r_i | T_i) = 1`. -/
theorem conditionalTravelProb_sum_eq_one {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n} {i : Fin n}
    (hγ : outflowRate N F i ≠ 0)
    (hm : nonInfectedMass z i ≠ 0 ∨ px i * z.x i = outflowRate N F i) :
    nodeMass (conditionalTravelProb N F px z) i = 1 := by
  have hsum := nonInfectedTravelProb_weighted_sum_eq hm
  simp only [nodeMass_apply, conditionalTravelProb_s, conditionalTravelProb_e,
    conditionalTravelProb_x, conditionalTravelProb_r, nonInfectedMass_apply] at *
  field_simp; linarith

end ConditionalTravel

section ContFields
variable (N β σ δ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (px : Fin n → ℝ)
  (z : PopulationProportions n)

/-- Continuous-time networked SEIR vector field written in terms of conditional travel
probabilities `P(q_i | T_i)`. -/
noncomputable def seirConditionalFlowField : PopulationProportions n :=
  let P := conditionalTravelProb N F px z
  { s := fun i ↦ -β i * z.x i * z.s i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.s j - F j i * P.s i)
    e := fun i ↦ β i * z.x i * z.s i - σ i * z.e i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.e j - F j i * P.e i)
    x := fun i ↦ σ i * z.e i - δ i * z.x i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.x j - F j i * P.x i)
    r := fun i ↦ δ i * z.x i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.r j - F j i * P.r i) }
lemma seirConditionalFlowField_def : seirConditionalFlowField N β σ δ F px z =
    let P := conditionalTravelProb N F px z
    ⟨fun i ↦ -β i * z.x i * z.s i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.s j - F j i * P.s i),
     fun i ↦ β i * z.x i * z.s i - σ i * z.e i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.e j - F j i * P.e i),
     fun i ↦ σ i * z.e i - δ i * z.x i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.x j - F j i * P.x i),
     fun i ↦ δ i * z.x i +
        (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * P.r j - F j i * P.r i)⟩ := rfl
@[simp, grind =] theorem seirConditionalFlowField_s (i : Fin n) :
    (seirConditionalFlowField N β σ δ F px z).s i = -β i * z.x i * z.s i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * (conditionalTravelProb N F px z).s j -
        F j i * (conditionalTravelProb N F px z).s i) := rfl
@[simp, grind =] theorem seirConditionalFlowField_e (i : Fin n) :
    (seirConditionalFlowField N β σ δ F px z).e i = β i * z.x i * z.s i - σ i * z.e i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * (conditionalTravelProb N F px z).e j -
        F j i * (conditionalTravelProb N F px z).e i) := rfl
@[simp, grind =] theorem seirConditionalFlowField_x (i : Fin n) :
    (seirConditionalFlowField N β σ δ F px z).x i = σ i * z.e i - δ i * z.x i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * (conditionalTravelProb N F px z).x j -
        F j i * (conditionalTravelProb N F px z).x i) := rfl
@[simp, grind =] theorem seirConditionalFlowField_r (i : Fin n) :
    (seirConditionalFlowField N β σ δ F px z).r i = δ i * z.x i +
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * (conditionalTravelProb N F px z).r j -
        F j i * (conditionalTravelProb N F px z).r i) := rfl

/-- Reduced continuous-time networked SEIR vector field with state-dependent travel rates `p_i^T`
and `p_i^x` and normalized routing weights `w_{ij}`. -/
noncomputable def seirFlowContField : PopulationProportions n :=
  let pT := nonInfectedTravelProb N F px z
  { s := fun i ↦ -(β i * z.x i + pT i) * z.s i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.s j
    e := fun i ↦ β i * z.x i * z.s i - (σ i + pT i) * z.e i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.e j
    x := fun i ↦ σ i * z.e i - (δ i + px i) * z.x i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * px j * z.x j
    r := fun i ↦ δ i * z.x i - pT i * z.r i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.r j }
lemma seirFlowContField_def : seirFlowContField N β σ δ F px z =
    let pT := nonInfectedTravelProb N F px z
    ⟨fun i ↦ -(β i * z.x i + pT i) * z.s i +
        ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.s j,
     fun i ↦ β i * z.x i * z.s i - (σ i + pT i) * z.e i +
        ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.e j,
     fun i ↦ σ i * z.e i - (δ i + px i) * z.x i +
        ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * px j * z.x j,
     fun i ↦ δ i * z.x i - pT i * z.r i +
        ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * pT j * z.r j⟩ := rfl
@[simp, grind =] theorem seirFlowContField_s (i : Fin n) :
    (seirFlowContField N β σ δ F px z).s i =
      -(β i * z.x i + nonInfectedTravelProb N F px z i) * z.s i + ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.s j := rfl
@[simp, grind =] theorem seirFlowContField_e (i : Fin n) :
    (seirFlowContField N β σ δ F px z).e i = β i * z.x i * z.s i - (σ i +
      nonInfectedTravelProb N F px z i) * z.e i + ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.e j := rfl
@[simp, grind =] theorem seirFlowContField_x (i : Fin n) : (seirFlowContField N β σ δ F px z).x i =
    σ i * z.e i - (δ i + px i) * z.x i + ∑ j ∈ Finset.univ.erase i,
      (N j / N i) * routingWeight F i j * px j * z.x j := rfl
@[simp, grind =] theorem seirFlowContField_r (i : Fin n) :
    (seirFlowContField N β σ δ F px z).r i =
      δ i * z.x i - nonInfectedTravelProb N F px z i * z.r i + ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.r j := rfl

end ContFields

private lemma contFlow_component_eq_conditional {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ i, N i ≠ 0)
    (hγ : ∀ i, outflowRate N F i ≠ 0) (p q : Fin n → ℝ) (i : Fin n) :
    -p i * q i + ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j =
      (1 / N i) * ∑ j ∈ Finset.univ.erase i, (F i j * (p j * q j / outflowRate N F j) -
        F j i * (p i * q i / outflowRate N F i)) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, Finset.mul_sum]
  have hsecond : (1 / N i) * ((∑ j ∈ Finset.univ.erase i, F j i) * (p i * q i /
      outflowRate N F i)) = p i * q i := by
    rw [← mul_assoc, one_div_mul_eq_div, ← outflowRate_apply, mul_div_cancel₀ _ (hγ i)]
  have hfirst : (∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j) =
      ∑ j ∈ Finset.univ.erase i, (1 / N i) * (F i j * (p j * q j / outflowRate N F j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij := (Finset.ne_of_mem_erase hj).symm; have hNi := hN i; have hNj := hN j
    have hsumj : ∑ l ∈ Finset.univ.erase j, F l j ≠ 0 := fun h0 ↦ hγ j (by simp [h0])
    rw [routingWeight_of_ne F hij, outflowRate_apply]; field_simp
  rw [hfirst, hsecond]; ring

/-- Equivalence of the Bayes' rule conditional travel model and the reduced continuous-time
networked SEIR model when all sub-population sizes and outflow rates are nonzero. -/
theorem seirFlowContField_eq_conditional {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hγ : ∀ i, outflowRate N F i ≠ 0) :
    seirFlowContField N β σ δ F px z = seirConditionalFlowField N β σ δ F px z := by
  ext i <;> simp only [seirFlowContField_s, seirFlowContField_e, seirFlowContField_x,
    seirFlowContField_r, seirConditionalFlowField_s, seirConditionalFlowField_e,
    seirConditionalFlowField_x, seirConditionalFlowField_r, conditionalTravelProb_s,
    conditionalTravelProb_e, conditionalTravelProb_x, conditionalTravelProb_r] <;>
    first
    | linarith [contFlow_component_eq_conditional hN hγ (nonInfectedTravelProb N F px z) z.s i]
    | linarith [contFlow_component_eq_conditional hN hγ (nonInfectedTravelProb N F px z) z.e i]
    | linarith [contFlow_component_eq_conditional hN hγ px z.x i]
    | linarith [contFlow_component_eq_conditional hN hγ (nonInfectedTravelProb N F px z) z.r i]

/-- Per-node rate of change of total compartmental proportion under `seirFlowContField` equals
the net inflow divided by node population `N i`. -/
theorem nodeMass_seirFlowContField_eq_div_netFlow {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hm : ∀ i, nonInfectedMass z i ≠ 0 ∨ px i * z.x i = outflowRate N F i) (i : Fin n) :
    nodeMass (seirFlowContField N β σ δ F px z) i =
      (∑ j ∈ Finset.univ.erase i, (F i j - F j i)) / N i := by
  let pT := nonInfectedTravelProb N F px z
  have hlocal : ∀ m, pT m * (z.s m + z.e m + z.r m) + px m * z.x m = outflowRate N F m :=
    fun m ↦ nonInfectedTravelProb_weighted_sum_eq (hm m)
  have hsum : nodeMass (seirFlowContField N β σ δ F px z) i = -outflowRate N F i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * outflowRate N F j := by
    rw [Finset.sum_congr rfl fun j _ ↦ show (N j / N i) * routingWeight F i j *
        outflowRate N F j = (N j / N i) * routingWeight F i j * pT j * z.s j + (N j / N i) *
          routingWeight F i j * pT j * z.e j + (N j / N i) * routingWeight F i j * px j *
          z.x j + (N j / N i) * routingWeight F i j * pT j * z.r j by rw [← hlocal j]; ring]
    simp only [Finset.sum_add_distrib, nodeMass_apply, seirFlowContField_s,
      seirFlowContField_e, seirFlowContField_x, seirFlowContField_r]
    linarith [congrArg Neg.neg (hlocal i)]
  have hterm : ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * outflowRate N F j =
      (∑ j ∈ Finset.univ.erase i, F i j) / N i := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [flow_eq_outflowRate_mul_routingWeight_mul_pop (hN j) (fun l ↦ hF l j) (hdiag j)]; ring
  rw [hsum, outflowRate_apply, hterm, Finset.sum_sub_distrib, sub_div, neg_add_eq_sub]

/-- Total population-weighted compartmental conservation law for the continuous-time networked
SEIR model: `∑ i, N i * (ds_i + de_i + dx_i + dr_i) = 0`. -/
theorem weightedSum_seirFlowContField_eq_zero {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hm : ∀ i, nonInfectedMass z i ≠ 0 ∨ px i * z.x i = outflowRate N F i) :
    ∑ i : Fin n, N i * nodeMass (seirFlowContField N β σ δ F px z) i = 0 := by
  have hterm : ∀ i : Fin n, N i * nodeMass (seirFlowContField N β σ δ F px z) i =
      ∑ j ∈ Finset.univ.erase i, (F i j - F j i) := fun i ↦ by
    rw [nodeMass_seirFlowContField_eq_div_netFlow hN hF hdiag hm i, mul_div_cancel₀ _ (hN i)]
  simp_rw [hterm]; exact sum_erase_sub_eq_zero F

end ContinuousTimeModels

section DiscreteTimeModelAndAssumptions

variable {n : ℕ}

section DiscreteStep
variable (h : ℝ) (N β σ δ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (px : Fin n → ℝ)
  (z : PopulationProportions n)

/-- Single forward-Euler step of step size `h` for the discrete-time networked SEIR model. -/
noncomputable def seirFlowStep : PopulationProportions n :=
  let dz := seirFlowContField N β σ δ F px z
  { s := fun i ↦ z.s i + h * dz.s i, e := fun i ↦ z.e i + h * dz.e i
    x := fun i ↦ z.x i + h * dz.x i, r := fun i ↦ z.r i + h * dz.r i }
lemma seirFlowStep_def : seirFlowStep h N β σ δ F px z =
    let dz := seirFlowContField N β σ δ F px z
    ⟨fun i ↦ z.s i + h * dz.s i, fun i ↦ z.e i + h * dz.e i,
     fun i ↦ z.x i + h * dz.x i, fun i ↦ z.r i + h * dz.r i⟩ := rfl
@[simp, grind =] theorem seirFlowStep_s (i : Fin n) :
    (seirFlowStep h N β σ δ F px z).s i = z.s i + h * (-(β i * z.x i +
      nonInfectedTravelProb N F px z i) * z.s i + ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.s j) := rfl
@[simp, grind =] theorem seirFlowStep_e (i : Fin n) : (seirFlowStep h N β σ δ F px z).e i =
    z.e i + h * (β i * z.x i * z.s i - (σ i + nonInfectedTravelProb N F px z i) * z.e i +
      ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.e j) := rfl
@[simp, grind =] theorem seirFlowStep_x (i : Fin n) : (seirFlowStep h N β σ δ F px z).x i =
    z.x i + h * (σ i * z.e i - (δ i + px i) * z.x i + ∑ j ∈ Finset.univ.erase i,
      (N j / N i) * routingWeight F i j * px j * z.x j) := rfl
@[simp, grind =] theorem seirFlowStep_r (i : Fin n) : (seirFlowStep h N β σ δ F px z).r i =
    z.r i + h * (δ i * z.x i - nonInfectedTravelProb N F px z i * z.r i +
      ∑ j ∈ Finset.univ.erase i,
        (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.r j) := rfl

/-- Total compartmental mass at node `i` after one discrete Euler step. -/
theorem nodeMass_seirFlowStep (i : Fin n) :
    nodeMass (seirFlowStep h N β σ δ F px z) i =
      nodeMass z i + h * nodeMass (seirFlowContField N β σ δ F px z) i := by simp; ring

end DiscreteStep

section DiscreteTraj
variable (h : ℝ) (N : Fin n → ℝ) (β σ δ : ℕ → Fin n → ℝ)
  (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ) (z₀ : PopulationProportions n)

/-- Discrete-time networked SEIR trajectory `k ↦ z^k` generated by `seirFlowStep` from initial
state `z₀` under time-varying parameters `(β, σ, δ, F, px)`. -/
noncomputable def seirFlowTraj : ℕ → PopulationProportions n
  | 0 => z₀
  | k + 1 => seirFlowStep h N (β k) (σ k) (δ k) (F k) (px k) (seirFlowTraj k)
@[simp, grind =] theorem seirFlowTraj_zero : seirFlowTraj h N β σ δ F px z₀ 0 = z₀ := rfl
@[simp, grind =] theorem seirFlowTraj_succ (k : ℕ) :
    seirFlowTraj h N β σ δ F px z₀ (k + 1) =
      seirFlowStep h N (β k) (σ k) (δ k) (F k) (px k) (seirFlowTraj h N β σ δ F px z₀ k) := rfl

end DiscreteTraj

/-- Predicate stating that `z` lies in the unit probability simplex at every sub-population node:
all four compartments belong to `[0, 1]` and sum to `1`. -/
def IsSimplexState (z : PopulationProportions n) : Prop := ∀ i : Fin n,
  z.s i ∈ Set.Icc 0 1 ∧ z.e i ∈ Set.Icc 0 1 ∧ z.x i ∈ Set.Icc 0 1 ∧ z.r i ∈ Set.Icc 0 1 ∧
    nodeMass z i = 1
lemma isSimplexState_def (z : PopulationProportions n) : IsSimplexState z = ∀ i : Fin n,
    z.s i ∈ Set.Icc 0 1 ∧ z.e i ∈ Set.Icc 0 1 ∧ z.x i ∈ Set.Icc 0 1 ∧ z.r i ∈ Set.Icc 0 1 ∧
      nodeMass z i = 1 := rfl
@[simp, grind =] theorem isSimplexState_iff (z : PopulationProportions n) : IsSimplexState z ↔
    ∀ i : Fin n, z.s i ∈ Set.Icc 0 1 ∧ z.e i ∈ Set.Icc 0 1 ∧ z.x i ∈ Set.Icc 0 1 ∧
      z.r i ∈ Set.Icc 0 1 ∧ nodeMass z i = 1 := .rfl

/-- Every healthy equilibrium state with `α ∈ [0, 1]` is a simplex state. -/
theorem isSimplexState_healthyEquilibriumState {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsSimplexState (healthyEquilibriumState (n := n) α) := fun i ↦
  ⟨hα, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩, nodeMass_healthyEquilibriumState α i⟩

/-- Flow conservation predicate: at every time step `k` and node `i`, total inflow into `i`
equals total outflow from `i`. -/
def IsFlowBalanced (F : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ k : ℕ, ∀ i : Fin n,
  ∑ j ∈ Finset.univ.erase i, F k i j = ∑ j ∈ Finset.univ.erase i, F k j i
lemma isFlowBalanced_def (F : ℕ → Matrix (Fin n) (Fin n) ℝ) : IsFlowBalanced F = ∀ k : ℕ,
    ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, F k i j = ∑ j ∈ Finset.univ.erase i, F k j i := rfl
@[simp, grind =] theorem isFlowBalanced_iff (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsFlowBalanced F ↔ ∀ k : ℕ, ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, F k i j = ∑ j ∈ Finset.univ.erase i, F k j i := .rfl

section ParamAssumptions
variable (h : ℝ) (N : Fin n → ℝ) (β σ δ : ℕ → Fin n → ℝ)
  (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ) (z₀ : PopulationProportions n)

/-- Literal parameter inequalities from the source preprint for step size `h`, epidemiological
rates `(β, σ, δ)`, and non-infected travel rates `p_i^{T,k}`. -/
def IsPaperParamAssump : Prop := let z := seirFlowTraj h N β σ δ F px z₀
  ∀ k i, let pT := nonInfectedTravelProb N (F k) (px k) (z k)
    0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i ∧ h * β k i ∈ Set.Ioc 0 1 ∧ h * δ k i ∈ Set.Ioc 0 1 ∧
    h * σ k i ∈ Set.Ioc 0 1 ∧ h * (β k i + pT i) ≤ 1 ∧ h * (σ k i + pT i) ≤ 1 ∧
    h * (δ k i + pT i) ≤ 1
lemma isPaperParamAssump_def : IsPaperParamAssump h N β σ δ F px z₀ =
    (let z := seirFlowTraj h N β σ δ F px z₀; ∀ k i,
      let pT := nonInfectedTravelProb N (F k) (px k) (z k); 0 < β k i ∧ 0 < δ k i ∧
      0 < σ k i ∧ h * β k i ∈ Set.Ioc 0 1 ∧ h * δ k i ∈ Set.Ioc 0 1 ∧
      h * σ k i ∈ Set.Ioc 0 1 ∧ h * (β k i + pT i) ≤ 1 ∧ h * (σ k i + pT i) ≤ 1 ∧
      h * (δ k i + pT i) ≤ 1) := rfl
@[simp, grind =] theorem isPaperParamAssump_iff : IsPaperParamAssump h N β σ δ F px z₀ ↔
    (let z := seirFlowTraj h N β σ δ F px z₀; ∀ k i,
      let pT := nonInfectedTravelProb N (F k) (px k) (z k); 0 < β k i ∧ 0 < δ k i ∧
      0 < σ k i ∧ h * β k i ∈ Set.Ioc 0 1 ∧ h * δ k i ∈ Set.Ioc 0 1 ∧
      h * σ k i ∈ Set.Ioc 0 1 ∧ h * (β k i + pT i) ≤ 1 ∧ h * (σ k i + pT i) ≤ 1 ∧
      h * (δ k i + pT i) ≤ 1) := .rfl

/-- Well-posed parameter predicate supplementing `IsPaperParamAssump` with standing positivity
and non-negativity assumptions on `h`, `N`, `F`, `px`, the infected step bound
`h * (δ k i + px k i) ≤ 1`, and travel-rate feasibility `px k i * (z k).x i ≤ γ_i^k`. -/
def IsWellPosedParams : Prop := let z := seirFlowTraj h N β σ δ F px z₀
  0 < h ∧ (∀ i, 0 < N i) ∧ (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧
    (∀ k i, px k i ∈ Set.Icc 0 1) ∧ IsPaperParamAssump h N β σ δ F px z₀ ∧ ∀ k i,
    h * (δ k i + px k i) ≤ 1 ∧ px k i * (z k).x i ≤ outflowRate N (F k) i ∧
    (nonInfectedMass (z k) i = 0 → px k i * (z k).x i = outflowRate N (F k) i)
lemma isWellPosedParams_def : IsWellPosedParams h N β σ δ F px z₀ =
    (let z := seirFlowTraj h N β σ δ F px z₀; 0 < h ∧ (∀ i, 0 < N i) ∧
      (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧ (∀ k i, px k i ∈ Set.Icc 0 1) ∧
      IsPaperParamAssump h N β σ δ F px z₀ ∧ ∀ k i, h * (δ k i + px k i) ≤ 1 ∧
      px k i * (z k).x i ≤ outflowRate N (F k) i ∧
      (nonInfectedMass (z k) i = 0 → px k i * (z k).x i = outflowRate N (F k) i)) := rfl
@[simp, grind =] theorem isWellPosedParams_iff : IsWellPosedParams h N β σ δ F px z₀ ↔
    (let z := seirFlowTraj h N β σ δ F px z₀; 0 < h ∧ (∀ i, 0 < N i) ∧
      (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧ (∀ k i, px k i ∈ Set.Icc 0 1) ∧
      IsPaperParamAssump h N β σ δ F px z₀ ∧ ∀ k i, h * (δ k i + px k i) ≤ 1 ∧
      px k i * (z k).x i ≤ outflowRate N (F k) i ∧
      (nonInfectedMass (z k) i = 0 → px k i * (z k).x i = outflowRate N (F k) i)) := .rfl

end ParamAssumptions

private lemma euler_coord_nonneg (h z0 c prod inflow : ℝ)
    (hh : 0 ≤ h) (hz0 : 0 ≤ z0) (hc : h * c ≤ 1) (hprod : 0 ≤ prod) (hinflow : 0 ≤ inflow) :
    0 ≤ z0 + h * (-c * z0 + prod + inflow) := by
  nlinarith [mul_nonneg hh hprod, mul_nonneg hh hinflow]

private lemma isSimplexState_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hbal : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j = ∑ j ∈ Finset.univ.erase i, F j i)
    (hpx : ∀ i, px i ∈ Set.Icc 0 1)
    (hstep : ∀ i, 0 < β i ∧ 0 < δ i ∧ 0 < σ i ∧
      h * (β i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (σ i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (δ i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (δ i + px i) ≤ 1 ∧ px i * z.x i ≤ outflowRate N F i ∧
      (nonInfectedMass z i = 0 → px i * z.x i = outflowRate N F i))
    (hz : IsSimplexState z) : IsSimplexState (seirFlowStep h N β σ δ F px z) := by
  intro i; obtain ⟨hβ, hδ, hσ, hhs, hhe, hhr, hhx, _, _⟩ := hstep i
  obtain ⟨hsi, hei, hxi, hri, hmassi⟩ := hz i
  have hpT_nn : ∀ m, 0 ≤ nonInfectedTravelProb N F px z m := fun m ↦ nonInfectedTravelProb_nonneg
    (hstep m).2.2.2.2.2.2.2.1 (by simp; linarith [(hz m).1.1, (hz m).2.1.1, (hz m).2.2.2.1.1])
  have hinflow_nn : ∀ p q : Fin n → ℝ, (∀ m, 0 ≤ p m) → (∀ m, 0 ≤ q m) → 0 ≤
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j := fun p q hp hq ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hN j).le
      (hN i).le) (routingWeight_nonneg fun l _ ↦ hF l j)) (hp j)) (hq j)
  have hs_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).s i := by
    have hle : β i * z.x i ≤ β i := mul_le_of_le_one_right hβ.le hxi.2
    simpa [seirFlowStep_s] using euler_coord_nonneg h (z.s i)
      (β i * z.x i + nonInfectedTravelProb N F px z i) 0 _ hh.le hsi.1 (by nlinarith) le_rfl
      (hinflow_nn (nonInfectedTravelProb N F px z) z.s hpT_nn fun m ↦ (hz m).1.1)
  have he_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).e i := by
    rw [seirFlowStep_e]; linarith [euler_coord_nonneg h (z.e i)
      (σ i + nonInfectedTravelProb N F px z i) (β i * z.x i * z.s i) _ hh.le hei.1 hhe
      (mul_nonneg (mul_nonneg hβ.le hxi.1) hsi.1)
      (hinflow_nn (nonInfectedTravelProb N F px z) z.e hpT_nn fun m ↦ (hz m).2.1.1)]
  have hx_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).x i := by
    rw [seirFlowStep_x]; linarith [euler_coord_nonneg h (z.x i) (δ i + px i) (σ i * z.e i) _
      hh.le hxi.1 hhx (mul_nonneg hσ.le hei.1)
      (hinflow_nn px z.x (fun m ↦ (hpx m).1) fun m ↦ (hz m).2.2.1.1)]
  have hr_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).r i := by
    rw [seirFlowStep_r]; linarith [euler_coord_nonneg h (z.r i) (nonInfectedTravelProb N F px z i)
      (δ i * z.x i) _ hh.le hri.1 (by linarith [mul_nonneg hh.le hδ.le])
      (mul_nonneg hδ.le hxi.1)
      (hinflow_nn (nonInfectedTravelProb N F px z) z.r hpT_nn fun m ↦ (hz m).2.2.2.1.1)]
  have hmass_next : nodeMass (seirFlowStep h N β σ δ F px z) i = 1 := by
    rw [nodeMass_seirFlowStep, hmassi, nodeMass_seirFlowContField_eq_div_netFlow
      (fun m ↦ (hN m).ne') hF hdiag (fun m ↦ Classical.em (nonInfectedMass z m = 0)
        |>.symm.imp_right (hstep m).2.2.2.2.2.2.2.2) i, Finset.sum_sub_distrib, hbal i,
      sub_self, zero_div, mul_zero, add_zero]
  rw [nodeMass_apply] at hmass_next
  exact ⟨⟨hs_nn, by linarith⟩, ⟨he_nn, by linarith⟩,
    ⟨hx_nn, by linarith⟩, ⟨hr_nn, by linarith⟩, hmass_next⟩

/-- Forward invariance of the probability simplex along `seirFlowTraj` under balanced flows
and well-posed parameters. -/
theorem isSimplexState_seirFlowTraj {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n}
    (hbal : IsFlowBalanced F) (hwp : IsWellPosedParams h N β σ δ F px z₀)
    (hz₀ : IsSimplexState z₀) (k : ℕ) :
    IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) := by
  obtain ⟨hh, hN, hF, hdiag, hpx, hpaper, hextra⟩ := hwp
  induction k with
  | zero => exact hz₀
  | @succ k ih =>
    rw [seirFlowTraj_succ]
    exact isSimplexState_seirFlowStep hh hN (hF k) (hdiag k) (hbal k) (hpx k) (fun i ↦
      ⟨(hpaper k i).1, (hpaper k i).2.1, (hpaper k i).2.2.1, (hpaper k i).2.2.2.2.2.2.1,
        (hpaper k i).2.2.2.2.2.2.2.1, (hpaper k i).2.2.2.2.2.2.2.2, hextra k i⟩) ih

/-- Uniform $K$-strong connectivity of the time-varying travel network: `1 ≤ K` and every
sliding window `[k, k + K)` of positive-outflow routing arcs spans a strongly connected
digraph. -/
def IsKStronglyConnectedNetwork (N : Fin n → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) : Prop := 1 ≤ K ∧ ∀ k : ℕ, (Digraph.ofArcSet {p : Fin n × Fin n | p.2 ≠ p.1 ∧
  ∃ t ∈ Finset.Ico k (k + K), 0 < routingWeight (F t) p.2 p.1 ∧
    0 < outflowRate N (F t) p.1}).IsStronglyConnected
lemma isKStronglyConnectedNetwork_def (N : Fin n → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) : IsKStronglyConnectedNetwork N F K = (1 ≤ K ∧ ∀ k : ℕ, (Digraph.ofArcSet
    {p : Fin n × Fin n | p.2 ≠ p.1 ∧ ∃ t ∈ Finset.Ico k (k + K),
      0 < routingWeight (F t) p.2 p.1 ∧ 0 < outflowRate N (F t) p.1}).IsStronglyConnected) := rfl
@[simp, grind =] theorem isKStronglyConnectedNetwork_iff (N : Fin n → ℝ)
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ) : IsKStronglyConnectedNetwork N F K ↔ (1 ≤ K ∧
    ∀ k : ℕ, (Digraph.ofArcSet {p : Fin n × Fin n | p.2 ≠ p.1 ∧ ∃ t ∈ Finset.Ico k (k + K),
      0 < routingWeight (F t) p.2 p.1 ∧ 0 < outflowRate N (F t) p.1}).IsStronglyConnected) := .rfl

/-- Characterization of `IsKStronglyConnectedNetwork` directly in terms of positive off-diagonal
flow entries `0 < F t i j` when node populations are positive and flows are non-negative. -/
theorem isKStronglyConnectedNetwork_iff_pos_flow {N : Fin n → ℝ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {K : ℕ}
    (hN : ∀ i, 0 < N i) (hF : ∀ t i j, 0 ≤ F t i j) :
    IsKStronglyConnectedNetwork N F K ↔
      1 ≤ K ∧ ∀ k : ℕ, (Digraph.ofArcSet {p : Fin n × Fin n | p.2 ≠ p.1 ∧
        ∃ t ∈ Finset.Ico k (k + K), 0 < F t p.2 p.1}).IsStronglyConnected := by
  have harc : ∀ k : ℕ,
      {p : Fin n × Fin n | p.2 ≠ p.1 ∧ ∃ t ∈ Finset.Ico k (k + K),
        0 < routingWeight (F t) p.2 p.1 ∧ 0 < outflowRate N (F t) p.1} =
      {p : Fin n × Fin n | p.2 ≠ p.1 ∧ ∃ t ∈ Finset.Ico k (k + K), 0 < F t p.2 p.1} := by
    intro k; ext ⟨j, i⟩; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hij ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [routingWeight_of_ne (F t) hij, outflowRate_apply]
    refine ⟨fun ⟨hw, _⟩ ↦ (div_pos_iff.mp hw).elim And.left fun ⟨hn, _⟩ ↦
      absurd hn (not_lt.mpr (hF t i j)), fun hpos ↦ ?_⟩
    have hsum : 0 < ∑ l ∈ Finset.univ.erase j, F t l j := lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun l _ ↦ hF t l j) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    exact ⟨div_pos hpos hsum, div_pos hsum (hN j)⟩
  simp only [isKStronglyConnectedNetwork_iff, harc]

/-- Joint non-vacuity witness showing that `IsSimplexState`, `IsFlowBalanced`,
`IsWellPosedParams`, and `IsKStronglyConnectedNetwork` are simultaneously satisfied on a
non-equilibrium `2`-node epidemic network. -/
theorem exists_wellPosed_stronglyConnected_network :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      IsSimplexState z₀ ∧ IsFlowBalanced F ∧
        IsWellPosedParams h N β σ δ F px z₀ ∧ IsKStronglyConnectedNetwork N F 1 := by
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 2, 1 / 2], e := ![1 / 4, 0], x := ![1 / 4, 0], r := ![0, 1 / 2] }
  have hz₀ : IsSimplexState z₀ := fun i ↦ by fin_cases i <;> simp [z₀] <;> norm_num
  have hbal : IsFlowBalanced F := fun k i ↦ by fin_cases i <;> simp [F]
  have hF : ∀ k i j, 0 ≤ F k i j := fun k i j ↦ by fin_cases i <;> fin_cases j <;> simp [F]
  have hγ : ∀ k i, outflowRate (fun _ ↦ 10) (F k) i = 1 / 10 := fun k i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F]
  have hstep : ∀ (k : ℕ) (z : PopulationProportions 2), IsSimplexState z →
      (∀ i, (1 / 2 : ℝ) * (1 / 2 + nonInfectedTravelProb (fun _ ↦ 10) (F k) (fun _ ↦ 1 / 10)
        z i) ≤ 1) ∧ (∀ i, (1 / 10 : ℝ) * z.x i ≤ outflowRate (fun _ ↦ 10) (F k) i) ∧
      (∀ i, nonInfectedMass z i = 0 → (1 / 10 : ℝ) * z.x i =
        outflowRate (fun _ ↦ 10) (F k) i) := fun k z hz ↦ by
    have hpT : ∀ i, nonInfectedTravelProb (fun _ ↦ 10) (F k) (fun _ ↦ 1 / 10) z i ≤ 1 / 10 := by
      intro i; rw [nonInfectedTravelProb_apply, hγ k i]
      by_cases hm0 : nonInfectedMass z i = 0
      · rw [hm0, div_zero]; norm_num
      · rw [show (1 / 10 : ℝ) - (1 / 10) * z.x i = (1 / 10) * nonInfectedMass z i by
          linarith [nonInfectedMass_add_x z i, (hz i).2.2.2.2], mul_div_cancel_right₀ _ hm0]
    refine ⟨fun i ↦ by linarith [hpT i], fun i ↦ by rw [hγ k i]; linarith [(hz i).2.2.1.2],
      fun i hm0 ↦ by rw [hγ k i, show z.x i = 1 by
        linarith [nonInfectedMass_add_x z i, (hz i).2.2.2.2]]; norm_num⟩
  have htraj : ∀ k : ℕ, IsSimplexState (seirFlowTraj (1 / 2) (fun _ ↦ 10) (fun _ _ ↦ 1 / 2)
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) F (fun _ _ ↦ 1 / 10) z₀ k) := fun k ↦ by
    induction k with | zero => exact hz₀ | @succ k ih =>
      rw [seirFlowTraj_succ]; obtain ⟨hp_bd, hle, hzero⟩ := hstep k _ ih
      exact isSimplexState_seirFlowStep (by norm_num) (fun _ ↦ by norm_num) (hF k)
        (fun i ↦ by simp [F]) (hbal k) (fun _ ↦ by norm_num) (fun i ↦ ⟨by norm_num, by norm_num,
          by norm_num, hp_bd i, hp_bd i, hp_bd i, by norm_num, hle i, hzero i⟩) ih
  refine ⟨1 / 2, fun _ ↦ 10, fun _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2, F,
    fun _ _ ↦ 1 / 10, z₀, hz₀, hbal, ⟨by norm_num, fun _ ↦ by norm_num, hF, fun _ i ↦ by simp [F],
      fun _ _ ↦ by norm_num, fun k i ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, (hstep k _ (htraj k)).1 i, (hstep k _ (htraj k)).1 i,
        (hstep k _ (htraj k)).1 i⟩, fun k i ↦ ⟨by norm_num, (hstep k _ (htraj k)).2.1 i,
        (hstep k _ (htraj k)).2.2 i⟩⟩, ?_⟩
  rw [isKStronglyConnectedNetwork_iff_pos_flow (fun _ ↦ by norm_num) hF]
  refine ⟨le_rfl, fun k u v ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first
    | exact .refl
    | exact .single ⟨by decide, k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩, by simp [F]⟩

end DiscreteTimeModelAndAssumptions

end Papers.arxiv_2104_07600
