module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import PaperLib.Combinatorics.Network.MultiCommodity
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Arc-Flow and Path-Based Formulations for Network Design with Service Requirements

This module formalizes Section 2.1, Section 2.2, Observation 1 (`obs:integrality`), the
branch-and-price arc-fixing rules (Section 3.2), and variable-count bounds for Network Design with
Service Requirements (NDSR) from `arXiv:2107.01101v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_01101.NDSRInstance`: directed graph without parallel arcs, commodities
  `(s^k, t^k)`, activation costs `F_a`, flow costs `c_a^k`, metric weights `w_a^{km}`, and limits
  `W^{km}`.
* `Papers.arxiv_2107_01101.NDSRInstance.Arc`,
  `Papers.arxiv_2107_01101.NDSRInstance.FeasiblePath`:
  arcs and metric-feasible simple `s^k`–`t^k` paths.
* `Papers.arxiv_2107_01101.NDSRInstance.IsArcLPFeasible`,
  `Papers.arxiv_2107_01101.NDSRInstance.IsArcILPFeasible`: arc-flow LP and ILP formulations.
* `Papers.arxiv_2107_01101.NDSRInstance.IsPathLPFeasible`,
  `Papers.arxiv_2107_01101.NDSRInstance.IsPathSemiRelaxedFeasible`,
  `Papers.arxiv_2107_01101.NDSRInstance.IsPathILPFeasible`: path-based LP, semi-relaxed, and
  ILP formulations.
* `Papers.arxiv_2107_01101.NDSRInstance.IsPathSemiRelaxedFeasible.exists_isPathILPFeasible_le`
  and `Papers.arxiv_2107_01101.NDSRInstance.exists_isPathILPFeasible_optimal_semiRelaxed`:
  Observation 1 (`obs:integrality`) rounding and unconditional optimal integer attainment for the
  semi-relaxed path model.
* `Papers.arxiv_2107_01101.NDSRInstance.IsPathILPFeasible.to_isArcILPFeasible` and
  `Papers.arxiv_2107_01101.NDSRInstance.exists_isPathILPFeasible_of_isArcILPFeasible`: ILP
  equivalence between the arc-flow and path-based models under nonnegative flow costs and weights.
* `Papers.arxiv_2107_01101.NDSRInstance.branch_zero_iff_deleteArc`,
  `Papers.arxiv_2107_01101.NDSRInstance.branch_one_ilp_iff`: branching rules on `z_a`.
* `Papers.arxiv_2107_01101.NDSRInstance.card_feasiblePaths_le_two_pow_card_arc`,
  `Papers.arxiv_2107_01101.completeDigraph_pathCount_ge_factorial`, and
  `Papers.arxiv_2107_01101.erratum1_complete_digraph_exceeds_exp`: upper bound
  `2^{|\mathcal{A}|}` and super-exponential `(n - 2)!` lower bound refuting `O(2^{|\mathcal{V}|})`.

## Source correspondence

* Section 2 (lines 358–390): `NDSRInstance`.
* Section 2.1, eqs. (1a)–(1f): `arcObj`, `IsArcFlowConserved`, `IsArcLPFeasible`,
  `IsArcILPFeasible`, `arcVarCount_eq`, `arcConstraintCount_eq`.
* Section 2.2, eqs. (2a)–(2e): `IsPathFeasible`, `FeasiblePath`, `pathObj`, `IsPathLPFeasible`,
  `IsPathSemiRelaxedFeasible`, `IsPathILPFeasible`, `pathConstraintCount_eq`.
* Observation 1 (`obs:integrality`): `IsPathSemiRelaxedFeasible.exists_isPathILPFeasible_le`,
  `IsPathSemiRelaxedFeasible.exists_optimal_isPathILPFeasible`,
  `exists_isPathILPFeasible_optimal_semiRelaxed`.
* Section 3.2 (lines 897–901): `deleteArc`, `branch_zero_iff_deleteArc`, `branch_one_ilp_iff`.

## Formalization Notes

* Line 526 claims the path-based formulation has `O(2^{|\mathcal{V}|})` variables; on complete
  loopless digraphs on `n ≥ 2` vertices it has at least `(n - 2)!` variables, exceeding `C * 2^n`
  for every `C` (`erratum1_complete_digraph_exceeds_exp`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset

/-- An instance of Network Design with Service Requirements (NDSR) on vertex type `V`, commodity
type `K`, and metric type `M`. The directed graph `graph : Digraph V` has at most one arc per
ordered pair of vertices. -/
@[ext]
structure NDSRInstance (V K M : Type*) where
  /-- Underlying directed graph `G = (\mathcal{V}, \mathcal{A})`. -/
  graph : Digraph V
  /-- Source node `s^k` for each commodity `k`. -/
  source : K → V
  /-- Sink node `t^k` for each commodity `k`. -/
  sink : K → V
  /-- Arc activation cost `F_a`. -/
  activationCost : TauCeti.Assignment graph.AdjHom ℝ
  /-- Flow cost `c_a^k` of commodity `k` on arc `a`. -/
  flowCost : K → TauCeti.Assignment graph.AdjHom ℝ
  /-- Weight `w_a^{km}` of commodity `k` and metric `m` on arc `a`. -/
  weight : K → M → TauCeti.Assignment graph.AdjHom ℝ
  /-- End-to-end service upper limit `W^{km}`. -/
  limit : K → M → ℝ

namespace NDSRInstance

section BasicTypes

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- The type of directed arcs `a = (u, v) \in \mathcal{A}` of `I`. -/
abbrev Arc : Type _ := Σ u v : V, I.graph.AdjHom u v

/-- Bundle an adjacency arrow `e : I.graph.AdjHom u v` as an `I.Arc`. -/
def toArc {u v : V} (e : I.graph.AdjHom u v) : I.Arc := ⟨u, v, e⟩

lemma toArc_def {u v : V} (e : I.graph.AdjHom u v) : I.toArc e = ⟨u, v, e⟩ := rfl

@[simp]
lemma toArc_fst {u v : V} (e : I.graph.AdjHom u v) : (I.toArc e).1 = u := rfl

@[simp]
lemma toArc_snd_fst {u v : V} (e : I.graph.AdjHom u v) : (I.toArc e).2.1 = v := rfl

@[simp]
lemma toArc_snd_snd {u v : V} (e : I.graph.AdjHom u v) : (I.toArc e).2.2 = e := rfl

/-- A simple `s^k`–`t^k` path `p` is feasible for commodity `k` if its total weight under every
metric `m` does not exceed `I.limit k m`. -/
def IsPathFeasible (k : K) (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    Prop :=
  ∀ m : M, TauCeti.walkCost (I.weight k m) p.1 ≤ I.limit k m

lemma isPathFeasible_def (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.IsPathFeasible k p ↔ ∀ m : M, TauCeti.walkCost (I.weight k m) p.1 ≤ I.limit k m :=
  Iff.rfl

/-- The type of feasible simple `s^k`–`t^k` paths `\mathcal{P}^k` for commodity `k`. -/
abbrev FeasiblePath (k : K) : Type _ :=
  {p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k) // I.IsPathFeasible k p}

/-- Decidable equality on feasible paths when vertex equality is decidable. -/
instance instDecidableEqFeasiblePath [DecidableEq V] (k : K) : DecidableEq (I.FeasiblePath k) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.1.1.vertices = p₂.1.1.vertices)
    ⟨fun h ↦ Subtype.ext (Subtype.ext (TauCeti.ArrowWalk.vertices_injective h)),
      fun h ↦ congrArg (fun p : I.FeasiblePath k ↦ p.1.1.vertices) h⟩

/-- Flow cost `c_p = \sum_{a \in p} c_a^k` of a feasible path `p` for commodity `k`. -/
def pathFlowCost (k : K) (p : I.FeasiblePath k) : ℝ :=
  TauCeti.walkCost (I.flowCost k) p.1.1

lemma pathFlowCost_def (k : K) (p : I.FeasiblePath k) :
    I.pathFlowCost k p = TauCeti.walkCost (I.flowCost k) p.1.1 := rfl

/-- The finite set `\mathcal{P}^k` of feasible simple `s^k`–`t^k` paths for commodity `k`. -/
noncomputable def feasiblePaths [Finite V] (k : K) : Finset (I.FeasiblePath k) :=
  @Finset.univ (I.FeasiblePath k) (Fintype.ofFinite (I.FeasiblePath k))

lemma feasiblePaths_def [Finite V] (k : K) :
    I.feasiblePaths k = @Finset.univ (I.FeasiblePath k) (Fintype.ofFinite (I.FeasiblePath k)) :=
  rfl

@[simp]
lemma mem_feasiblePaths [Finite V] (k : K) (p : I.FeasiblePath k) : p ∈ I.feasiblePaths k :=
  @Finset.mem_univ (I.FeasiblePath k) (Fintype.ofFinite (I.FeasiblePath k)) p

/-- Extend a feasible-path vector `x` by zero to all simple paths of commodity `k`. -/
noncomputable def toSimplePathFlow (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) : ℝ := by
  classical
  exact if h : I.IsPathFeasible k p then x k ⟨p, h⟩ else 0

lemma toSimplePathFlow_def (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.toSimplePathFlow x k p =
      (by classical exact if h : I.IsPathFeasible k p then x k ⟨p, h⟩ else 0) :=
  rfl

@[simp]
lemma toSimplePathFlow_of_feasible (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    {p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)} (hp : I.IsPathFeasible k p) :
    I.toSimplePathFlow x k p = x k ⟨p, hp⟩ := by
  classical simp [toSimplePathFlow_def, hp]

@[simp]
lemma toSimplePathFlow_of_not_feasible (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    {p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)}
    (hp : ¬I.IsPathFeasible k p) :
    I.toSimplePathFlow x k p = 0 := by
  classical simp [toSimplePathFlow_def, hp]

/-- Project a path-based flow `x` to per-commodity arc flows
`y_a^k = \sum_{p \in \mathcal{P}^k : a \in p} x_p`. -/
noncomputable def toArcFlow [Finite V] (x : ∀ k, I.FeasiblePath k → ℝ) (k : K) :
    TauCeti.Assignment I.graph.AdjHom ℝ :=
  TauCeti.pathFlowToArc (I.toSimplePathFlow x) k

lemma toArcFlow_def [Finite V] (x : ∀ k, I.FeasiblePath k → ℝ) (k : K) :
    I.toArcFlow x k = TauCeti.pathFlowToArc (I.toSimplePathFlow x) k := rfl

end BasicTypes

section ArcFormulation

variable {V K M : Type*} [Fintype V] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]

/-- Total objective of the arc-flow formulation:
`\sum_{a \in \mathcal{A}} F_a z_a + \sum_{k \in \mathcal{K}} \sum_{a \in \mathcal{A}} c_a^k y_a^k`.
-/
def arcObj [Fintype K] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : ℝ :=
  TauCeti.assignmentCost I.activationCost z + ∑ k : K, TauCeti.assignmentCost (I.flowCost k) (y k)

lemma arcObj_def [Fintype K] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.arcObj z y =
      TauCeti.assignmentCost I.activationCost z +
        ∑ k : K, TauCeti.assignmentCost (I.flowCost k) (y k) := rfl

/-- Flow conservation at every commodity and node for the arc-flow variables `y`. -/
def IsArcFlowConserved [DecidableEq V] (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : Prop :=
  ∀ k v, TauCeti.outflowAt (y k) v - TauCeti.inflowAt (y k) v =
    (if v = I.source k then (1 : ℝ) else 0) - (if v = I.sink k then 1 else 0)

lemma isArcFlowConserved_def [DecidableEq V] (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.IsArcFlowConserved y ↔
      ∀ k v, TauCeti.outflowAt (y k) v - TauCeti.inflowAt (y k) v =
        (if v = I.source k then (1 : ℝ) else 0) - (if v = I.sink k then 1 else 0) :=
  Iff.rfl

/-- Arc-flow conservation expressed via `TauCeti.excessAt`. -/
lemma isArcFlowConserved_iff_excessAt [DecidableEq V]
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.IsArcFlowConserved y ↔
      ∀ k v, TauCeti.excessAt (y k) v =
        (if v = I.sink k then (1 : ℝ) else 0) - (if v = I.source k then 1 else 0) := by
  refine forall₂_congr fun k v ↦ ?_
  rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt]
  constructor <;> intro h <;> linarith

/-- Feasibility in the linear relaxation of the arc-flow formulation with `0 ≤ z_a ≤ 1` and
`0 ≤ y_a^k ≤ 1`. -/
def IsArcLPFeasible [DecidableEq V] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : Prop :=
  I.IsArcFlowConserved y ∧
    (∀ k m, TauCeti.assignmentCost (I.weight k m) (y k) ≤ I.limit k m) ∧
    (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a ≤ z a) ∧
    (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ z a ∧ z a ≤ 1) ∧
    (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ y k a ∧ y k a ≤ 1)

lemma isArcLPFeasible_def [DecidableEq V] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.IsArcLPFeasible z y ↔
      I.IsArcFlowConserved y ∧
        (∀ k m, TauCeti.assignmentCost (I.weight k m) (y k) ≤ I.limit k m) ∧
        (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a ≤ z a) ∧
        (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ z a ∧ z a ≤ 1) ∧
        (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ y k a ∧ y k a ≤ 1) :=
  Iff.rfl

/-- Integer feasibility in the arc-flow formulation with binary `z_a` and `y_a^k`. -/
def IsArcILPFeasible [DecidableEq V] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : Prop :=
  I.IsArcFlowConserved y ∧
    (∀ k m, TauCeti.assignmentCost (I.weight k m) (y k) ≤ I.limit k m) ∧
    (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a ≤ z a) ∧
    (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
    (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a = 0 ∨ y k a = 1)

lemma isArcILPFeasible_def [DecidableEq V] (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.IsArcILPFeasible z y ↔
      I.IsArcFlowConserved y ∧
        (∀ k m, TauCeti.assignmentCost (I.weight k m) (y k) ≤ I.limit k m) ∧
        (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a ≤ z a) ∧
        (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
        (∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v), y k a = 0 ∨ y k a = 1) :=
  Iff.rfl

lemma IsArcILPFeasible.to_isArcLPFeasible [DecidableEq V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {y : K → TauCeti.Assignment I.graph.AdjHom ℝ}
    (h : I.IsArcILPFeasible z y) : I.IsArcLPFeasible z y :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun _ _ a ↦ (h.2.2.2.1 a).elim (fun ha ↦ ⟨ha.ge, by linarith⟩) (fun ha ↦ ⟨by linarith, ha.le⟩),
    fun k _ _ a ↦ (h.2.2.2.2 k a).elim (fun ha ↦ ⟨ha.ge, by linarith⟩)
      (fun ha ↦ ⟨by linarith, ha.le⟩)⟩

end ArcFormulation

section PathObj

variable {V K M : Type*} [Fintype V] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]

/-- Total objective of the path-based formulation:
`\sum_{a \in \mathcal{A}} F_a z_a + \sum_{k \in \mathcal{K}} \sum_{p \in \mathcal{P}^k} c_p x_p`.
-/
noncomputable def pathObj [Fintype K]
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) : ℝ :=
  TauCeti.assignmentCost I.activationCost z +
    ∑ k : K, ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p

lemma pathObj_def [Fintype K]
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.pathObj z x =
      TauCeti.assignmentCost I.activationCost z +
        ∑ k : K, ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p := rfl

end PathObj

section PathFormulation

variable {V K M : Type*} [Finite V] (I : NDSRInstance V K M)

/-- Linking constraint of the path-based formulation:
`z_a - \sum_{p \in \mathcal{P}^k : a \in p} x_p ≥ 0`. -/
noncomputable def IsPathLinking (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) : Prop := by
  classical
  exact ∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v),
    ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x k p ≤ z a

lemma isPathLinking_def (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.IsPathLinking z x ↔
      ∀ k ⦃u v : V⦄ (a : I.graph.AdjHom u v),
        (by classical
          exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x k p) ≤
          z a := by
  classical rfl

/-- Commodity path convexity constraint: `\sum_{p \in \mathcal{P}^k} x_p = 1`. -/
noncomputable def IsPathDemandMet (x : ∀ k, I.FeasiblePath k → ℝ) : Prop :=
  ∀ k : K, ∑ p ∈ I.feasiblePaths k, x k p = 1

lemma isPathDemandMet_def (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.IsPathDemandMet x ↔ ∀ k : K, ∑ p ∈ I.feasiblePaths k, x k p = 1 := Iff.rfl

/-- Feasibility in the linear relaxation of the path-based formulation. -/
def IsPathLPFeasible (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) : Prop :=
  I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
    (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ z a ∧ z a ≤ 1) ∧
    (∀ k (p : I.FeasiblePath k), 0 ≤ x k p ∧ x k p ≤ 1)

lemma isPathLPFeasible_def (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.IsPathLPFeasible z x ↔
      I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
        (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), 0 ≤ z a ∧ z a ≤ 1) ∧
        (∀ k (p : I.FeasiblePath k), 0 ≤ x k p ∧ x k p ≤ 1) :=
  Iff.rfl

/-- Feasibility in the semi-relaxed path-based formulation (binary `z_a` and continuous
`x_p \in [0, 1]`). -/
def IsPathSemiRelaxedFeasible (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) : Prop :=
  I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
    (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
    (∀ k (p : I.FeasiblePath k), 0 ≤ x k p ∧ x k p ≤ 1)

lemma isPathSemiRelaxedFeasible_def (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.IsPathSemiRelaxedFeasible z x ↔
      I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
        (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
        (∀ k (p : I.FeasiblePath k), 0 ≤ x k p ∧ x k p ≤ 1) :=
  Iff.rfl

/-- Integer feasibility in the path-based formulation with binary `z_a` and `x_p`. -/
def IsPathILPFeasible (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) : Prop :=
  I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
    (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
    (∀ k (p : I.FeasiblePath k), x k p = 0 ∨ x k p = 1)

lemma isPathILPFeasible_def (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.IsPathILPFeasible z x ↔
      I.IsPathLinking z x ∧ I.IsPathDemandMet x ∧
        (∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1) ∧
        (∀ k (p : I.FeasiblePath k), x k p = 0 ∨ x k p = 1) :=
  Iff.rfl

lemma IsPathILPFeasible.to_isPathSemiRelaxedFeasible {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (h : I.IsPathILPFeasible z x) :
    I.IsPathSemiRelaxedFeasible z x :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun k p ↦ (h.2.2.2 k p).elim (fun hp ↦ ⟨hp.ge, by linarith⟩) (fun hp ↦ ⟨by linarith, hp.le⟩)⟩

lemma IsPathSemiRelaxedFeasible.to_isPathLPFeasible {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (h : I.IsPathSemiRelaxedFeasible z x) :
    I.IsPathLPFeasible z x :=
  ⟨h.1, h.2.1,
    fun _ _ a ↦ (h.2.2.1 a).elim (fun ha ↦ ⟨ha.ge, by linarith⟩) (fun ha ↦ ⟨by linarith, ha.le⟩),
    h.2.2.2⟩

lemma IsPathILPFeasible.to_isPathLPFeasible {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (h : I.IsPathILPFeasible z x) :
    I.IsPathLPFeasible z x :=
  h.to_isPathSemiRelaxedFeasible.to_isPathLPFeasible

end PathFormulation

section SizeCounts

variable {V K M : Type*} [Fintype V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Number of variables in the arc-flow formulation: `z_a` (`I.Arc`) and `y_a^k` (`K × I.Arc`). -/
def arcVarCount : ℕ := Fintype.card (I.Arc ⊕ (K × I.Arc))

lemma arcVarCount_def : I.arcVarCount = Fintype.card (I.Arc ⊕ (K × I.Arc)) := rfl

/-- The arc-flow formulation has `(|\mathcal{K}| + 1) |\mathcal{A}|` variables. -/
theorem arcVarCount_eq : I.arcVarCount = (Fintype.card K + 1) * Fintype.card I.Arc := by
  rw [arcVarCount_def, Fintype.card_sum, Fintype.card_prod]
  ring

/-- Number of constraints in the arc-flow formulation: flow conservation (`K × V`), metric
feasibility (`K × M`), and arc-linking (`K × I.Arc`). -/
def arcConstraintCount [Fintype M] : ℕ := Fintype.card ((K × V) ⊕ (K × M) ⊕ (K × I.Arc))

lemma arcConstraintCount_def [Fintype M] :
    I.arcConstraintCount = Fintype.card ((K × V) ⊕ (K × M) ⊕ (K × I.Arc)) := rfl

/-- The arc-flow formulation has `|\mathcal{K}| (|\mathcal{V}| + |\mathcal{A}| + |\mathcal{M}|)`
constraints. -/
theorem arcConstraintCount_eq [Fintype M] :
    I.arcConstraintCount =
      Fintype.card K * (Fintype.card V + Fintype.card I.Arc + Fintype.card M) := by
  rw [arcConstraintCount_def, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  ring

/-- Number of constraints in the path-based formulation: linking (`K × I.Arc`) and convexity
(`K`). -/
def pathConstraintCount : ℕ := Fintype.card ((K × I.Arc) ⊕ K)

lemma pathConstraintCount_def : I.pathConstraintCount = Fintype.card ((K × I.Arc) ⊕ K) := rfl

/-- The path-based formulation has `(|\mathcal{A}| + 1) |\mathcal{K}|` constraints. -/
theorem pathConstraintCount_eq :
    I.pathConstraintCount = (Fintype.card I.Arc + 1) * Fintype.card K := by
  rw [pathConstraintCount_def, Fintype.card_sum, Fintype.card_prod]
  ring

end SizeCounts

section ProjectionLemmas

variable {V K M : Type*} (I : NDSRInstance V K M)

private lemma sum_simplePathFinset_toSimplePathFlow [Finite V]
    (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    (f : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k) → ℝ) :
    ∑ p ∈ TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k),
        I.toSimplePathFlow x k p * f p =
      ∑ p ∈ I.feasiblePaths k, x k p * f p.1 := by
  classical
  have hsub :
      ∑ p ∈ (TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k)).filter
          (I.IsPathFeasible k),
        (if h : I.IsPathFeasible k p then x k ⟨p, h⟩ * f p else 0) =
      ∑ p ∈ I.feasiblePaths k, x k p * f p.1 := by
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro p _; exact I.mem_feasiblePaths k _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro p _; exact ⟨p.1, Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset p.1, p.2⟩, rfl⟩
    · intro p hp
      have hfeas := (Finset.mem_filter.mp hp).2
      simp [hfeas]
  rw [← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : I.IsPathFeasible k p
  · simp [hp]
  · simp [hp]

private lemma sum_simplePathFinset_toSimplePathFlow_eq [Finite V]
    (x : ∀ k, I.FeasiblePath k → ℝ) (k : K) :
    ∑ p ∈ TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k),
        I.toSimplePathFlow x k p =
      ∑ p ∈ I.feasiblePaths k, x k p := by
  simpa using I.sum_simplePathFinset_toSimplePathFlow x k (fun _ ↦ 1)

/-- Filtered-sum evaluation of `I.toArcFlow x k a` over feasible paths traversing `a`. -/
lemma toArcFlow_apply_eq_sum_filter [Finite V] (x : ∀ k, I.FeasiblePath k → ℝ) (k : K)
    {u v : V} (a : I.graph.AdjHom u v) :
    I.toArcFlow x k a =
      (by classical
        exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x k p) := by
  classical
  rw [toArcFlow_def, TauCeti.pathFlowToArc_apply_eq_sum_filter]
  have h0 :
      ∑ p ∈ (TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k)).filter
          (fun p ↦ ⟨u, v, a⟩ ∈ p.1.arrows),
        I.toSimplePathFlow x k p =
      ∑ p ∈ TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k),
        I.toSimplePathFlow x k p * if ⟨u, v, a⟩ ∈ p.1.arrows then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl] at h0 ⊢
  rw [h0, I.sum_simplePathFinset_toSimplePathFlow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Nonnegative path flows project to nonnegative arc flows. -/
lemma toArcFlow_nonneg [Finite V] {x : ∀ k, I.FeasiblePath k → ℝ} (hx : ∀ k p, 0 ≤ x k p)
    (k : K) : 0 ≤ I.toArcFlow x k := by
  refine TauCeti.pathFlowToArc_nonneg (fun k p ↦ ?_) k
  classical
  by_cases hp : I.IsPathFeasible k p
  · simpa [hp] using hx k ⟨p, hp⟩
  · simp [hp]

/-- Projected arc flows are bounded above by `1` whenever `x` satisfies demand conservation. -/
lemma toArcFlow_le_one [Finite V] {x : ∀ k, I.FeasiblePath k → ℝ} (hx0 : ∀ k p, 0 ≤ x k p)
    (hdem : I.IsPathDemandMet x) (k : K) {u v : V} (a : I.graph.AdjHom u v) :
    I.toArcFlow x k a ≤ 1 := by
  classical
  rw [I.toArcFlow_apply_eq_sum_filter]
  calc ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x k p
      ≤ ∑ p ∈ I.feasiblePaths k, x k p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦ hx0 k p
    _ = 1 := hdem k

/-- Projected arc flows satisfy flow conservation whenever `I.IsPathDemandMet x`. -/
lemma isArcFlowConserved_toArcFlow [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj]
    {x : ∀ k, I.FeasiblePath k → ℝ} (hdem : I.IsPathDemandMet x) :
    I.IsArcFlowConserved (I.toArcFlow x) := by
  rw [isArcFlowConserved_iff_excessAt]
  intro k v
  rw [toArcFlow_def, TauCeti.excessAt_pathFlowToArc, I.sum_simplePathFinset_toSimplePathFlow_eq,
    hdem k]

/-- Projected arc flows of nonnegative path flows satisfy metric feasibility. -/
lemma isArcMetricFeasible_toArcFlow [Fintype V] [DecidableRel I.graph.Adj]
    {x : ∀ k, I.FeasiblePath k → ℝ} (hx0 : ∀ k p, 0 ≤ x k p)
    (hdem : I.IsPathDemandMet x) (k : K) (m : M) :
    TauCeti.assignmentCost (I.weight k m) (I.toArcFlow x k) ≤ I.limit k m := by
  rw [toArcFlow_def, TauCeti.assignmentCost_pathFlowToArc]
  simp only [smul_eq_mul]
  rw [I.sum_simplePathFinset_toSimplePathFlow]
  calc ∑ p ∈ I.feasiblePaths k, x k p * TauCeti.walkCost (I.weight k m) p.1.1
      ≤ ∑ p ∈ I.feasiblePaths k, x k p * I.limit k m :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (p.2 m) (hx0 k p)
    _ = (∑ p ∈ I.feasiblePaths k, x k p) * I.limit k m := (Finset.sum_mul _ _ _).symm
    _ = I.limit k m := by rw [hdem k, one_mul]

/-- Arc flow cost of a projected path flow agrees with its path flow cost. -/
lemma arcObj_toArcFlow [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) :
    I.arcObj z (I.toArcFlow x) = I.pathObj z x := by
  rw [arcObj_def, pathObj_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toArcFlow_def, TauCeti.assignmentCost_pathFlowToArc]
  simp only [smul_eq_mul]
  rw [I.sum_simplePathFinset_toSimplePathFlow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathFlowCost_def, mul_comm]

end ProjectionLemmas

section ObservationOne

variable {V K M : Type*} [Fintype V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Any semi-relaxed solution `(z, x)` (with binary `z_a` and fractional `x_p \in [0, 1]`) can be
rounded, keeping `z` fixed, to an integer path-based solution `(z, x')` of at most the same
objective cost. -/
theorem IsPathSemiRelaxedFeasible.exists_isPathILPFeasible_le
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hx : I.IsPathSemiRelaxedFeasible z x) :
    ∃ x' : ∀ k, I.FeasiblePath k → ℝ,
      I.IsPathILPFeasible z x' ∧ I.pathObj z x' ≤ I.pathObj z x := by
  classical
  have hpos : ∀ k : K, ∃ p ∈ I.feasiblePaths k, 0 < x k p := by
    intro k; by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos (fun p hp ↦ hnone p hp), hx.2.1 k]
  have hbest : ∀ k : K, ∃ p₀ ∈ (I.feasiblePaths k).filter (fun p ↦ 0 < x k p),
      ∀ p ∈ (I.feasiblePaths k).filter (fun p ↦ 0 < x k p),
        I.pathFlowCost k p₀ ≤ I.pathFlowCost k p := fun k ↦ by
    obtain ⟨p, hp, hpx⟩ := hpos k
    exact Finset.exists_min_image _ (I.pathFlowCost k) ⟨p, Finset.mem_filter.mpr ⟨hp, hpx⟩⟩
  choose p₀ hp₀_mem hp₀_min using hbest
  let x' : ∀ k, I.FeasiblePath k → ℝ := fun k p ↦ if p = p₀ k then 1 else 0
  refine ⟨x', ⟨?_, ?_, hx.2.2.1, ?_⟩, ?_⟩
  · intro k u v a
    by_cases ha : (⟨u, v, a⟩ : Σ u v, I.graph.AdjHom u v) ∈ (p₀ k).1.1.arrows
    · have hlt : 0 < x k (p₀ k) := (Finset.mem_filter.mp (hp₀_mem k)).2
      have hle : x k (p₀ k) ≤
          ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x k p :=
        Finset.single_le_sum (fun p _ ↦ (hx.2.2.2 k p).1)
          (Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k _, ha⟩)
      have hza1 : z a = 1 :=
        (hx.2.2.1 a).resolve_left (ne_of_gt (lt_of_lt_of_le hlt (hle.trans (hx.1 k a))))
      have hsum1 :
          ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x' k p = 1 := by
        rw [Finset.sum_filter, Finset.sum_eq_single (p₀ k)]
        · simp [x', ha]
        · intro p _ hpne; simp [x', hpne]
        · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
      linarith
    · have hsum0 :
          ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ ⟨u, v, a⟩ ∈ p.1.1.arrows), x' k p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          simp [x', show p ≠ p₀ k from fun heq ↦ ha (heq ▸ (Finset.mem_filter.mp hp).2)]
      have hza0 : 0 ≤ z a := (hx.2.2.1 a).elim (fun h ↦ h.ge) (fun h ↦ by linarith)
      linarith
  · intro k; rw [Finset.sum_eq_single (p₀ k)]
    · simp [x']
    · intro p _ hpne; simp [x', hpne]
    · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
  · intro k p; by_cases hp : p = p₀ k <;> simp [x', hp]
  · rw [pathObj_def, pathObj_def]
    refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
    have hlhs : ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x' k p = I.pathFlowCost k (p₀ k) := by
      rw [Finset.sum_eq_single (p₀ k)]
      · simp [x']
      · intro p _ hpne; simp [x', hpne]
      · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
    rw [hlhs]
    calc I.pathFlowCost k (p₀ k)
        = I.pathFlowCost k (p₀ k) * ∑ p ∈ I.feasiblePaths k, x k p := by rw [hx.2.1 k, mul_one]
      _ = ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k (p₀ k) * x k p := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases eq_or_lt_of_le (hx.2.2.2 k p).1 with h0 | hpos_p
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_right
            (hp₀_min k p (Finset.mem_filter.mpr ⟨hp, hpos_p⟩)) hpos_p.le

/-- Any optimal solution `(z, x)` to the semi-relaxed path formulation yields an optimal integer
solution `(z, x')` to the path ILP with the same objective value, optimal over all semi-relaxed and
integer path solutions. -/
theorem IsPathSemiRelaxedFeasible.exists_optimal_isPathILPFeasible
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hx : I.IsPathSemiRelaxedFeasible z x)
    (hopt : ∀ z' x', I.IsPathSemiRelaxedFeasible z' x' → I.pathObj z x ≤ I.pathObj z' x') :
    ∃ x' : ∀ k, I.FeasiblePath k → ℝ,
      I.IsPathILPFeasible z x' ∧
      I.pathObj z x' = I.pathObj z x ∧
      (∀ z'' x'', I.IsPathSemiRelaxedFeasible z'' x'' → I.pathObj z x' ≤ I.pathObj z'' x'') ∧
      (∀ z'' x'', I.IsPathILPFeasible z'' x'' → I.pathObj z x' ≤ I.pathObj z'' x'') := by
  obtain ⟨x', hx'_ilp, hx'_le⟩ := hx.exists_isPathILPFeasible_le
  have hx'_ge : I.pathObj z x ≤ I.pathObj z x' :=
    hopt z x' hx'_ilp.to_isPathSemiRelaxedFeasible
  have heq : I.pathObj z x' = I.pathObj z x := le_antisymm hx'_le hx'_ge
  exact ⟨x', hx'_ilp, heq, fun z'' x'' h'' ↦ heq.le.trans (hopt z'' x'' h''),
    fun z'' x'' h'' ↦ heq.le.trans (hopt z'' x'' h''.to_isPathSemiRelaxedFeasible)⟩

/-- **Observation 1 (`obs:integrality`, unconditional attainment).** Under the standing assumption
that each commodity admits at least one metric-feasible path, the semi-relaxed path formulation
(obtained by relaxing binary requirement `(2e)` on `x_p`) attains an optimal solution in which both
`z` and `x` are binary (`IsPathILPFeasible`). -/
theorem exists_isPathILPFeasible_optimal_semiRelaxed (hne : ∀ k : K, Nonempty (I.FeasiblePath k)) :
    ∃ (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ),
      I.IsPathILPFeasible z x ∧
      ∀ z' x', I.IsPathSemiRelaxedFeasible z' x' → I.pathObj z x ≤ I.pathObj z' x' := by
  classical
  let ft : ∀ k, Fintype (I.FeasiblePath k) := fun k ↦ Fintype.ofFinite _
  let Z : Type _ := Finset I.Arc × (∀ k : K, I.FeasiblePath k)
  let ftZ : Fintype Z := @instFintypeProd (Finset I.Arc) (∀ k, I.FeasiblePath k) inferInstance
    (@Pi.instFintype K I.FeasiblePath _ inferInstance ft)
  let mkZ (c : Z) : TauCeti.Assignment I.graph.AdjHom ℝ :=
    fun u v e ↦ if (⟨u, v, e⟩ : I.Arc) ∈ c.1 then 1 else 0
  let mkX (c : Z) (k : K) (p : I.FeasiblePath k) : ℝ := if p = c.2 k then 1 else 0
  let P (c : Z) : Prop := ∀ (k : K) ⦃u v : V⦄ (e : I.graph.AdjHom u v),
    (⟨u, v, e⟩ : I.Arc) ∈ (c.2 k).1.1.arrows → (⟨u, v, e⟩ : I.Arc) ∈ c.1
  have hc_ilp : ∀ c : Z, P c → I.IsPathILPFeasible (mkZ c) (mkX c) := fun c hc ↦ by
    refine ⟨fun k u v e ↦ ?_, fun k ↦ ?_, fun _ _ _ ↦ by dsimp [mkZ]; split_ifs <;> simp,
      fun _ _ ↦ by dsimp [mkX]; split_ifs <;> simp⟩
    · by_cases hm : (⟨u, v, e⟩ : I.Arc) ∈ (c.2 k).1.1.arrows
      · rw [Finset.sum_filter, Finset.sum_eq_single (c.2 k) (fun _ _ hp ↦ by simp [mkX, hp])
          (fun h ↦ False.elim (h (I.mem_feasiblePaths k _)))]; simp [mkX, mkZ, hm, hc k e hm]
      · rw [Finset.sum_eq_zero fun p hp ↦ by
          simp [mkX, show p ≠ c.2 k from fun h ↦ hm (h ▸ (Finset.mem_filter.mp hp).2)]]
        dsimp [mkZ]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_single (c.2 k) (fun _ _ hp ↦ by simp [mkX, hp])
        (fun h ↦ False.elim (h (I.mem_feasiblePaths k _)))]; simp [mkX]
  let S : Finset Z := (@Finset.univ Z ftZ).filter P
  have hSne : S.Nonempty := ⟨(Finset.univ, fun k ↦ Classical.choice (hne k)),
    Finset.mem_filter.mpr ⟨@Finset.mem_univ Z ftZ _, fun _ _ _ _ _ ↦ Finset.mem_univ _⟩⟩
  obtain ⟨c₀, hc₀S, hc₀_min⟩ := S.exists_min_image (fun c ↦ I.pathObj (mkZ c) (mkX c)) hSne
  refine ⟨mkZ c₀, mkX c₀, hc_ilp c₀ (Finset.mem_filter.mp hc₀S).2, fun z' x' hsr ↦ ?_⟩
  obtain ⟨x'', hx''_ilp, hx''_le⟩ := hsr.exists_isPathILPFeasible_le
  have huniq : ∀ k, ∃ p : I.FeasiblePath k, x'' k p = 1 ∧ ∀ q, q ≠ p → x'' k q = 0 := fun k ↦ by
    have hpos : ∃ p ∈ I.feasiblePaths k, 0 < x'' k p := by
      by_contra hn; push Not at hn
      linarith [Finset.sum_nonpos (fun p hp ↦ hn p hp), hx''_ilp.2.1 k]
    obtain ⟨p, _, hp0⟩ := hpos
    have hp1 : x'' k p = 1 := (hx''_ilp.2.2.2 k p).resolve_left hp0.ne'
    refine ⟨p, hp1, fun q hqp ↦ (hx''_ilp.2.2.2 k q).resolve_right fun hq1 ↦ ?_⟩
    have h2 : (2 : ℝ) ≤ ∑ r ∈ I.feasiblePaths k, x'' k r :=
      (by rw [Finset.sum_pair hqp.symm, hp1, hq1]; norm_num :
        (2 : ℝ) = ∑ r ∈ ({p, q} : Finset (I.FeasiblePath k)), x'' k r).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (fun r _ ↦ I.mem_feasiblePaths k r)
          fun r _ _ ↦ (hx''_ilp.2.2.2 k r).elim (·.ge) (·.symm ▸ zero_le_one))
    linarith [hx''_ilp.2.1 k]
  choose p₁ hp₁_one hp₁_zero using huniq
  let c₁ : Z := (Finset.univ.filter fun a : I.Arc ↦ z' a.2.2 = 1, p₁)
  have hc₁S : c₁ ∈ S := Finset.mem_filter.mpr ⟨@Finset.mem_univ Z ftZ _, fun k u v e hm ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx''_ilp.2.2.1 e).resolve_left ?_⟩
    have hle := Finset.single_le_sum
      (s := (I.feasiblePaths k).filter (fun q ↦ (⟨u, v, e⟩ : I.Arc) ∈ q.1.1.arrows)) (f := x'' k)
      (fun q _ ↦ (hx''_ilp.2.2.2 k q).elim (·.ge) (·.symm ▸ zero_le_one))
      (Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k (p₁ k), hm⟩)
    linarith [hp₁_one k, hx''_ilp.1 k e]⟩
  have hmkZ : mkZ c₁ = z' := by
    ext u v e; rcases hx''_ilp.2.2.1 e with h0 | h1
    · simp [mkZ, c₁, h0]
    · simp [mkZ, c₁, h1]
  have hmkX : mkX c₁ = x'' := by
    ext k q; by_cases hq : q = p₁ k <;> [simp [mkX, c₁, hq, hp₁_one k];
      simp [mkX, c₁, hq, hp₁_zero k q hq]]
  exact (hc₀_min c₁ hc₁S).trans (by rw [hmkZ, hmkX]; exact hx''_le)

end ObservationOne

section ILPEquivalence

variable {V K M : Type*} [Fintype V] [DecidableEq V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Forward ILP equivalence: every integer path-based solution `(z, x)` projects to an integer
arc-flow solution `(z, I.toArcFlow x)` of the exact same cost. -/
theorem IsPathILPFeasible.to_isArcILPFeasible {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (h : I.IsPathILPFeasible z x) :
    I.IsArcILPFeasible z (I.toArcFlow x) ∧ I.arcObj z (I.toArcFlow x) = I.pathObj z x := by
  classical
  have hx0 : ∀ k p, 0 ≤ x k p := fun k p ↦
    (h.2.2.2 k p).elim (fun hp ↦ hp.ge) (fun hp ↦ by linarith)
  refine ⟨⟨I.isArcFlowConserved_toArcFlow h.2.1,
    I.isArcMetricFeasible_toArcFlow hx0 h.2.1, ?_, h.2.2.1, fun k u v a ↦ ?_⟩,
    I.arcObj_toArcFlow z x⟩
  · intro k u v a
    rw [I.toArcFlow_apply_eq_sum_filter]
    exact h.1 k a
  · have hle : I.toArcFlow x k a ≤ 1 := I.toArcFlow_le_one hx0 h.2.1 k a
    let f : I.FeasiblePath k → ℝ := fun p ↦
      if (⟨u, v, a⟩ : I.Arc) ∈ p.1.1.arrows then x k p else 0
    have hval : I.toArcFlow x k a = ∑ p ∈ I.feasiblePaths k, f p := by
      rw [I.toArcFlow_apply_eq_sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (⟨u, v, a⟩ : I.Arc) ∈ p.1.1.arrows <;> simp [f, hp]
    rw [hval] at hle ⊢
    by_cases hex : ∃ p ∈ I.feasiblePaths k, (⟨u, v, a⟩ : I.Arc) ∈ p.1.1.arrows ∧ x k p = 1
    · obtain ⟨p₁, hp₁_mem, hp₁_arr, hp₁_one⟩ := hex
      right
      have hge1 : 1 ≤ ∑ p ∈ I.feasiblePaths k, f p := by
        have h1 := Finset.single_le_sum (f := f) (fun p _ ↦ by
          dsimp only [f]
          split_ifs <;> [exact hx0 k p; exact le_rfl]) hp₁_mem
        simpa [f, hp₁_arr, hp₁_one] using h1
      exact le_antisymm hle hge1
    · left
      push Not at hex
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      dsimp only [f]
      split_ifs with ha
      · exact (h.2.2.2 k p).resolve_right (hex p hp ha)
      · rfl

/-- Backward ILP equivalence: under nonnegative flow costs and metric weights, every integer
arc-flow solution `(z, y)` induces an integer path-based solution `(z, x)` of at most the same
cost. -/
theorem exists_isPathILPFeasible_of_isArcILPFeasible
    (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m)
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {y : K → TauCeti.Assignment I.graph.AdjHom ℝ}
    (h : I.IsArcILPFeasible z y) :
    ∃ x : ∀ k, I.FeasiblePath k → ℝ,
      I.IsPathILPFeasible z x ∧ I.pathObj z x ≤ I.arcObj z y := by
  classical
  have hy0 : ∀ k, 0 ≤ y k := fun k u v a ↦ by
    change (0 : ℝ) ≤ y k a
    rcases h.2.2.2.2 k a with ha | ha <;> linarith
  have hex : ∀ k v, TauCeti.excessAt (y k) v =
      (if v = I.sink k then (1 : ℝ) else 0) - (if v = I.source k then 1 else 0) :=
    (I.isArcFlowConserved_iff_excessAt y).mp h.1
  obtain ⟨x₀, hx₀_nonneg, hx₀_sum, hx₀_le, -⟩ :=
    TauCeti.exists_pathFlow_of_arcFlow hy0 (fun _ ↦ zero_le_one) hex
  have hp₀_exists : ∀ k : K,
      ∃ p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k), 0 < x₀ k p := by
    intro k
    by_contra hnone
    push Not at hnone
    have hsum0 :
        ∑ p ∈ TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k), x₀ k p ≤ 0 :=
      Finset.sum_nonpos fun p _ ↦ hnone p
    linarith [hx₀_sum k]
  choose p₀ hp₀_pos using hp₀_exists
  have hmem_y1 : ∀ (k : K) ⦃u v : V⦄ (a : I.graph.AdjHom u v),
      ⟨u, v, a⟩ ∈ (p₀ k).1.arrows → y k a = 1 := by
    intro k u v a ha
    have hle : x₀ k (p₀ k) ≤ TauCeti.pathFlowToArc x₀ k a := by
      rw [TauCeti.pathFlowToArc_apply_eq_sum_filter, Finset.sum_filter]
      have h1 := Finset.single_le_sum
        (f := fun p ↦ if (⟨u, v, a⟩ : I.Arc) ∈ p.1.arrows then x₀ k p else 0)
        (fun p _ ↦ by split_ifs <;> [exact hx₀_nonneg k p; exact le_rfl])
        (TauCeti.mem_simplePathFinset (p₀ k))
      have h2 : x₀ k (p₀ k) ≤
          ∑ p ∈ TauCeti.simplePathFinset I.graph.AdjHom (I.source k) (I.sink k),
            if (⟨u, v, a⟩ : I.Arc) ∈ p.1.arrows then x₀ k p else 0 := by
        simpa [ha] using h1
      convert h2
    have hpos_y : 0 < y k a := (hp₀_pos k).trans_le (hle.trans (hx₀_le k u v a))
    exact (h.2.2.2.2 k a).resolve_left hpos_y.ne'
  have hwalk_assign_le : ∀ k : K, TauCeti.walkAssignment (p₀ k).1 (1 : ℝ) ≤ y k := by
    intro k u v a
    by_cases ha : (⟨u, v, a⟩ : Σ u v, I.graph.AdjHom u v) ∈ (p₀ k).1.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem (p₀ k).2.nodup_arrows 1 ha, hmem_y1 k a ha]
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem (p₀ k).1 1 ha]
      exact hy0 k u v a
  have hwalk_le_arc : ∀ (k : K) (c : TauCeti.Assignment I.graph.AdjHom ℝ), 0 ≤ c →
      TauCeti.walkCost c (p₀ k).1 ≤ TauCeti.assignmentCost c (y k) := by
    intro k c hc0
    have hcost : TauCeti.walkCost c (p₀ k).1 =
        TauCeti.assignmentCost c (TauCeti.walkAssignment (p₀ k).1 (1 : ℝ)) := by
      rw [TauCeti.assignmentCost_walkAssignment, one_smul]
    rw [hcost, TauCeti.assignmentCost_def, TauCeti.assignmentCost_def]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hwalk_assign_le k u v a) (hc0 u v a)
  have hp₀_feas : ∀ k : K, I.IsPathFeasible k (p₀ k) := fun k m ↦
    (hwalk_le_arc k (I.weight k m) (hw k m)).trans (h.2.1 k m)
  let q₀ : ∀ k : K, I.FeasiblePath k := fun k ↦ ⟨p₀ k, hp₀_feas k⟩
  let x : ∀ k, I.FeasiblePath k → ℝ := fun k p ↦ if p = q₀ k then 1 else 0
  refine ⟨x, ⟨?_, ?_, h.2.2.2.1, ?_⟩, ?_⟩
  · intro k u v a
    by_cases ha : (⟨u, v, a⟩ : Σ u v, I.graph.AdjHom u v) ∈ (p₀ k).1.arrows
    · have hy1 : y k a = 1 := hmem_y1 k a ha
      have hz1 : z a = 1 := (h.2.2.2.1 a).resolve_left (by linarith [hy1, h.2.2.1 k a])
      rw [← I.toArcFlow_apply_eq_sum_filter]
      have harc : I.toArcFlow x k a = 1 := by
        rw [I.toArcFlow_apply_eq_sum_filter, Finset.sum_filter, Finset.sum_eq_single (q₀ k)]
        · simp [x, q₀, ha]
        · intro p _ hpne; split_ifs <;> [simp [x, hpne]; rfl]
        · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
      rw [harc, hz1]
    · have hz0 : 0 ≤ z a := (h.2.2.2.1 a).elim (fun ha0 ↦ ha0.ge) (fun ha1 ↦ by linarith)
      rw [← I.toArcFlow_apply_eq_sum_filter]
      have harc : I.toArcFlow x k a = 0 := by
        rw [I.toArcFlow_apply_eq_sum_filter, Finset.sum_filter]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        split_ifs with hmem
        · have hne : p ≠ q₀ k := fun heq ↦ ha (by subst heq; exact hmem)
          simp [x, hne]
        · rfl
      rw [harc]
      exact hz0
  · intro k
    rw [Finset.sum_eq_single (q₀ k)]
    · simp [x]
    · intro p _ hpne; simp [x, hpne]
    · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
  · intro k p
    by_cases hp : p = q₀ k <;> simp [x, hp]
  · rw [pathObj_def, arcObj_def]
    refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
    have hlhs : ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p = I.pathFlowCost k (q₀ k) := by
      rw [Finset.sum_eq_single (q₀ k)]
      · simp [x]
      · intro p _ hpne; simp [x, hpne]
      · intro hmem; exact False.elim (hmem (I.mem_feasiblePaths k _))
    rw [hlhs, pathFlowCost_def]
    exact hwalk_le_arc k (I.flowCost k) (hc k)

end ILPEquivalence

section Branching

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Delete an arc `a \in \mathcal{A}` from `I`, restricting costs and weights to the remaining
arcs. -/
def deleteArc (a : I.Arc) : NDSRInstance V K M where
  graph := I.graph.deleteArrows {a}
  source := I.source
  sink := I.sink
  activationCost _ _ e :=
    I.activationCost ⟨(Digraph.deleteArrows_adj.mp e.down).elim fun a' _ ↦ a'.down⟩
  flowCost k _ _ e :=
    I.flowCost k ⟨(Digraph.deleteArrows_adj.mp e.down).elim fun a' _ ↦ a'.down⟩
  weight k m _ _ e :=
    I.weight k m ⟨(Digraph.deleteArrows_adj.mp e.down).elim fun a' _ ↦ a'.down⟩
  limit := I.limit

lemma deleteArc_graph (a : I.Arc) : (I.deleteArc a).graph = I.graph.deleteArrows {a} := rfl

private def unliftAdj {a : I.Arc} {u v : V}
    (e : (I.deleteArc a).graph.AdjHom u v) : I.graph.AdjHom u v :=
  ⟨(Digraph.deleteArrows_adj.mp e.down).elim fun a' _ ↦ a'.down⟩

private lemma unliftAdj_ne {a : I.Arc} {u v : V}
    (e : (I.deleteArc a).graph.AdjHom u v) :
    (⟨u, v, I.unliftAdj e⟩ : I.Arc) ≠ a := by
  obtain ⟨a', ha'⟩ := Digraph.deleteArrows_adj.mp e.down
  have heq : I.unliftAdj e = a' := Subsingleton.elim _ _
  rw [heq]
  simpa using ha'

private def liftAdj {a : I.Arc} {u v : V} (e : I.graph.AdjHom u v)
    (he : (⟨u, v, e⟩ : I.Arc) ≠ a) : (I.deleteArc a).graph.AdjHom u v :=
  ⟨Digraph.deleteArrows_adj.mpr ⟨e, by simpa using he⟩⟩

private lemma unliftAdj_liftAdj {a : I.Arc} {u v : V} (e : I.graph.AdjHom u v)
    (he : (⟨u, v, e⟩ : I.Arc) ≠ a) : I.unliftAdj (I.liftAdj e he) = e :=
  Subsingleton.elim _ _

private def liftWalkToDelete {a : I.Arc} {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk I.graph.AdjHom s t), a ∉ p.arrows →
      TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ y z p e, ha =>
    let p' : TauCeti.ArrowWalk I.graph.AdjHom s y := p
    let e' : I.graph.AdjHom y z := e
    have hp : a ∉ p'.arrows := fun h ↦
      ha (by
        change a ∈ (p'.cons e').arrows
        rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.mem_append_left _ h)
    have he : (⟨y, z, e'⟩ : I.Arc) ≠ a := fun h ↦ ha (by
      change a ∈ (p'.cons e').arrows; rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (by simp [h]))
    (liftWalkToDelete p' hp).cons (I.liftAdj e' he)

private lemma liftWalkToDelete_vertices {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk I.graph.AdjHom s t) (ha : a ∉ p.arrows) :
    (liftWalkToDelete I p ha).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (liftWalkToDelete I p _) _).vertices =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

private def lowerWalkFromDelete {a : I.Arc} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t →
      TauCeti.ArrowWalk I.graph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (lowerWalkFromDelete p).cons (I.unliftAdj e)

private lemma lowerWalkFromDelete_vertices {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    (lowerWalkFromDelete I p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (lowerWalkFromDelete I p) _).vertices =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

private lemma notMem_arrows_lowerWalkFromDelete {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    a ∉ (lowerWalkFromDelete I p).arrows := by
  induction p with
  | nil =>
    change a ∉ (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk I.graph.AdjHom s s).arrows; simp
  | @cons y z p e ih =>
    change TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s y at p
    change (I.deleteArc a).graph.AdjHom y z at e
    change a ∉ (TauCeti.ArrowWalk.cons (lowerWalkFromDelete I p) (I.unliftAdj e)).arrows
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨ih, fun heq ↦ I.unliftAdj_ne e heq.symm⟩

private lemma walkCost_lowerWalkFromDelete {a : I.Arc}
    (c : TauCeti.Assignment I.graph.AdjHom ℝ) {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    TauCeti.walkCost (fun _ _ (e : (I.deleteArc a).graph.AdjHom _ _) ↦ c (I.unliftAdj e)) p =
      TauCeti.walkCost c (lowerWalkFromDelete I p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change TauCeti.walkCost _ (TauCeti.ArrowWalk.cons p e) =
      TauCeti.walkCost c (TauCeti.ArrowWalk.cons (lowerWalkFromDelete I p) _)
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, ih]

private def deleteArcPathEquiv (a : I.Arc) (k : K) :
    (I.deleteArc a).FeasiblePath k ≃ {p : I.FeasiblePath k // a ∉ p.1.1.arrows} where
  toFun p :=
    ⟨⟨⟨lowerWalkFromDelete I p.1.1, by
        change (lowerWalkFromDelete I p.1.1).IsPath
        rw [TauCeti.ArrowWalk.isPath_def, lowerWalkFromDelete_vertices]
        exact (TauCeti.ArrowWalk.isPath_def _).mp p.1.2⟩,
      fun m ↦ by
        change TauCeti.walkCost (I.weight k m) (lowerWalkFromDelete I p.1.1) ≤ I.limit k m
        rw [← walkCost_lowerWalkFromDelete I (I.weight k m)]; exact p.2 m⟩,
      notMem_arrows_lowerWalkFromDelete I p.1.1⟩
  invFun p :=
    ⟨⟨liftWalkToDelete I p.1.1.1 p.2, by
        change (liftWalkToDelete I p.1.1.1 p.2).IsPath
        rw [TauCeti.ArrowWalk.isPath_def, liftWalkToDelete_vertices]
        exact (TauCeti.ArrowWalk.isPath_def _).mp p.1.1.2⟩,
      fun m ↦ by
        change TauCeti.walkCost (fun _ _ e ↦ I.weight k m (I.unliftAdj e))
            (liftWalkToDelete I p.1.1.1 p.2) ≤ I.limit k m
        have hcost : TauCeti.walkCost (I.weight k m)
            (lowerWalkFromDelete I (liftWalkToDelete I p.1.1.1 p.2)) =
            TauCeti.walkCost (I.weight k m) p.1.1.1 := by
          congr 1; exact TauCeti.ArrowWalk.vertices_injective
            ((lowerWalkFromDelete_vertices I _).trans (liftWalkToDelete_vertices I _ _))
        rw [walkCost_lowerWalkFromDelete, hcost]; exact p.1.2 m⟩
  left_inv p := by
    ext1; ext1; exact TauCeti.ArrowWalk.vertices_injective
      ((liftWalkToDelete_vertices I _ _).trans (lowerWalkFromDelete_vertices I _))
  right_inv p := by
    ext1; ext1; ext1; exact TauCeti.ArrowWalk.vertices_injective
      ((lowerWalkFromDelete_vertices I _).trans (liftWalkToDelete_vertices I _ _))

private lemma mem_arrows_lowerWalkFromDelete_iff {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t)
    {u v : V} (b : (I.deleteArc a).graph.AdjHom u v) :
    (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈ p.arrows ↔
      (⟨u, v, I.unliftAdj b⟩ : I.Arc) ∈ (lowerWalkFromDelete I p).arrows := by
  induction p with
  | nil =>
    change (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈
        (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s s).arrows ↔
      (⟨u, v, I.unliftAdj b⟩ : I.Arc) ∈
        (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk I.graph.AdjHom s s).arrows; simp
  | @cons y z p e ih =>
    change TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s y at p
    change (I.deleteArc a).graph.AdjHom y z at e
    change _ ∈ (TauCeti.ArrowWalk.cons p e).arrows ↔
      _ ∈ (TauCeti.ArrowWalk.cons (lowerWalkFromDelete I p) _).arrows
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton, ih]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp h
        obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he)
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))) }

private lemma sum_deleteArc_feasiblePaths_eq [Finite V] (a : I.Arc) (k : K)
    [DecidablePred fun q : I.FeasiblePath k ↦ a ∉ q.1.1.arrows]
    (f : I.FeasiblePath k → ℝ) :
    ∑ p ∈ (I.deleteArc a).feasiblePaths k, f (deleteArcPathEquiv I a k p).1 =
      ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∉ q.1.1.arrows), f q := by
  classical
  convert Finset.sum_bij (fun p _ ↦ (deleteArcPathEquiv I a k p).1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k _, (deleteArcPathEquiv I a k p).2⟩)
    (fun _ _ _ _ h ↦ (deleteArcPathEquiv I a k).injective (Subtype.ext h))
    (fun q hq ↦ ⟨(deleteArcPathEquiv I a k).symm ⟨q, (Finset.mem_filter.mp hq).2⟩,
      (I.deleteArc a).mem_feasiblePaths k _,
      congrArg Subtype.val ((deleteArcPathEquiv I a k).apply_symm_apply _)⟩)
    fun _ _ ↦ rfl

/-- **Branching rule `z_a = 0`.** Over finite `V`, LP-feasible path solutions on `I` with
`z a.2.2 = 0` exist if and only if LP-feasible path solutions exist on `I.deleteArc a`. -/
theorem branch_zero_iff_deleteArc [Finite V] (a : I.Arc) :
    (∃ z x, I.IsPathLPFeasible z x ∧ z a.2.2 = 0) ↔
      ∃ z' x', (I.deleteArc a).IsPathLPFeasible z' x' := by
  classical
  constructor
  · rintro ⟨z, x, hLP, hza⟩
    let z' : TauCeti.Assignment (I.deleteArc a).graph.AdjHom ℝ :=
      fun _ _ e ↦ z (I.unliftAdj e)
    let x' : ∀ k, (I.deleteArc a).FeasiblePath k → ℝ :=
      fun k p ↦ x k (deleteArcPathEquiv I a k p).1
    have hx_zero : ∀ k (p : I.FeasiblePath k), a ∈ p.1.1.arrows → x k p = 0 := by
      intro k p hp
      rcases a with ⟨u, v, e⟩
      have hle : x k p ≤
          ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ⟨u, v, e⟩ ∈ q.1.1.arrows), x k q :=
        Finset.single_le_sum (fun q _ ↦ (hLP.2.2.2 k q).1)
          (Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k p, hp⟩)
      exact le_antisymm (hle.trans (hza ▸ hLP.1 k e)) (hLP.2.2.2 k p).1
    refine ⟨z', x', ?_, ?_, fun _ _ e ↦ hLP.2.2.1 _, fun k p ↦ hLP.2.2.2 k _⟩
    · intro k u v b
      let hfun : I.FeasiblePath k → ℝ := fun q ↦
        if (⟨u, v, I.unliftAdj b⟩ : I.Arc) ∈ q.1.1.arrows then x k q else 0
      have heq_sum :
          ∑ p ∈ ((I.deleteArc a).feasiblePaths k).filter (fun p ↦ ⟨u, v, b⟩ ∈ p.1.1.arrows),
              x' k p =
            ∑ p ∈ (I.deleteArc a).feasiblePaths k, hfun (deleteArcPathEquiv I a k p).1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have harr : (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows ↔
            (⟨u, v, I.unliftAdj b⟩ : I.Arc) ∈ (deleteArcPathEquiv I a k p).1.1.1.arrows :=
          mem_arrows_lowerWalkFromDelete_iff I p.1.1 b
        by_cases hm : (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows
        · simp [hfun, x', hm, harr.mp hm]
        · simp [hfun, hm, mt harr.mpr hm]
      calc ∑ p ∈ ((I.deleteArc a).feasiblePaths k).filter
              (fun p ↦ ⟨u, v, b⟩ ∈ p.1.1.arrows), x' k p
          = ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∉ q.1.1.arrows), hfun q := by
            rw [heq_sum, sum_deleteArc_feasiblePaths_eq]
        _ ≤ ∑ q ∈ I.feasiblePaths k, hfun q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ ↦ by
              dsimp only [hfun]; split_ifs <;> [exact (hLP.2.2.2 k q).1; exact le_rfl]
        _ = ∑ q ∈ (I.feasiblePaths k).filter
              (fun q ↦ ⟨u, v, I.unliftAdj b⟩ ∈ q.1.1.arrows), x k q := (Finset.sum_filter _ _).symm
        _ ≤ z (I.unliftAdj b) := hLP.1 k _
    · intro k
      have hpart := Finset.sum_filter_add_sum_filter_not (I.feasiblePaths k)
        (fun q ↦ a ∉ q.1.1.arrows) (f := fun q ↦ x k q)
      have h0 : ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ¬a ∉ q.1.1.arrows), x k q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ hx_zero k q (not_not.mp (Finset.mem_filter.mp hq).2)
      rw [h0, add_zero] at hpart
      rw [show (∑ p ∈ (I.deleteArc a).feasiblePaths k, x' k p) =
          ∑ p ∈ (I.deleteArc a).feasiblePaths k, x k (deleteArcPathEquiv I a k p).1 from rfl,
        sum_deleteArc_feasiblePaths_eq, hpart]
      exact hLP.2.1 k
  · rintro ⟨z', x', hLP'⟩
    let z : TauCeti.Assignment I.graph.AdjHom ℝ :=
      fun u v e ↦ if h : (⟨u, v, e⟩ : I.Arc) = a then 0 else z' (I.liftAdj e h)
    let x : ∀ k, I.FeasiblePath k → ℝ :=
      fun k q ↦ if h : a ∉ q.1.1.arrows then x' k ((deleteArcPathEquiv I a k).symm ⟨q, h⟩) else 0
    have hx_eq : ∀ k (p : (I.deleteArc a).FeasiblePath k),
        x k (deleteArcPathEquiv I a k p).1 = x' k p := fun k p ↦ by
      dsimp only [x]
      split_ifs with h
      · exact absurd h (deleteArcPathEquiv I a k p).2
      · exact congrArg (x' k) ((deleteArcPathEquiv I a k).symm_apply_apply p)
    have hza : z a.2.2 = 0 := by rcases a with ⟨u, v, e⟩; simp [z]
    refine ⟨z, x, ⟨?_, ?_, ?_, ?_⟩, hza⟩
    · intro k u v b
      by_cases hb : (⟨u, v, b⟩ : I.Arc) = a
      · have h0 : ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ⟨u, v, b⟩ ∈ q.1.1.arrows),
            x k q = 0 := Finset.sum_eq_zero fun q hq ↦ by
          have hmem : a ∈ q.1.1.arrows := hb ▸ (Finset.mem_filter.mp hq).2
          simp [x, hmem]
        rw [h0, show z b = 0 by simp [z, hb]]
      · let f : (I.deleteArc a).FeasiblePath k → ℝ := fun p ↦
          if (⟨u, v, I.liftAdj b hb⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows then x' k p else 0
        have heq_f : ∀ p : (I.deleteArc a).FeasiblePath k,
            f p = if (⟨u, v, b⟩ : I.Arc) ∈ (deleteArcPathEquiv I a k p).1.1.1.arrows then
              x k (deleteArcPathEquiv I a k p).1 else 0 := fun p ↦ by
          have harr : (⟨u, v, I.liftAdj b hb⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows ↔
              (⟨u, v, b⟩ : I.Arc) ∈ (deleteArcPathEquiv I a k p).1.1.1.arrows := by
            change _ ↔ (⟨u, v, b⟩ : I.Arc) ∈ (lowerWalkFromDelete I p.1.1).arrows
            rw [mem_arrows_lowerWalkFromDelete_iff I p.1.1 (I.liftAdj b hb),
              I.unliftAdj_liftAdj b hb]
          rw [hx_eq]
          by_cases hm : (⟨u, v, I.liftAdj b hb⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows
          · simp [f, hm, harr.mp hm]
          · simp [f, hm, mt harr.mpr hm]
        let g : I.FeasiblePath k → ℝ := fun q ↦ if ⟨u, v, b⟩ ∈ q.1.1.arrows then x k q else 0
        have h0 : ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ¬a ∉ q.1.1.arrows), g q = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            have hmem : a ∈ q.1.1.arrows := not_not.mp (Finset.mem_filter.mp hq).2
            simp [g, x, hmem]
        calc ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ⟨u, v, b⟩ ∈ q.1.1.arrows), x k q
            = ∑ q ∈ I.feasiblePaths k, g q := Finset.sum_filter _ _
          _ = ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∉ q.1.1.arrows), g q +
              ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ¬a ∉ q.1.1.arrows), g q :=
              (Finset.sum_filter_add_sum_filter_not (I.feasiblePaths k) _ (f := g)).symm
          _ = ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∉ q.1.1.arrows), g q := by
              rw [h0, add_zero]
          _ = ∑ p ∈ (I.deleteArc a).feasiblePaths k, f p := by
              rw [← sum_deleteArc_feasiblePaths_eq I a k g]
              exact Finset.sum_congr rfl fun p _ ↦ (heq_f p).symm
          _ = ∑ p ∈ ((I.deleteArc a).feasiblePaths k).filter
                (fun p ↦ ⟨u, v, I.liftAdj b hb⟩ ∈ p.1.1.arrows), x' k p :=
              (Finset.sum_filter _ _).symm
          _ ≤ z' (I.liftAdj b hb) := hLP'.1 k (I.liftAdj b hb)
          _ = z b := by simp [z, hb]
    · intro k
      have h0 : ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ ¬a ∉ q.1.1.arrows), x k q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hmem : a ∈ q.1.1.arrows := not_not.mp (Finset.mem_filter.mp hq).2
          simp [x, hmem]
      rw [← Finset.sum_filter_add_sum_filter_not (I.feasiblePaths k) (fun q ↦ a ∉ q.1.1.arrows),
        h0, add_zero, ← sum_deleteArc_feasiblePaths_eq,
        Finset.sum_congr rfl fun p _ ↦ hx_eq k p]
      exact hLP'.2.1 k
    · intro u v b
      by_cases hb : (⟨u, v, b⟩ : I.Arc) = a <;> simp [z, hb, hLP'.2.2.1 _]
    · intro k q
      dsimp only [x]
      split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hLP'.2.2.2 k _]

/-- **Branching rule `z_a = 1`.** When `z a.2.2 = 1`, path ILP feasibility reduces to linking on
arcs `b ≠ a`, demand satisfaction, and `0`/`1` integrality bounds. -/
theorem branch_one_ilp_iff [Finite V] (a : I.Arc) {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (hza : z a.2.2 = 1) :
    I.IsPathILPFeasible z x ↔
      (∀ k (b : I.Arc), b ≠ a → I.toArcFlow x k b.2.2 ≤ z b.2.2) ∧
      I.IsPathDemandMet x ∧ (∀ ⦃u v⦄ (e : I.graph.AdjHom u v), z e = 0 ∨ z e = 1) ∧
      (∀ k p, x k p = 0 ∨ x k p = 1) := by
  classical
  refine ⟨fun h ↦ ⟨fun k b _ ↦ ?_, h.2⟩, fun ⟨hlink, hdem, hz, hx⟩ ↦ ⟨fun k u v e ↦ ?_, hdem,
    hz, hx⟩⟩
  · simpa [I.toArcFlow_apply_eq_sum_filter] using (I.isPathLinking_def z x).mp h.1 k b.2.2
  · by_cases h : (⟨u, v, e⟩ : I.Arc) = a
    · rw [show z e = z a.2.2 by cases a; obtain ⟨rfl, rfl, rfl⟩ := h; rfl, hza]
      have hx0 : ∀ k p, 0 ≤ x k p := fun k p ↦ (hx k p).elim (·.ge) (·.symm ▸ zero_le_one)
      simpa [I.toArcFlow_apply_eq_sum_filter] using I.toArcFlow_le_one hx0 hdem k e
    · simpa [I.toArcFlow_apply_eq_sum_filter] using hlink k ⟨u, v, e⟩ h

end Branching

section VariableBoundsAndErratum1

private lemma arrowWalk_eq_of_arrows_toFinset_eq {V : Type*} [DecidableEq V] {D : Digraph V} :
    ∀ {s t : V} (p q : TauCeti.ArrowWalk D.AdjHom s t),
      p.IsPath → q.IsPath →
      (by classical exact p.arrows.toFinset = q.arrows.toFinset) → p = q := by
  classical
  intro s t p
  induction p with
  | nil =>
    intro q _ hq _
    exact (congrArg Subtype.val
      (TauCeti.SimplePath.eq_nil (⟨q, hq⟩ : TauCeti.SimplePath D.AdjHom s s))).symm
  | @cons u v p e ih =>
    intro q hp hq hset
    have hmem_q : (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∈ q.arrows := by
      have hmem : (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∈
          (TauCeti.ArrowWalk.cons p e).arrows.toFinset := by
        simp [TauCeti.ArrowWalk.arrows_cons]
      rw [hset, List.mem_toFinset] at hmem
      exact hmem
    cases q with
    | nil => simp at hmem_q
    | @cons u' _ q' e' =>
      change TauCeti.ArrowWalk D.AdjHom s u' at q'
      change D.AdjHom u' v at e'
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hmem_q
      have hlast : (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) = ⟨u', v, e'⟩ := by
        rcases hmem_q with hm | hm
        · exfalso
          apply hq.target_notMem_vertices_of_cons
          rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) hm)
        · exact hm
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp hlast
      have he' : e = e' := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq he)).2
      subst he'
      have hnot_p : (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∉ TauCeti.ArrowWalk.arrows p := by
        have hnd := hp.nodup_arrows
        rw [TauCeti.ArrowWalk.arrows_cons, List.nodup_append] at hnd
        exact fun hm ↦ hnd.2.2 _ hm _ (List.mem_singleton_self _) rfl
      have hnot_q : (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∉ TauCeti.ArrowWalk.arrows q' := by
        have hnd := hq.nodup_arrows
        rw [TauCeti.ArrowWalk.arrows_cons, List.nodup_append] at hnd
        exact fun hm ↦ hnd.2.2 _ hm _ (List.mem_singleton_self _) rfl
      have hsub_eq : (TauCeti.ArrowWalk.arrows p).toFinset = q'.arrows.toFinset := by
        ext a
        have ha := Finset.ext_iff.mp hset a
        simp only [TauCeti.ArrowWalk.arrows_cons, List.toFinset_append, Finset.mem_union,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton,
          List.mem_toFinset] at ha ⊢
        by_cases hae : a = ⟨u, v, e⟩
        · subst hae; simp [hnot_p, hnot_q]
        · simpa [hae] using ha
      rw [ih q' hp.of_cons hq.of_cons hsub_eq]

/-- **Upper bound on path variables.** For every commodity `k`,
`|\mathcal{P}^k| ≤ 2^{|\mathcal{A}|}`, since every simple path is uniquely determined by its
set of traversed arcs. -/
theorem card_feasiblePaths_le_two_pow_card_arc {V K M : Type*} [Fintype V]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (k : K) :
    (I.feasiblePaths k).card ≤ 2 ^ Fintype.card I.Arc := by
  classical
  let f : I.FeasiblePath k → Finset I.Arc := fun p ↦ p.1.1.arrows.toFinset
  have hf : Set.InjOn f ↑(I.feasiblePaths k) := by
    intro p₁ _ p₂ _ h
    exact Subtype.ext (Subtype.ext
      (arrowWalk_eq_of_arrows_toFinset_eq p₁.1.1 p₂.1.1 p₁.1.2 p₂.1.2 h))
  calc (I.feasiblePaths k).card
      ≤ (Finset.univ : Finset (Finset I.Arc)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hf
    _ = 2 ^ Fintype.card I.Arc := by rw [Finset.card_univ, Fintype.card_finset]

end VariableBoundsAndErratum1

end NDSRInstance

section Erratum1AndWitnesses

/-- Complete loopless digraph on `V` (`u → v` iff `u ≠ v`). -/
def completeLooplessDigraph (V : Type*) : Digraph V where
  Adj u v := u ≠ v

/-- Complete loopless NDSR instance on `n ≥ 2` vertices with single commodity `0 → 1` and zero
weights and limits. -/
noncomputable def completeNDSR (n : ℕ) (hn : 2 ≤ n) : NDSRInstance (Fin n) Unit Unit where
  graph := completeLooplessDigraph (Fin n)
  source _ := ⟨0, by omega⟩
  sink _ := ⟨1, by omega⟩
  activationCost := 0
  flowCost _ := 0
  weight _ _ := 0
  limit _ _ := 0

private lemma nodup_isChain_ne {α : Type*} : ∀ {l : List α}, l.Nodup → l.IsChain (· ≠ ·)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: l, h => by
    rw [List.nodup_cons] at h
    refine .cons (nodup_isChain_ne h.2) fun y hy ↦ ?_
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ fun heq ↦ h.1 (heq ▸ List.mem_cons_self)

/-- On the complete loopless digraph on `n ≥ 2` vertices with distinct source and sink and all
weights and limits equal to `0`, there are at least `(n - 2)!` feasible simple paths. -/
theorem completeDigraph_pathCount_ge_factorial {n : ℕ} (hn : 2 ≤ n) :
    (n - 2).factorial ≤ ((completeNDSR n hn).feasiblePaths ()).card := by
  classical
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  let toVList : Equiv.Perm (Fin (n - 2)) → List (Fin n) :=
    fun σ ↦ s :: (List.finRange (n - 2)).map (fun i ↦ ⟨(σ i).1 + 2, by omega⟩) ++ [t]
  have hnodup : ∀ σ, (toVList σ).Nodup := fun σ ↦ by
    simp only [toVList, List.cons_append, List.nodup_cons, List.mem_append, List.mem_map,
      List.mem_finRange, List.mem_singleton, not_or]
    refine ⟨⟨fun ⟨_, _, hi⟩ ↦ by have := congrArg Fin.val hi; simp [s] at this,
      fun h ↦ by have := congrArg Fin.val h; simp [s, t] at this⟩, List.nodup_append.mpr
        ⟨List.Nodup.map (fun _ _ hij ↦ σ.injective (Fin.ext (by
          have hval := congrArg Fin.val hij; simpa using hval))) (List.nodup_finRange _),
        List.nodup_singleton t, fun x hx b hb ↦ ?_⟩⟩
    rw [List.mem_singleton] at hb; subst hb; rw [List.mem_map] at hx; obtain ⟨_, _, hi⟩ := hx
    intro hxt; subst hxt; have := congrArg Fin.val hi; simp [t] at this
  have hchain : ∀ σ, (toVList σ).IsChain (completeLooplessDigraph (Fin n)).Adj :=
    fun σ ↦ nodup_isChain_ne (hnodup σ)
  have hhead : ∀ σ, (toVList σ).head? = some s := fun _ ↦ by simp [toVList]
  have hlast : ∀ σ, (toVList σ).getLast? = some t := fun σ ↦ by
    change ((s :: (List.finRange (n - 2)).map (fun i ↦ ⟨(σ i).1 + 2, by omega⟩)) ++
      [t]).getLast? = some t
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  have hex : ∀ σ : Equiv.Perm (Fin (n - 2)),
      ∃ p : (completeNDSR n hn).FeasiblePath (), p.1.1.vertices = toVList σ := fun σ ↦ by
    obtain ⟨p, hp⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain
      (Q := (completeNDSR n hn).graph.AdjHom)
      (by simpa [completeNDSR, completeLooplessDigraph] using hchain σ) (hhead σ) (hlast σ)
    have hp_path : p.IsPath := by rw [TauCeti.ArrowWalk.isPath_def, hp]; exact hnodup σ
    refine ⟨⟨⟨p, hp_path⟩, fun _ ↦ ?_⟩, hp⟩
    change TauCeti.walkCost (fun _ _ _ ↦ (0 : ℝ)) p ≤ 0
    have hzero : ∀ {u v : Fin n} (q : TauCeti.ArrowWalk (completeNDSR n hn).graph.AdjHom u v),
        TauCeti.walkCost (fun _ _ _ ↦ (0 : ℝ)) q = 0 := by
      intro u v q; induction q with
      | nil => exact TauCeti.walkCost_nil _ _
      | cons q _ ih => rw [TauCeti.walkCost_cons, ih]; norm_num
    exact (hzero p).le
  choose f hf using hex
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Equiv.Perm (Fin (n - 2)))) := by
    intro σ₁ _ σ₂ _ h
    have hv : toVList σ₁ = toVList σ₂ := by rw [← hf σ₁, ← hf σ₂, h]
    simp only [toVList, List.cons_append, List.cons.injEq, true_and] at hv
    have hm := List.append_inj_left' hv rfl
    ext i
    have hget := congrArg (fun l : List (Fin n) ↦ l[i.1]?) hm
    have hlen1 : i.1 < ((List.finRange (n - 2)).map
        (fun j ↦ (⟨(σ₁ j).1 + 2, by omega⟩ : Fin n))).length := by simp [i.2]
    have hlen2 : i.1 < ((List.finRange (n - 2)).map
        (fun j ↦ (⟨(σ₂ j).1 + 2, by omega⟩ : Fin n))).length := by simp [i.2]
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, Option.some.injEq,
      List.getElem_map, List.getElem_map] at hget
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hget
    have hval := congrArg Fin.val hget; dsimp only at hval; omega
  calc (n - 2).factorial = (Finset.univ : Finset (Equiv.Perm (Fin (n - 2)))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ ((completeNDSR n hn).feasiblePaths ()).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ (completeNDSR n hn).mem_feasiblePaths () _) hinj

private lemma two_pow_le_factorial_shift (m : ℕ) : 2 ^ (m + 8) * (m + 1) ≤ (m + 6).factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc 2 ^ (m + 1 + 8) * (m + 1 + 1) = 2 ^ (m + 8) * (2 * (m + 2)) := by ring
      _ ≤ 2 ^ (m + 8) * (4 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (m + 8) * (m + 1) * 4 := by ring
      _ ≤ (m + 6).factorial * 4 := Nat.mul_le_mul_right 4 ih
      _ ≤ (m + 6).factorial * (m + 7) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 1 + 6).factorial := by
        rw [show m + 1 + 6 = (m + 6) + 1 by omega, Nat.factorial_succ (m + 6)]; ring

/-- For every constant `C : ℝ`, there exist `n ≥ 2` and a valid NDSR instance on `n` vertices
(with a single commodity, distinct source and sink, and at least one feasible path) whose
path-based formulation has strictly more than `C * 2^n` path variables. -/
theorem erratum1_complete_digraph_exceeds_exp (C : ℝ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (I : NDSRInstance (Fin n) Unit Unit),
      I.source () ≠ I.sink () ∧
      Nonempty (I.FeasiblePath ()) ∧
      C * (2 : ℝ) ^ n < ((I.feasiblePaths ()).card : ℝ) := by
  classical
  obtain ⟨m, _⟩ := exists_nat_gt C
  let n : ℕ := m + 8
  have hn : 2 ≤ n := by omega
  have hne : (completeNDSR n hn).source () ≠ (completeNDSR n hn).sink () := by
    intro h; have := congrArg Fin.val h; simp [completeNDSR] at this; omega
  have hfac : (n - 2).factorial ≤ ((completeNDSR n hn).feasiblePaths ()).card :=
    completeDigraph_pathCount_ge_factorial hn
  obtain ⟨p₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.factorial_pos _) hfac)
  refine ⟨n, hn, completeNDSR n hn, hne, ⟨p₀⟩, ?_⟩
  have hnat : 2 ^ n * (m + 1) ≤ ((completeNDSR n hn).feasiblePaths ()).card :=
    (two_pow_le_factorial_shift m).trans (by simpa [n] using hfac)
  have hreal : (2 : ℝ) ^ n * ((m : ℝ) + 1) ≤ (((completeNDSR n hn).feasiblePaths ()).card : ℝ) := by
    exact_mod_cast hnat
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact (show C * (2 : ℝ) ^ n < (2 : ℝ) ^ n * ((m : ℝ) + 1) by nlinarith).trans_le hreal

private def witnessGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 2)

private def witnessInstance : NDSRInstance (Fin 4) (Fin 2) (Fin 2) where
  graph := witnessGraph
  source k := if k = 0 then 0 else 1
  sink _ := 3
  activationCost u v _ := if u = 0 ∧ v = 1 then 4 else if u = 1 ∧ v = 3 then 3 else 2
  flowCost k _ _ _ := if k = 0 then 1 else 2
  weight _ m u v _ :=
    if m = 0 then (if u = 0 ∧ v = 1 then 3 else 1) else (if u = 1 ∧ v = 3 then 4 else 1)
  limit k m := if k = 0 then 3 else if m = 0 then 3 else 4

/-- Non-degenerate intended-domain witness: a 4-vertex, 2-commodity, 2-metric NDSR instance with
positive activation costs, flow costs, and metric weights, possessing both feasible path ILP
solutions and feasible arc ILP solutions while excluding infeasible metric paths. -/
theorem exists_ndsr_nontrivial_witness :
    ∃ (I : NDSRInstance (Fin 4) (Fin 2) (Fin 2)) (_ : DecidableRel I.graph.Adj),
      (∀ k, 0 ≤ I.flowCost k) ∧ (∀ k m, 0 ≤ I.weight k m) ∧
      (∃ z x, I.IsPathILPFeasible z x) ∧ (∃ z y, I.IsArcILPFeasible z y) := by
  classical
  have decAdj : DecidableRel witnessInstance.graph.Adj := fun u v ↦ by
    dsimp [witnessInstance, witnessGraph]; infer_instance
  let e13 : witnessInstance.graph.AdjHom 1 3 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e02 : witnessInstance.graph.AdjHom 0 2 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let e23 : witnessInstance.graph.AdjHom 2 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  let w0 := ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e02).cons e23
  let w1 := (TauCeti.ArrowWalk.nil (1 : Fin 4)).cons e13
  have hw0_path : w0.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide
  have hw1_path : w1.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide
  have hw0_feas : witnessInstance.IsPathFeasible 0 ⟨w0, hw0_path⟩ := fun m ↦ by
    change TauCeti.walkCost (witnessInstance.weight 0 m) w0 ≤ witnessInstance.limit 0 m
    rw [show w0 = ((TauCeti.ArrowWalk.nil 0).cons e02).cons e23 from rfl,
      TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
    fin_cases m <;> simp [witnessInstance] <;> norm_num
  have hw1_feas : witnessInstance.IsPathFeasible 1 ⟨w1, hw1_path⟩ := fun m ↦ by
    change TauCeti.walkCost (witnessInstance.weight 1 m) w1 ≤ witnessInstance.limit 1 m
    rw [show w1 = (TauCeti.ArrowWalk.nil 1).cons e13 from rfl,
      TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
    fin_cases m <;> simp [witnessInstance]
  let p0 : witnessInstance.FeasiblePath 0 := ⟨⟨w0, hw0_path⟩, hw0_feas⟩
  let p1 : witnessInstance.FeasiblePath 1 := ⟨⟨w1, hw1_path⟩, hw1_feas⟩
  let z : TauCeti.Assignment witnessInstance.graph.AdjHom ℝ :=
    fun u v _ ↦ if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3) then 1 else 0
  let x : ∀ k, witnessInstance.FeasiblePath k → ℝ := fun k p ↦
    if hk : k = 0 then (if p = hk ▸ p0 then 1 else 0)
    else (if hk1 : k = 1 then (if p = hk1 ▸ p1 then 1 else 0) else 0)
  have hILP : witnessInstance.IsPathILPFeasible z x := by
    refine ⟨fun k u v a ↦ ?_, fun k ↦ ?_, fun _ _ _ ↦ by dsimp [z]; split_ifs <;> simp,
      fun k _ ↦ by fin_cases k <;> dsimp [x] <;> split_ifs <;> simp⟩
    · have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
      rcases hk01 with rfl | rfl
      · rw [Finset.sum_filter, Finset.sum_eq_single p0
          (fun p _ hp ↦ by split_ifs <;> simp [x, hp])
          (fun hm ↦ False.elim (hm (witnessInstance.mem_feasiblePaths 0 _)))]
        have hw0_arr : w0.arrows = [⟨0, 2, e02⟩, ⟨2, 3, e23⟩] := by
          dsimp [w0]; rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
            TauCeti.ArrowWalk.arrows_nil]; rfl
        split_ifs with hmem
        · change _ ∈ w0.arrows at hmem; rw [hw0_arr, List.mem_cons, List.mem_singleton] at hmem
          rcases hmem with h1 | h1 <;>
            { obtain ⟨rfl, h1'⟩ := Sigma.mk.inj_iff.mp h1
              obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1'); simp [x, z] }
        · dsimp [z]; split_ifs <;> norm_num
      · rw [Finset.sum_filter, Finset.sum_eq_single p1
          (fun p _ hp ↦ by split_ifs <;> simp [x, hp])
          (fun hm ↦ False.elim (hm (witnessInstance.mem_feasiblePaths 1 _)))]
        have hw1_arr : w1.arrows = [⟨1, 3, e13⟩] := by
          dsimp [w1]; rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]; rfl
        split_ifs with hmem
        · change _ ∈ w1.arrows at hmem; rw [hw1_arr, List.mem_singleton] at hmem
          obtain ⟨rfl, h1'⟩ := Sigma.mk.inj_iff.mp hmem
          obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1'); simp [x, z]
        · dsimp [z]; split_ifs <;> norm_num
    · have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
      rcases hk01 with rfl | rfl
      · rw [Finset.sum_eq_single p0 (fun p _ hp ↦ by simp [x, hp])
          (fun hm ↦ False.elim (hm (witnessInstance.mem_feasiblePaths 0 _)))]; simp [x]
      · rw [Finset.sum_eq_single p1 (fun p _ hp ↦ by simp [x, hp])
          (fun hm ↦ False.elim (hm (witnessInstance.mem_feasiblePaths 1 _)))]; simp [x]
  exact ⟨witnessInstance, decAdj,
    fun k _ _ _ ↦ by fin_cases k <;> simp [witnessInstance],
    fun _ m _ _ _ ↦ by fin_cases m <;> simp [witnessInstance] <;> split_ifs <;> norm_num,
    ⟨z, x, hILP⟩, ⟨z, witnessInstance.toArcFlow x, hILP.to_isArcILPFeasible.1⟩⟩

end Erratum1AndWitnesses

end Papers.arxiv_2107_01101
