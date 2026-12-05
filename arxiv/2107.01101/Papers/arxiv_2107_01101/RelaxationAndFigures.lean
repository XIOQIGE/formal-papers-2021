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

public import Papers.arxiv_2107_01101.Formulations

import Mathlib.Tactic

/-!
# Linear Relaxation Comparison and Counterexample Networks for NDSR

This module formalizes Section 2.3 ("Models comparison") of `arXiv:2107.01101v1` under standard
Lean axioms, establishing the dominance of the path-based linear relaxation over the arc-flow
linear relaxation and analyzing the two counterexample networks demonstrating strict dominance and
fractional path-LP solutions.

## Main declarations

* `Papers.arxiv_2107_01101.NDSRInstance.IsPathLPFeasible.to_isArcLPFeasible` and
  `Papers.arxiv_2107_01101.NDSRInstance.arcLPOpt_le_pathLPOpt`: every feasible solution `(z, x)`
  to the path-based LP relaxation projects to a feasible solution `(z, I.toArcFlow x)` to the
  arc-flow LP relaxation of the exact same objective cost.
* `Papers.arxiv_2107_01101.fig1Instance`,
  `Papers.arxiv_2107_01101.fig1_feasiblePath_unique`,
  `Papers.arxiv_2107_01101.fig1_pathLP_obj_ge`,
  `Papers.arxiv_2107_01101.fig1_arcLP_obj_ge`, and
  `Papers.arxiv_2107_01101.fig1_obs2_converse_false`: the three-vertex network where the
  unique metric-feasible path gives path-LP optimum `1`, while the arc-flow LP routes half a unit
  on the metric-infeasible detour to achieve cost `1 / 2 < 1`.
* `Papers.arxiv_2107_01101.fig2Instance`,
  `Papers.arxiv_2107_01101.fig2_pathLP_obj_ge`,
  `Papers.arxiv_2107_01101.fig2_pathILP_obj_ge`, and
  `Papers.arxiv_2107_01101.fig2_fractional_gap`: the twelve-vertex, three-commodity network
  whose path-based LP relaxation has optimal value `3 / 2` (attained by splitting each commodity
  across two paths with activation `1 / 2` on the three costly middle arcs), whereas every integer
  solution has cost at least `2`.

## Source correspondence

* Observation 2 (`obs:equivalence`, lines 603–633):
  `NDSRInstance.IsPathLPFeasible.to_isArcLPFeasible`, `NDSRInstance.arcLPOpt_le_pathLPOpt`.
* Figure 1 (`fig:linear-relax`, lines 625–656):
  `fig1Instance`, `fig1_feasiblePath_unique`, `fig1_pathLP_obj_ge`, `fig1_pathILP_feasible`,
  `fig1_pathLP_feasible`, `fig1_pathLP_opt_eq`, `fig1_arcLP_obj_ge`, `fig1_arcLP_feasible`,
  `fig1_arcLP_opt_eq`, `fig1_obs2_converse_false`.
* Figure 2 (`fig:fractional-LP`, lines 679–774):
  `fig2Instance`, `fig2_path0_mem_middle`, `fig2_path1_mem_middle`, `fig2_path2_mem_middle`,
  `fig2_pathLP_pair_bounds`, `fig2_pathLP_obj_ge`, `fig2_frac_feasible`, `fig2_frac_obj`,
  `fig2_pathILP_obj_ge`, `fig2_int_feasible`, `fig2_int_obj`, `fig2_fractional_gap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset

namespace NDSRInstance

section ObservationTwo

variable {V K M : Type*} [Fintype V] [DecidableEq V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Forward LP comparison: every feasible solution `(z, x)` to the linear relaxation of the
path-based formulation projects to a feasible solution `(z, I.toArcFlow x)` to the linear
relaxation of the arc-flow formulation with identical objective value. -/
theorem IsPathLPFeasible.to_isArcLPFeasible
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (h : I.IsPathLPFeasible z x) :
    I.IsArcLPFeasible z (I.toArcFlow x) ∧ I.arcObj z (I.toArcFlow x) = I.pathObj z x := by
  classical
  obtain ⟨hlink, hdem, hz, hx⟩ := (I.isPathLPFeasible_def z x).mp h
  have hx0 : ∀ k p, 0 ≤ x k p := fun k p ↦ (hx k p).1
  refine ⟨(I.isArcLPFeasible_def z (I.toArcFlow x)).mpr
    ⟨I.isArcFlowConserved_toArcFlow hdem, I.isArcMetricFeasible_toArcFlow hx0 hdem,
      fun k u v a ↦ ?_, hz, fun k u v a ↦
        ⟨I.toArcFlow_nonneg hx0 k u v a, I.toArcFlow_le_one hx0 hdem k a⟩⟩,
    I.arcObj_toArcFlow z x⟩
  rw [I.toArcFlow_apply_eq_sum_filter]
  exact (I.isPathLinking_def z x).mp hlink k a

/-- For any path-LP feasible solution `(z, x)`, there exists an arc-LP feasible solution `(z', y')`
whose arc-flow objective is at most `I.pathObj z x` (in fact equal, via `I.toArcFlow x`). -/
theorem arcLPOpt_le_pathLPOpt {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (h : I.IsPathLPFeasible z x) :
    ∃ z' y', I.IsArcLPFeasible z' y' ∧ I.arcObj z' y' ≤ I.pathObj z x :=
  ⟨z, I.toArcFlow x, h.to_isArcLPFeasible.1, h.to_isArcLPFeasible.2.le⟩

end ObservationTwo

end NDSRInstance

section FigureOne

/-- Directed graph of the three-vertex dominance counterexample on `Fin 3`, with arcs `0 → 1`,
`0 → 2`, and `1 → 2`. -/
def fig1Graph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

lemma fig1Graph_def (u v : Fin 3) :
    fig1Graph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) :=
  Iff.rfl

/-- Three-vertex, single-commodity, single-metric NDSR instance with source `0`, sink `2`,
activation costs `F_{01} = F_{12} = 0`, `F_{02} = 1`, weights `w_{01} = 2`, `w_{02} = w_{12} = 1`,
metric limit `W = 2`, and zero flow costs. -/
def fig1Instance : NDSRInstance (Fin 3) Unit Unit where
  graph := fig1Graph
  source _ := 0
  sink _ := 2
  activationCost u v _ := if u = 0 ∧ v = 2 then 1 else 0
  flowCost _ := 0
  weight _ _ u v _ := if u = 0 ∧ v = 1 then 2 else if u = 0 ∧ v = 2 then 1 else 1
  limit _ _ := 2

lemma fig1Instance_graph : fig1Instance.graph = fig1Graph := rfl
@[simp, grind =] lemma fig1Instance_source (k : Unit) : fig1Instance.source k = 0 := rfl
@[simp, grind =] lemma fig1Instance_sink (k : Unit) : fig1Instance.sink k = 2 := rfl
@[simp, grind =] lemma fig1Instance_limit (k m : Unit) : fig1Instance.limit k m = 2 := rfl

/-- Decidable adjacency instance for `fig1Instance.graph`. -/
instance instDecidableRelFig1Adj : DecidableRel fig1Instance.graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)))

/-- Arc `0 → 1` in `fig1Instance`. -/
def fig1Arc01 : fig1Instance.graph.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩

/-- Arc `0 → 2` in `fig1Instance`. -/
def fig1Arc02 : fig1Instance.graph.AdjHom 0 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Arc `1 → 2` in `fig1Instance`. -/
def fig1Arc12 : fig1Instance.graph.AdjHom 1 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Direct one-arc walk `0 → 2` in `fig1Instance`. -/
def fig1DirectWalk : TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 2 :=
  (TauCeti.ArrowWalk.nil 0).cons fig1Arc02

/-- Two-arc detour walk `0 → 1 → 2` in `fig1Instance`. -/
def fig1DetourWalk : TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 2 :=
  ((TauCeti.ArrowWalk.nil 0).cons fig1Arc01).cons fig1Arc12

lemma fig1DirectWalk_isPath : fig1DirectWalk.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, fig1DirectWalk, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_nil]
  decide

lemma fig1DetourWalk_isPath : fig1DetourWalk.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, fig1DetourWalk, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  decide

/-- Direct simple path `0 → 2` in `fig1Instance`. -/
def fig1DirectSimplePath :
    TauCeti.SimplePath fig1Instance.graph.AdjHom (fig1Instance.source ()) (fig1Instance.sink ()) :=
  ⟨fig1DirectWalk, fig1DirectWalk_isPath⟩

/-- Detour simple path `0 → 1 → 2` in `fig1Instance`. -/
def fig1DetourSimplePath :
    TauCeti.SimplePath fig1Instance.graph.AdjHom (fig1Instance.source ()) (fig1Instance.sink ()) :=
  ⟨fig1DetourWalk, fig1DetourWalk_isPath⟩

/-- The direct path `0 → 2` has metric weight `1 ≤ 2` and is therefore feasible. -/
theorem fig1DirectSimplePath_feasible : fig1Instance.IsPathFeasible () fig1DirectSimplePath := by
  rw [NDSRInstance.isPathFeasible_def]
  intro m
  change TauCeti.walkCost (fig1Instance.weight () m) fig1DirectWalk ≤ fig1Instance.limit () m
  dsimp only [fig1DirectWalk]
  rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
  simp [fig1Instance]

/-- The direct path `0 → 2` bundled as a feasible path of `fig1Instance`. -/
def fig1DirectPath : fig1Instance.FeasiblePath () :=
  ⟨fig1DirectSimplePath, fig1DirectSimplePath_feasible⟩

/-- The detour path `0 → 1 → 2` has metric weight `2 + 1 = 3 > 2` and is infeasible. -/
theorem fig1DetourSimplePath_not_feasible :
    ¬ fig1Instance.IsPathFeasible () fig1DetourSimplePath := by
  rw [NDSRInstance.isPathFeasible_def]
  push Not
  refine ⟨(), ?_⟩
  change fig1Instance.limit () () < TauCeti.walkCost (fig1Instance.weight () ()) fig1DetourWalk
  dsimp only [fig1DetourWalk]
  rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
  simp [fig1Instance]

private lemma fig1_walk_0_0 (q : TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 0) :
    q = TauCeti.ArrowWalk.nil 0 := by
  cases q with
  | nil => rfl
  | @cons y _ q' e =>
    change fig1Instance.graph.AdjHom y 0 at e
    rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact False.elim (by cases h)

private lemma fig1_walk_0_1 (q : TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 1) :
    q = (TauCeti.ArrowWalk.nil 0).cons fig1Arc01 := by
  cases q with
  | @cons y _ q' e =>
    change TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 y at q'
    change fig1Instance.graph.AdjHom y 1 at e
    rcases e.down with ⟨hy, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · subst hy
      rw [fig1_walk_0_0 q', Subsingleton.elim e fig1Arc01]
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- Every directed walk from `0` to `2` in `fig1Instance` is either `0 → 2` or `0 → 1 → 2`. -/
theorem fig1_walk_eq_direct_or_detour
    (w : TauCeti.ArrowWalk fig1Instance.graph.AdjHom
      (fig1Instance.source ()) (fig1Instance.sink ())) :
    w = fig1DirectWalk ∨ w = fig1DetourWalk := by
  cases w with
  | @cons y _ q e =>
    change TauCeti.ArrowWalk fig1Instance.graph.AdjHom 0 y at q
    change fig1Instance.graph.AdjHom y 2 at e
    rcases e.down with ⟨_, h⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
    · exact absurd h (by decide)
    · subst hy
      left
      rw [fig1_walk_0_0 q, Subsingleton.elim e fig1Arc02]
      rfl
    · subst hy
      right
      rw [fig1_walk_0_1 q, Subsingleton.elim e fig1Arc12]
      rfl

/-- `fig1DirectPath` is the unique feasible simple path from `0` to `2` in `fig1Instance`. -/
theorem fig1_feasiblePath_unique (p : fig1Instance.FeasiblePath ()) : p = fig1DirectPath := by
  rcases fig1_walk_eq_direct_or_detour p.1.1 with hw | hw
  · exact Subtype.ext (Subtype.ext hw)
  · have hp : p.1 = fig1DetourSimplePath := Subtype.ext hw
    exact False.elim (fig1DetourSimplePath_not_feasible (hp ▸ p.2))

/-- The finite set of feasible paths for `fig1Instance` is the singleton `{fig1DirectPath}`. -/
theorem fig1_feasiblePaths_eq : fig1Instance.feasiblePaths () = {fig1DirectPath} := by
  ext p
  simp [fig1_feasiblePath_unique p]

private lemma fig1_assignmentCost_activation
    (z : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost fig1Instance.activationCost z = z fig1Arc02 := by
  rw [TauCeti.assignmentCost_def, Fin.sum_univ_three]
  have h0 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 0 v,
      z e • fig1Instance.activationCost e) = z fig1Arc02 := by
    rw [Fin.sum_univ_three]
    have h00 : (∑ e : fig1Instance.graph.AdjHom 0 0, z e • fig1Instance.activationCost e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by simp [fig1Instance]
    have h01 : (∑ e : fig1Instance.graph.AdjHom 0 1, z e • fig1Instance.activationCost e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by simp [fig1Instance]
    have h02 : (∑ e : fig1Instance.graph.AdjHom 0 2, z e • fig1Instance.activationCost e) =
        z fig1Arc02 := by
      rw [Fintype.sum_eq_single fig1Arc02 fun e he ↦
        absurd (Subsingleton.elim e fig1Arc02) he]
      simp [fig1Instance]
    rw [h00, h01, h02, zero_add, zero_add]
  have h1 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 1 v,
      z e • fig1Instance.activationCost e) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by simp [fig1Instance]
  have h2 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 2 v,
      z e • fig1Instance.activationCost e) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by simp [fig1Instance]
  rw [h0, h1, h2, add_zero, add_zero]

private lemma fig1_pathObj_eq (z : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ)
    (x : ∀ k, fig1Instance.FeasiblePath k → ℝ) :
    fig1Instance.pathObj z x = z fig1Arc02 := by
  rw [fig1Instance.pathObj_def, fig1_assignmentCost_activation]
  have h0 : ∑ k : Unit, ∑ p ∈ fig1Instance.feasiblePaths k,
      fig1Instance.pathFlowCost k p * x k p = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    rw [fig1Instance.pathFlowCost_def]
    have hwc : TauCeti.walkCost (fig1Instance.flowCost k) p.1.1 = 0 :=
      TauCeti.walkCost_zero p.1.1
    rw [hwc, zero_mul]
  rw [h0, add_zero]

private lemma fig1_arcObj_eq (z : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ)
    (y : Unit → TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    fig1Instance.arcObj z y = z fig1Arc02 := by
  rw [fig1Instance.arcObj_def, fig1_assignmentCost_activation]
  have h0 : ∑ k : Unit, TauCeti.assignmentCost (fig1Instance.flowCost k) (y k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ TauCeti.assignmentCost_zero_left (y k)
  rw [h0, add_zero]

private lemma fig1_inflow_0 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.inflowAt y 0 = 0 := by
  rw [TauCeti.inflowAt_eq_sum]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact False.elim (by cases h)

private lemma fig1_outflow_0 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.outflowAt y 0 = y fig1Arc01 + y fig1Arc02 := by
  rw [TauCeti.outflowAt_eq_sum, Fin.sum_univ_three]
  have h00 : (∑ e : fig1Instance.graph.AdjHom 0 0, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact False.elim (by cases h)
  have h01 : (∑ e : fig1Instance.graph.AdjHom 0 1, y e) = y fig1Arc01 :=
    Fintype.sum_eq_single fig1Arc01 fun e he ↦ absurd (Subsingleton.elim e fig1Arc01) he
  have h02 : (∑ e : fig1Instance.graph.AdjHom 0 2, y e) = y fig1Arc02 :=
    Fintype.sum_eq_single fig1Arc02 fun e he ↦ absurd (Subsingleton.elim e fig1Arc02) he
  rw [h00, h01, h02, zero_add]

private lemma fig1_inflow_1 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.inflowAt y 1 = y fig1Arc01 := by
  rw [TauCeti.inflowAt_eq_sum, Fin.sum_univ_three]
  have h01 : (∑ e : fig1Instance.graph.AdjHom 0 1, y e) = y fig1Arc01 :=
    Fintype.sum_eq_single fig1Arc01 fun e he ↦ absurd (Subsingleton.elim e fig1Arc01) he
  have h11 : (∑ e : fig1Instance.graph.AdjHom 1 1, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h21 : (∑ e : fig1Instance.graph.AdjHom 2 1, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  rw [h01, h11, h21, add_zero, add_zero]

private lemma fig1_outflow_1 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.outflowAt y 1 = y fig1Arc12 := by
  rw [TauCeti.outflowAt_eq_sum, Fin.sum_univ_three]
  have h10 : (∑ e : fig1Instance.graph.AdjHom 1 0, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h11 : (∑ e : fig1Instance.graph.AdjHom 1 1, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h12 : (∑ e : fig1Instance.graph.AdjHom 1 2, y e) = y fig1Arc12 :=
    Fintype.sum_eq_single fig1Arc12 fun e he ↦ absurd (Subsingleton.elim e fig1Arc12) he
  rw [h10, h11, h12, zero_add, zero_add]

private lemma fig1_inflow_2 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.inflowAt y 2 = y fig1Arc02 + y fig1Arc12 := by
  rw [TauCeti.inflowAt_eq_sum, Fin.sum_univ_three]
  have h02 : (∑ e : fig1Instance.graph.AdjHom 0 2, y e) = y fig1Arc02 :=
    Fintype.sum_eq_single fig1Arc02 fun e he ↦ absurd (Subsingleton.elim e fig1Arc02) he
  have h12 : (∑ e : fig1Instance.graph.AdjHom 1 2, y e) = y fig1Arc12 :=
    Fintype.sum_eq_single fig1Arc12 fun e he ↦ absurd (Subsingleton.elim e fig1Arc12) he
  have h22 : (∑ e : fig1Instance.graph.AdjHom 2 2, y e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  rw [h02, h12, h22, add_zero]

private lemma fig1_outflow_2 (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.outflowAt y 2 = 0 := by
  rw [TauCeti.outflowAt_eq_sum]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

private lemma fig1_assignmentCost_weight (y : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost (fig1Instance.weight () ()) y =
      2 * y fig1Arc01 + y fig1Arc02 + y fig1Arc12 := by
  rw [TauCeti.assignmentCost_def, Fin.sum_univ_three]
  have h0 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 0 v,
      y e • fig1Instance.weight () () e) = 2 * y fig1Arc01 + y fig1Arc02 := by
    rw [Fin.sum_univ_three]
    have h00 : (∑ e : fig1Instance.graph.AdjHom 0 0,
        y e • fig1Instance.weight () () e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    have h01 : (∑ e : fig1Instance.graph.AdjHom 0 1,
        y e • fig1Instance.weight () () e) = 2 * y fig1Arc01 := by
      rw [Fintype.sum_eq_single fig1Arc01 fun e he ↦
        absurd (Subsingleton.elim e fig1Arc01) he]
      simp [fig1Instance]; ring
    have h02 : (∑ e : fig1Instance.graph.AdjHom 0 2,
        y e • fig1Instance.weight () () e) = y fig1Arc02 := by
      rw [Fintype.sum_eq_single fig1Arc02 fun e he ↦
        absurd (Subsingleton.elim e fig1Arc02) he]
      simp [fig1Instance]
    rw [h00, h01, h02, zero_add]
  have h1 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 1 v,
      y e • fig1Instance.weight () () e) = y fig1Arc12 := by
    rw [Fin.sum_univ_three]
    have h10 : (∑ e : fig1Instance.graph.AdjHom 1 0,
        y e • fig1Instance.weight () () e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    have h11 : (∑ e : fig1Instance.graph.AdjHom 1 1,
        y e • fig1Instance.weight () () e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    have h12 : (∑ e : fig1Instance.graph.AdjHom 1 2,
        y e • fig1Instance.weight () () e) = y fig1Arc12 := by
      rw [Fintype.sum_eq_single fig1Arc12 fun e he ↦
        absurd (Subsingleton.elim e fig1Arc12) he]
      simp [fig1Instance]
    rw [h10, h11, h12, zero_add, zero_add]
  have h2 : (∑ v : Fin 3, ∑ e : fig1Instance.graph.AdjHom 2 v,
      y e • fig1Instance.weight () () e) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  rw [h0, h1, h2, add_zero, add_assoc]

/-- Lower bound for the path-based linear relaxation on `fig1Instance`: every path-LP feasible
solution has objective cost at least `1`. -/
theorem fig1_pathLP_obj_ge {z : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ}
    {x : ∀ k, fig1Instance.FeasiblePath k → ℝ} (h : fig1Instance.IsPathLPFeasible z x) :
    1 ≤ fig1Instance.pathObj z x := by
  classical
  obtain ⟨hlink, hdem, -, -⟩ := (fig1Instance.isPathLPFeasible_def z x).mp h
  have hx1 : x () fig1DirectPath = 1 := by
    have hd := (fig1Instance.isPathDemandMet_def x).mp hdem ()
    rw [fig1_feasiblePaths_eq, Finset.sum_singleton] at hd
    exact hd
  have hl := (fig1Instance.isPathLinking_def z x).mp hlink () fig1Arc02
  have hmem : (⟨0, 2, fig1Arc02⟩ : fig1Instance.Arc) ∈ fig1DirectPath.1.1.arrows := by
    change (⟨0, 2, fig1Arc02⟩ : fig1Instance.Arc) ∈ fig1DirectWalk.arrows
    rw [fig1DirectWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
    simp
  rw [Finset.sum_filter, fig1_feasiblePaths_eq, Finset.sum_singleton] at hl
  simp only [hmem, ↓reduceIte, hx1] at hl
  rw [fig1_pathObj_eq]
  exact hl

/-- Optimal integer (and LP) arc-activation assignment for the path-based formulation on
`fig1Instance`: `z_{02} = 1` and `z_{01} = z_{12} = 0`. -/
def fig1PathZ : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 2 then 1 else 0

/-- Optimal path-flow assignment for `fig1Instance`, sending `1` unit along `fig1DirectPath`. -/
def fig1PathX : ∀ k, fig1Instance.FeasiblePath k → ℝ := fun _ _ ↦ 1

/-- The explicit integer path-based solution `(fig1PathZ, fig1PathX)` is path-ILP feasible. -/
theorem fig1_pathILP_feasible : fig1Instance.IsPathILPFeasible fig1PathZ fig1PathX := by
  classical
  rw [fig1Instance.isPathILPFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fig1Instance.isPathLinking_def]
    intro k u v a
    rw [Finset.sum_filter, fig1_feasiblePaths_eq, Finset.sum_singleton]
    split_ifs with hmem
    · have harr : fig1DirectPath.1.1.arrows = [⟨0, 2, fig1Arc02⟩] := by
        change fig1DirectWalk.arrows = [⟨0, 2, fig1Arc02⟩]
        rw [fig1DirectWalk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
        rfl
      rw [harr, List.mem_singleton] at hmem
      obtain ⟨rfl, hmem'⟩ := Sigma.mk.inj_iff.mp hmem
      obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hmem')
      simp [fig1PathX, fig1PathZ]
    · dsimp only [fig1PathZ]
      split_ifs <;> norm_num
  · rw [fig1Instance.isPathDemandMet_def]
    intro k
    rw [fig1_feasiblePaths_eq, Finset.sum_singleton]
    rfl
  · intro u v a
    dsimp only [fig1PathZ]
    split_ifs <;> simp
  · intro k p
    right
    rfl

/-- The explicit integer solution `(fig1PathZ, fig1PathX)` is also path-LP feasible. -/
theorem fig1_pathLP_feasible : fig1Instance.IsPathLPFeasible fig1PathZ fig1PathX :=
  fig1_pathILP_feasible.to_isPathLPFeasible

/-- Objective value of `(fig1PathZ, fig1PathX)` in the path-based LP on `fig1Instance` is `1`. -/
theorem fig1_pathLP_opt_eq : fig1Instance.pathObj fig1PathZ fig1PathX = 1 := by
  rw [fig1_pathObj_eq]
  simp [fig1PathZ]

/-- Lower bound for the arc-flow linear relaxation on `fig1Instance`: every arc-LP feasible
solution has objective cost at least `1 / 2`. -/
theorem fig1_arcLP_obj_ge {z : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ}
    {y : Unit → TauCeti.Assignment fig1Instance.graph.AdjHom ℝ}
    (h : fig1Instance.IsArcLPFeasible z y) :
    (1 / 2 : ℝ) ≤ fig1Instance.arcObj z y := by
  obtain ⟨hcons, hmet, hlink, -, -⟩ := (fig1Instance.isArcLPFeasible_def z y).mp h
  have hc0 := (fig1Instance.isArcFlowConserved_def y).mp hcons () 0
  have hc1 := (fig1Instance.isArcFlowConserved_def y).mp hcons () 1
  rw [fig1_outflow_0, fig1_inflow_0] at hc0
  rw [fig1_outflow_1, fig1_inflow_1] at hc1
  simp only [fig1Instance] at hc0 hc1
  norm_num at hc0 hc1
  have hwt := hmet () ()
  have hlim : fig1Instance.limit () () = 2 := rfl
  rw [fig1_assignmentCost_weight, hlim] at hwt
  have hl := hlink () fig1Arc02
  rw [fig1_arcObj_eq]
  linarith

/-- Optimal fractional arc-activation assignment for the arc-flow LP on `fig1Instance`:
`z_{01} = z_{02} = z_{12} = 1 / 2`. -/
noncomputable def fig1ArcZ : TauCeti.Assignment fig1Instance.graph.AdjHom ℝ := fun _ _ _ ↦ 1 / 2

/-- Optimal fractional arc-flow assignment for the arc-flow LP on `fig1Instance`:
`y_{01} = y_{02} = y_{12} = 1 / 2`. -/
noncomputable def fig1ArcY : Unit → TauCeti.Assignment fig1Instance.graph.AdjHom ℝ :=
  fun _ _ _ _ ↦ 1 / 2

/-- The fractional assignment `(fig1ArcZ, fig1ArcY)` is feasible for the arc-flow LP on
`fig1Instance`. -/
theorem fig1_arcLP_feasible : fig1Instance.IsArcLPFeasible fig1ArcZ fig1ArcY := by
  rw [fig1Instance.isArcLPFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fig1Instance.isArcFlowConserved_def]
    intro k v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl
    · rw [fig1_outflow_0, fig1_inflow_0]; simp [fig1ArcY, fig1Instance]; norm_num
    · rw [fig1_outflow_1, fig1_inflow_1]; simp [fig1ArcY, fig1Instance]
    · rw [fig1_outflow_2, fig1_inflow_2]; simp [fig1ArcY, fig1Instance]; norm_num
  · intro k m
    rw [fig1_assignmentCost_weight]
    simp only [fig1ArcY, fig1Instance]
    norm_num
  · intro k u v a
    simp [fig1ArcY, fig1ArcZ]
  · intro u v a
    simp only [fig1ArcZ]
    constructor <;> norm_num
  · intro k u v a
    simp only [fig1ArcY]
    constructor <;> norm_num

/-- Objective value of `(fig1ArcZ, fig1ArcY)` in the arc-flow LP on `fig1Instance` is `1 / 2`. -/
theorem fig1_arcLP_opt_eq : fig1Instance.arcObj fig1ArcZ fig1ArcY = 1 / 2 := by
  rw [fig1_arcObj_eq]
  rfl

/-- Strict dominance of the path-based LP relaxation over the arc-flow LP relaxation: `fig1Instance`
admits an arc-LP feasible solution of cost `1 / 2`, strictly less than every path-LP feasible
solution (`≥ 1`), refuting the converse of the LP projection theorem. -/
theorem fig1_obs2_converse_false :
    ∃ z y, fig1Instance.IsArcLPFeasible z y ∧
      ∀ z' x', fig1Instance.IsPathLPFeasible z' x' →
        fig1Instance.arcObj z y < fig1Instance.pathObj z' x' :=
  ⟨fig1ArcZ, fig1ArcY, fig1_arcLP_feasible,
    fun _ _ h' ↦ by linarith [fig1_arcLP_opt_eq, fig1_pathLP_obj_ge h']⟩

end FigureOne

section FigureTwo

/-- Boolean adjacency predicate for the twelve-vertex, fifteen-arc network of the fractional
path-LP counterexample. -/
def fig2AdjBool (u v : Fin 12) : Bool :=
  match u.1, v.1 with
  | 0, 3 | 0, 5 | 1, 3 | 1, 4 | 2, 4 | 2, 5
  | 3, 6 | 4, 7 | 5, 8
  | 6, 11 | 6, 9 | 7, 9 | 7, 10 | 8, 10 | 8, 11 => true
  | _, _ => false

/-- Directed graph of the twelve-vertex fractional path-LP network. -/
def fig2Graph : Digraph (Fin 12) where
  Adj u v := fig2AdjBool u v = true

lemma fig2Graph_def (u v : Fin 12) : fig2Graph.Adj u v ↔ fig2AdjBool u v = true := Iff.rfl

/-- Twelve-vertex, three-commodity NDSR instance with sources `0, 1, 2`, sinks `11, 9, 10`, unit
activation costs on `(3, 6)`, `(4, 7)`, `(5, 8)` and zero activation costs elsewhere, and zero
flow costs, weights, and limits. -/
def fig2Instance : NDSRInstance (Fin 12) (Fin 3) Unit where
  graph := fig2Graph
  source k := match k with
    | 0 => 0
    | 1 => 1
    | 2 => 2
  sink k := match k with
    | 0 => 11
    | 1 => 9
    | 2 => 10
  activationCost u v _ :=
    if (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 8) then 1 else 0
  flowCost _ := 0
  weight _ _ := 0
  limit _ _ := 0

@[simp, grind =] lemma fig2Instance_source_zero : fig2Instance.source 0 = 0 := rfl
@[simp, grind =] lemma fig2Instance_source_one : fig2Instance.source 1 = 1 := rfl
@[simp, grind =] lemma fig2Instance_source_two : fig2Instance.source 2 = 2 := rfl
@[simp, grind =] lemma fig2Instance_sink_zero : fig2Instance.sink 0 = 11 := rfl
@[simp, grind =] lemma fig2Instance_sink_one : fig2Instance.sink 1 = 9 := rfl
@[simp, grind =] lemma fig2Instance_sink_two : fig2Instance.sink 2 = 10 := rfl

/-- Decidable adjacency instance for `fig2Instance.graph`. -/
instance instDecidableRelFig2Adj : DecidableRel fig2Instance.graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (fig2AdjBool u v = true))

/-- Arc `0 → 3` in `fig2Instance`. -/
def fig2Arc03 : fig2Instance.graph.AdjHom 0 3 := ⟨rfl⟩
/-- Arc `0 → 5` in `fig2Instance`. -/
def fig2Arc05 : fig2Instance.graph.AdjHom 0 5 := ⟨rfl⟩
/-- Arc `1 → 3` in `fig2Instance`. -/
def fig2Arc13 : fig2Instance.graph.AdjHom 1 3 := ⟨rfl⟩
/-- Arc `1 → 4` in `fig2Instance`. -/
def fig2Arc14 : fig2Instance.graph.AdjHom 1 4 := ⟨rfl⟩
/-- Arc `2 → 4` in `fig2Instance`. -/
def fig2Arc24 : fig2Instance.graph.AdjHom 2 4 := ⟨rfl⟩
/-- Arc `2 → 5` in `fig2Instance`. -/
def fig2Arc25 : fig2Instance.graph.AdjHom 2 5 := ⟨rfl⟩
/-- Costly middle arc `3 → 6` in `fig2Instance`. -/
def fig2Arc36 : fig2Instance.graph.AdjHom 3 6 := ⟨rfl⟩
/-- Costly middle arc `4 → 7` in `fig2Instance`. -/
def fig2Arc47 : fig2Instance.graph.AdjHom 4 7 := ⟨rfl⟩
/-- Costly middle arc `5 → 8` in `fig2Instance`. -/
def fig2Arc58 : fig2Instance.graph.AdjHom 5 8 := ⟨rfl⟩
/-- Arc `6 → 11` in `fig2Instance`. -/
def fig2Arc611 : fig2Instance.graph.AdjHom 6 11 := ⟨rfl⟩
/-- Arc `6 → 9` in `fig2Instance`. -/
def fig2Arc69 : fig2Instance.graph.AdjHom 6 9 := ⟨rfl⟩
/-- Arc `7 → 9` in `fig2Instance`. -/
def fig2Arc79 : fig2Instance.graph.AdjHom 7 9 := ⟨rfl⟩
/-- Arc `7 → 10` in `fig2Instance`. -/
def fig2Arc710 : fig2Instance.graph.AdjHom 7 10 := ⟨rfl⟩
/-- Arc `8 → 10` in `fig2Instance`. -/
def fig2Arc810 : fig2Instance.graph.AdjHom 8 10 := ⟨rfl⟩
/-- Arc `8 → 11` in `fig2Instance`. -/
def fig2Arc811 : fig2Instance.graph.AdjHom 8 11 := ⟨rfl⟩

private lemma fig2_adj_0 {y : Fin 12} (h : fig2Instance.graph.Adj 0 y) : y = 3 ∨ y = 5 := by
  revert h; fin_cases y <;> decide

private lemma fig2_adj_1 {y : Fin 12} (h : fig2Instance.graph.Adj 1 y) : y = 3 ∨ y = 4 := by
  revert h; fin_cases y <;> decide

private lemma fig2_adj_2 {y : Fin 12} (h : fig2Instance.graph.Adj 2 y) : y = 4 ∨ y = 5 := by
  revert h; fin_cases y <;> decide

private lemma fig2_adj_3 {y : Fin 12} (h : fig2Instance.graph.Adj 3 y) : y = 6 := by
  revert h; fin_cases y <;> decide

private lemma fig2_adj_4 {y : Fin 12} (h : fig2Instance.graph.Adj 4 y) : y = 7 := by
  revert h; fin_cases y <;> decide

private lemma fig2_adj_5 {y : Fin 12} (h : fig2Instance.graph.Adj 5 y) : y = 8 := by
  revert h; fin_cases y <;> decide

/-- Every simple path for commodity `0` (`0 → 11`) in `fig2Instance` traverses either `(3, 6)` or
`(5, 8)`. -/
theorem fig2_path0_mem_middle
    (p : TauCeti.SimplePath fig2Instance.graph.AdjHom
      (fig2Instance.source 0) (fig2Instance.sink 0)) :
    (⟨3, 6, fig2Arc36⟩ : fig2Instance.Arc) ∈ p.1.arrows ∨
      ⟨5, 8, fig2Arc58⟩ ∈ p.1.arrows := by
  let C : Set (Fin 12) := {0, 3, 5}
  have hs : fig2Instance.source 0 ∈ C := by simp [C, fig2Instance]
  have ht : fig2Instance.sink 0 ∉ C := by simp [C, fig2Instance]
  obtain ⟨x, y, e, he, hxC, hyC⟩ :=
    p.1.exists_mem_arrows_source_mem_target_notMem hs ht
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hyC
  rcases hxC with rfl | rfl | rfl
  · rcases fig2_adj_0 e.down with rfl | rfl <;> simp at hyC
  · obtain rfl : y = 6 := fig2_adj_3 e.down
    left
    simpa [Subsingleton.elim e fig2Arc36] using he
  · obtain rfl : y = 8 := fig2_adj_5 e.down
    right
    simpa [Subsingleton.elim e fig2Arc58] using he

/-- Every simple path for commodity `1` (`1 → 9`) in `fig2Instance` traverses either `(3, 6)` or
`(4, 7)`. -/
theorem fig2_path1_mem_middle
    (p : TauCeti.SimplePath fig2Instance.graph.AdjHom
      (fig2Instance.source 1) (fig2Instance.sink 1)) :
    (⟨3, 6, fig2Arc36⟩ : fig2Instance.Arc) ∈ p.1.arrows ∨
      ⟨4, 7, fig2Arc47⟩ ∈ p.1.arrows := by
  let C : Set (Fin 12) := {1, 3, 4}
  have hs : fig2Instance.source 1 ∈ C := by simp [C, fig2Instance]
  have ht : fig2Instance.sink 1 ∉ C := by simp [C, fig2Instance]
  obtain ⟨x, y, e, he, hxC, hyC⟩ :=
    p.1.exists_mem_arrows_source_mem_target_notMem hs ht
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hyC
  rcases hxC with rfl | rfl | rfl
  · rcases fig2_adj_1 e.down with rfl | rfl <;> simp at hyC
  · obtain rfl : y = 6 := fig2_adj_3 e.down
    left
    simpa [Subsingleton.elim e fig2Arc36] using he
  · obtain rfl : y = 7 := fig2_adj_4 e.down
    right
    simpa [Subsingleton.elim e fig2Arc47] using he

/-- Every simple path for commodity `2` (`2 → 10`) in `fig2Instance` traverses either `(4, 7)` or
`(5, 8)`. -/
theorem fig2_path2_mem_middle
    (p : TauCeti.SimplePath fig2Instance.graph.AdjHom
      (fig2Instance.source 2) (fig2Instance.sink 2)) :
    (⟨4, 7, fig2Arc47⟩ : fig2Instance.Arc) ∈ p.1.arrows ∨
      ⟨5, 8, fig2Arc58⟩ ∈ p.1.arrows := by
  let C : Set (Fin 12) := {2, 4, 5}
  have hs : fig2Instance.source 2 ∈ C := by simp [C, fig2Instance]
  have ht : fig2Instance.sink 2 ∉ C := by simp [C, fig2Instance]
  obtain ⟨x, y, e, he, hxC, hyC⟩ :=
    p.1.exists_mem_arrows_source_mem_target_notMem hs ht
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hyC
  rcases hxC with rfl | rfl | rfl
  · rcases fig2_adj_2 e.down with rfl | rfl <;> simp at hyC
  · obtain rfl : y = 7 := fig2_adj_4 e.down
    left
    simpa [Subsingleton.elim e fig2Arc47] using he
  · obtain rfl : y = 8 := fig2_adj_5 e.down
    right
    simpa [Subsingleton.elim e fig2Arc58] using he

private lemma fig2_assignmentCost_activation
    (z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost fig2Instance.activationCost z =
      z fig2Arc36 + z fig2Arc47 + z fig2Arc58 := by
  rw [TauCeti.assignmentCost_def]
  let f : Fin 12 → ℝ := fun u ↦
    ∑ v : Fin 12, ∑ e : fig2Instance.graph.AdjHom u v, z e • fig2Instance.activationCost e
  change ∑ u : Fin 12, f u = z fig2Arc36 + z fig2Arc47 + z fig2Arc58
  have hsub : ∑ u : Fin 12, f u = ∑ u ∈ ({3, 4, 5} : Finset (Fin 12)), f u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    simp [fig2Instance, hmem.1, hmem.2.1, hmem.2.2]
  have hf3 : f 3 = z fig2Arc36 := by
    dsimp only [f]
    rw [Fintype.sum_eq_single (6 : Fin 12) fun v hv ↦ Finset.sum_eq_zero fun e _ ↦ by
      simp [fig2Instance, hv]]
    rw [Fintype.sum_eq_single fig2Arc36 fun e he ↦ absurd (Subsingleton.elim e fig2Arc36) he]
    simp [fig2Instance]
  have hf4 : f 4 = z fig2Arc47 := by
    dsimp only [f]
    rw [Fintype.sum_eq_single (7 : Fin 12) fun v hv ↦ Finset.sum_eq_zero fun e _ ↦ by
      simp [fig2Instance, hv]]
    rw [Fintype.sum_eq_single fig2Arc47 fun e he ↦ absurd (Subsingleton.elim e fig2Arc47) he]
    simp [fig2Instance]
  have hf5 : f 5 = z fig2Arc58 := by
    dsimp only [f]
    rw [Fintype.sum_eq_single (8 : Fin 12) fun v hv ↦ Finset.sum_eq_zero fun e _ ↦ by
      simp [fig2Instance, hv]]
    rw [Fintype.sum_eq_single fig2Arc58 fun e he ↦ absurd (Subsingleton.elim e fig2Arc58) he]
    simp [fig2Instance]
  have h34 : (3 : Fin 12) ∉ ({4, 5} : Finset (Fin 12)) := by decide
  have h45 : (4 : Fin 12) ∉ ({5} : Finset (Fin 12)) := by decide
  rw [hsub, Finset.sum_insert h34, Finset.sum_insert h45, Finset.sum_singleton,
    hf3, hf4, hf5, add_assoc]

private lemma fig2_pathObj_eq (z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ)
    (x : ∀ k, fig2Instance.FeasiblePath k → ℝ) :
    fig2Instance.pathObj z x = z fig2Arc36 + z fig2Arc47 + z fig2Arc58 := by
  rw [fig2Instance.pathObj_def, fig2_assignmentCost_activation]
  have h0 : ∑ k : Fin 3, ∑ p ∈ fig2Instance.feasiblePaths k,
      fig2Instance.pathFlowCost k p * x k p = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    rw [fig2Instance.pathFlowCost_def]
    have hwc : TauCeti.walkCost (fig2Instance.flowCost k) p.1.1 = 0 :=
      TauCeti.walkCost_zero p.1.1
    rw [hwc, zero_mul]
  rw [h0, add_zero]

private lemma fig2_pair_sum_ge_one {z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ}
    {x : ∀ k, fig2Instance.FeasiblePath k → ℝ} (h : fig2Instance.IsPathLPFeasible z x)
    (k : Fin 3) {u₁ v₁ u₂ v₂ : Fin 12}
    (e₁ : fig2Instance.graph.AdjHom u₁ v₁) (e₂ : fig2Instance.graph.AdjHom u₂ v₂)
    (hcov : ∀ p : fig2Instance.FeasiblePath k,
      (⟨u₁, v₁, e₁⟩ : fig2Instance.Arc) ∈ p.1.1.arrows ∨ ⟨u₂, v₂, e₂⟩ ∈ p.1.1.arrows) :
    1 ≤ z e₁ + z e₂ := by
  classical
  obtain ⟨hlink, hdem, -, hx⟩ := (fig2Instance.isPathLPFeasible_def z x).mp h
  have hdem_k : ∑ p ∈ fig2Instance.feasiblePaths k, x k p = 1 :=
    (fig2Instance.isPathDemandMet_def x).mp hdem k
  have hsum_le : ∑ p ∈ fig2Instance.feasiblePaths k, x k p ≤
      (∑ p ∈ (fig2Instance.feasiblePaths k).filter
        (fun p ↦ (⟨u₁, v₁, e₁⟩ : fig2Instance.Arc) ∈ p.1.1.arrows), x k p) +
      (∑ p ∈ (fig2Instance.feasiblePaths k).filter
        (fun p ↦ (⟨u₂, v₂, e₂⟩ : fig2Instance.Arc) ∈ p.1.1.arrows), x k p) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h0 : 0 ≤ x k p := (hx k p).1
    rcases hcov p with h1 | h2 <;>
      by_cases h1' : (⟨u₁, v₁, e₁⟩ : fig2Instance.Arc) ∈ p.1.1.arrows <;>
      by_cases h2' : (⟨u₂, v₂, e₂⟩ : fig2Instance.Arc) ∈ p.1.1.arrows <;>
      simp_all
  have hl1 : ∑ p ∈ (fig2Instance.feasiblePaths k).filter
      (fun p ↦ (⟨u₁, v₁, e₁⟩ : fig2Instance.Arc) ∈ p.1.1.arrows), x k p ≤ z e₁ := by
    convert (fig2Instance.isPathLinking_def z x).mp hlink k e₁
  have hl2 : ∑ p ∈ (fig2Instance.feasiblePaths k).filter
      (fun p ↦ (⟨u₂, v₂, e₂⟩ : fig2Instance.Arc) ∈ p.1.1.arrows), x k p ≤ z e₂ := by
    convert (fig2Instance.isPathLinking_def z x).mp hlink k e₂
  linarith

/-- For every path-LP feasible solution `(z, x)` on `fig2Instance`, the middle-arc activation
variables satisfy `1 ≤ z_{36} + z_{58}`, `1 ≤ z_{36} + z_{47}`, and `1 ≤ z_{47} + z_{58}`. -/
theorem fig2_pathLP_pair_bounds {z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ}
    {x : ∀ k, fig2Instance.FeasiblePath k → ℝ} (h : fig2Instance.IsPathLPFeasible z x) :
    1 ≤ z fig2Arc36 + z fig2Arc58 ∧
      1 ≤ z fig2Arc36 + z fig2Arc47 ∧
      1 ≤ z fig2Arc47 + z fig2Arc58 :=
  ⟨fig2_pair_sum_ge_one h 0 fig2Arc36 fig2Arc58 (fun p ↦ fig2_path0_mem_middle p.1),
   fig2_pair_sum_ge_one h 1 fig2Arc36 fig2Arc47 (fun p ↦ fig2_path1_mem_middle p.1),
   fig2_pair_sum_ge_one h 2 fig2Arc47 fig2Arc58 (fun p ↦ fig2_path2_mem_middle p.1)⟩

/-- Path-LP lower bound on `fig2Instance`: every path-LP feasible solution has cost at least
`3 / 2`. -/
theorem fig2_pathLP_obj_ge {z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ}
    {x : ∀ k, fig2Instance.FeasiblePath k → ℝ} (h : fig2Instance.IsPathLPFeasible z x) :
    (3 / 2 : ℝ) ≤ fig2Instance.pathObj z x := by
  obtain ⟨h0, h1, h2⟩ := fig2_pathLP_pair_bounds h
  rw [fig2_pathObj_eq]
  linarith

/-- Path-ILP lower bound on `fig2Instance`: every integer path-based solution has cost at least
`2`. -/
theorem fig2_pathILP_obj_ge {z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ}
    {x : ∀ k, fig2Instance.FeasiblePath k → ℝ} (h : fig2Instance.IsPathILPFeasible z x) :
    (2 : ℝ) ≤ fig2Instance.pathObj z x := by
  obtain ⟨h0, h1, h2⟩ := fig2_pathLP_pair_bounds h.to_isPathLPFeasible
  obtain ⟨-, -, hz, -⟩ := (fig2Instance.isPathILPFeasible_def z x).mp h
  rw [fig2_pathObj_eq]
  rcases hz fig2Arc36 with h36 | h36 <;>
    rcases hz fig2Arc47 with h47 | h47 <;>
    rcases hz fig2Arc58 with h58 | h58 <;>
    simp only [h36, h47, h58] at h0 h1 h2 ⊢ <;>
    linarith

/-- Construct a three-arc feasible path for commodity `k` in `fig2Instance`. -/
def mkFig2Path (k : Fin 3) {v₁ v₂ : Fin 12}
    (e₁ : fig2Instance.graph.AdjHom (fig2Instance.source k) v₁)
    (e₂ : fig2Instance.graph.AdjHom v₁ v₂)
    (e₃ : fig2Instance.graph.AdjHom v₂ (fig2Instance.sink k))
    (hnd : ([fig2Instance.source k, v₁, v₂, fig2Instance.sink k] : List (Fin 12)).Nodup) :
    fig2Instance.FeasiblePath k :=
  let w : TauCeti.ArrowWalk fig2Instance.graph.AdjHom (fig2Instance.source k)
      (fig2Instance.sink k) :=
    (((TauCeti.ArrowWalk.nil (fig2Instance.source k)).cons e₁).cons e₂).cons e₃
  have hw : w.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]
    exact hnd
  have hf : fig2Instance.IsPathFeasible k ⟨w, hw⟩ := by
    rw [NDSRInstance.isPathFeasible_def]
    intro m
    change TauCeti.walkCost (fig2Instance.weight k m) w ≤ fig2Instance.limit k m
    have hwc : TauCeti.walkCost (fig2Instance.weight k m) w = 0 := TauCeti.walkCost_zero w
    rw [hwc]
    rfl
  ⟨⟨w, hw⟩, hf⟩

/-- First path `0 → 3 → 6 → 11` for commodity `0` in `fig2Instance`. -/
def fig2Path0_1 : fig2Instance.FeasiblePath 0 :=
  mkFig2Path 0 fig2Arc03 fig2Arc36 fig2Arc611 (by decide)

lemma fig2Path0_1_def :
    fig2Path0_1 = mkFig2Path 0 fig2Arc03 fig2Arc36 fig2Arc611 (by decide) := rfl

lemma fig2Path0_1_arrows :
    fig2Path0_1.1.1.arrows = [⟨0, 3, fig2Arc03⟩, ⟨3, 6, fig2Arc36⟩, ⟨6, 11, fig2Arc611⟩] := by
  dsimp only [fig2Path0_1, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- Second path `0 → 5 → 8 → 11` for commodity `0` in `fig2Instance`. -/
def fig2Path0_2 : fig2Instance.FeasiblePath 0 :=
  mkFig2Path 0 fig2Arc05 fig2Arc58 fig2Arc811 (by decide)

lemma fig2Path0_2_def :
    fig2Path0_2 = mkFig2Path 0 fig2Arc05 fig2Arc58 fig2Arc811 (by decide) := rfl

lemma fig2Path0_2_arrows :
    fig2Path0_2.1.1.arrows = [⟨0, 5, fig2Arc05⟩, ⟨5, 8, fig2Arc58⟩, ⟨8, 11, fig2Arc811⟩] := by
  dsimp only [fig2Path0_2, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- First path `1 → 3 → 6 → 9` for commodity `1` in `fig2Instance`. -/
def fig2Path1_1 : fig2Instance.FeasiblePath 1 :=
  mkFig2Path 1 fig2Arc13 fig2Arc36 fig2Arc69 (by decide)

lemma fig2Path1_1_def :
    fig2Path1_1 = mkFig2Path 1 fig2Arc13 fig2Arc36 fig2Arc69 (by decide) := rfl

lemma fig2Path1_1_arrows :
    fig2Path1_1.1.1.arrows = [⟨1, 3, fig2Arc13⟩, ⟨3, 6, fig2Arc36⟩, ⟨6, 9, fig2Arc69⟩] := by
  dsimp only [fig2Path1_1, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- Second path `1 → 4 → 7 → 9` for commodity `1` in `fig2Instance`. -/
def fig2Path1_2 : fig2Instance.FeasiblePath 1 :=
  mkFig2Path 1 fig2Arc14 fig2Arc47 fig2Arc79 (by decide)

lemma fig2Path1_2_def :
    fig2Path1_2 = mkFig2Path 1 fig2Arc14 fig2Arc47 fig2Arc79 (by decide) := rfl

lemma fig2Path1_2_arrows :
    fig2Path1_2.1.1.arrows = [⟨1, 4, fig2Arc14⟩, ⟨4, 7, fig2Arc47⟩, ⟨7, 9, fig2Arc79⟩] := by
  dsimp only [fig2Path1_2, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- First path `2 → 4 → 7 → 10` for commodity `2` in `fig2Instance`. -/
def fig2Path2_1 : fig2Instance.FeasiblePath 2 :=
  mkFig2Path 2 fig2Arc24 fig2Arc47 fig2Arc710 (by decide)

lemma fig2Path2_1_def :
    fig2Path2_1 = mkFig2Path 2 fig2Arc24 fig2Arc47 fig2Arc710 (by decide) := rfl

lemma fig2Path2_1_arrows :
    fig2Path2_1.1.1.arrows = [⟨2, 4, fig2Arc24⟩, ⟨4, 7, fig2Arc47⟩, ⟨7, 10, fig2Arc710⟩] := by
  dsimp only [fig2Path2_1, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- Second path `2 → 5 → 8 → 10` for commodity `2` in `fig2Instance`. -/
def fig2Path2_2 : fig2Instance.FeasiblePath 2 :=
  mkFig2Path 2 fig2Arc25 fig2Arc58 fig2Arc810 (by decide)

lemma fig2Path2_2_def :
    fig2Path2_2 = mkFig2Path 2 fig2Arc25 fig2Arc58 fig2Arc810 (by decide) := rfl

lemma fig2Path2_2_arrows :
    fig2Path2_2.1.1.arrows = [⟨2, 5, fig2Arc25⟩, ⟨5, 8, fig2Arc58⟩, ⟨8, 10, fig2Arc810⟩] := by
  dsimp only [fig2Path2_2, mkFig2Path]; simp [TauCeti.ArrowWalk.arrows_cons]

/-- Optimal fractional arc-activation assignment `z = 1 / 2` on all arcs of `fig2Instance`. -/
noncomputable def fig2FracZ : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ := fun _ _ _ ↦ 1 / 2

@[simp] lemma fig2FracZ_apply {u v : Fin 12} (a : fig2Instance.graph.AdjHom u v) :
    fig2FracZ a = 1 / 2 := rfl

/-- Optimal fractional path-flow assignment splitting each commodity `0, 1, 2` equally (`1 / 2`)
between its two three-arc paths in `fig2Instance`. -/
noncomputable def fig2FracX (k : Fin 3) (p : fig2Instance.FeasiblePath k) : ℝ :=
  match k with
  | 0 => (if p = fig2Path0_1 then 1 / 2 else 0) + (if p = fig2Path0_2 then 1 / 2 else 0)
  | 1 => (if p = fig2Path1_1 then 1 / 2 else 0) + (if p = fig2Path1_2 then 1 / 2 else 0)
  | 2 => (if p = fig2Path2_1 then 1 / 2 else 0) + (if p = fig2Path2_2 then 1 / 2 else 0)

private lemma fig2_mkPath_arrows (k : Fin 3) {v₁ v₂ : Fin 12}
    (e₁ : fig2Instance.graph.AdjHom (fig2Instance.source k) v₁)
    (e₂ : fig2Instance.graph.AdjHom v₁ v₂)
    (e₃ : fig2Instance.graph.AdjHom v₂ (fig2Instance.sink k))
    (hnd : ([fig2Instance.source k, v₁, v₂, fig2Instance.sink k] : List (Fin 12)).Nodup)
    {u v : Fin 12} (a : fig2Instance.graph.AdjHom u v) :
    (⟨u, v, a⟩ : fig2Instance.Arc) ∈ (mkFig2Path k e₁ e₂ e₃ hnd).1.1.arrows →
      (u = fig2Instance.source k ∧ v = v₁) ∨ (u = v₁ ∧ v = v₂) ∨
        (u = v₂ ∧ v = fig2Instance.sink k) := by
  intro ha
  dsimp only [mkFig2Path] at ha
  rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil] at ha
  simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at ha
  rcases ha with (h | h) | h
  · exact Or.inl ⟨congrArg Sigma.fst h, congrArg (fun c : fig2Instance.Arc ↦ c.2.1) h⟩
  · exact Or.inr (Or.inl ⟨congrArg Sigma.fst h, congrArg (fun c : fig2Instance.Arc ↦ c.2.1) h⟩)
  · exact Or.inr (Or.inr ⟨congrArg Sigma.fst h, congrArg (fun c : fig2Instance.Arc ↦ c.2.1) h⟩)

private lemma fig2_mkPath_ne (k : Fin 3) {v₁ v₂ w₁ w₂ : Fin 12}
    (e₁ : fig2Instance.graph.AdjHom (fig2Instance.source k) v₁)
    (e₂ : fig2Instance.graph.AdjHom v₁ v₂)
    (e₃ : fig2Instance.graph.AdjHom v₂ (fig2Instance.sink k))
    (hnd₁ : ([fig2Instance.source k, v₁, v₂, fig2Instance.sink k] : List (Fin 12)).Nodup)
    (f₁ : fig2Instance.graph.AdjHom (fig2Instance.source k) w₁)
    (f₂ : fig2Instance.graph.AdjHom w₁ w₂)
    (f₃ : fig2Instance.graph.AdjHom w₂ (fig2Instance.sink k))
    (hnd₂ : ([fig2Instance.source k, w₁, w₂, fig2Instance.sink k] : List (Fin 12)).Nodup)
    (hne : [v₁, v₂] ≠ [w₁, w₂]) :
    mkFig2Path k e₁ e₂ e₃ hnd₁ ≠ mkFig2Path k f₁ f₂ f₃ hnd₂ := by
  intro heq
  apply hne
  have hv := congrArg (fun p : fig2Instance.FeasiblePath k ↦ p.1.1.vertices) heq
  dsimp only [mkFig2Path] at hv
  rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil] at hv
  simp only [List.concat_eq_append, List.cons_append, List.nil_append,
    List.cons.injEq, true_and, and_true] at hv
  simp [hv.1, hv.2]

lemma fig2FracX_apply_0 (p : fig2Instance.FeasiblePath 0) :
    fig2FracX 0 p = (if p = fig2Path0_1 then (1 / 2 : ℝ) else 0) +
      (if p = fig2Path0_2 then 1 / 2 else 0) := rfl

lemma fig2FracX_apply_1 (p : fig2Instance.FeasiblePath 1) :
    fig2FracX 1 p = (if p = fig2Path1_1 then (1 / 2 : ℝ) else 0) +
      (if p = fig2Path1_2 then 1 / 2 else 0) := rfl

lemma fig2FracX_apply_2 (p : fig2Instance.FeasiblePath 2) :
    fig2FracX 2 p = (if p = fig2Path2_1 then (1 / 2 : ℝ) else 0) +
      (if p = fig2Path2_2 then 1 / 2 else 0) := rfl

private lemma sum_filter_pair_half {α : Type*} [DecidableEq α] (S : Finset α) {p₁ p₂ : α}
    (P : α → Prop) [DecidablePred P] (hnot : ¬(P p₁ ∧ P p₂)) (f : α → ℝ)
    (hf : ∀ p, f p = (if p = p₁ then (1 / 2 : ℝ) else 0) +
      (if p = p₂ then 1 / 2 else 0)) :
    ∑ p ∈ S.filter P, f p ≤ 1 / 2 := by
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  by_cases h₁ : p₁ ∈ S.filter P <;> by_cases h₂ : p₂ ∈ S.filter P
  · exact absurd ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩ hnot
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

private lemma sum_pair_half {α : Type*} [DecidableEq α] (S : Finset α) {p₁ p₂ : α}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (f : α → ℝ)
    (hf : ∀ p, f p = (if p = p₁ then (1 / 2 : ℝ) else 0) +
      (if p = p₂ then 1 / 2 else 0)) :
    ∑ p ∈ S, f p = 1 := by
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [hp₁, hp₂, ↓reduceIte]
  norm_num

private lemma bounds_pair_half {α : Type*} [DecidableEq α] {p₁ p₂ : α} (hne : p₁ ≠ p₂)
    (f : α → ℝ)
    (hf : ∀ p, f p = (if p = p₁ then (1 / 2 : ℝ) else 0) +
      (if p = p₂ then 1 / 2 else 0)) (p : α) :
    0 ≤ f p ∧ f p ≤ 1 := by
  rw [hf]
  by_cases h1 : p = p₁ <;> by_cases h2 : p = p₂
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]; norm_num
  · simp [h2, hne.symm]; norm_num
  · simp [h1, h2]

/-- The fractional solution `(fig2FracZ, fig2FracX)` is path-LP feasible on `fig2Instance`. -/
theorem fig2_frac_feasible : fig2Instance.IsPathLPFeasible fig2FracZ fig2FracX := by
  classical
  rw [fig2Instance.isPathLPFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fig2Instance.isPathLinking_def]
    intro k u v a
    have hza : fig2FracZ a = 1 / 2 := rfl
    rw [hza]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have hnot : ¬((⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path0_1.1.1.arrows ∧
          (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path0_2.1.1.arrows) := by
        rintro ⟨h1, h2⟩
        have ha1 := fig2_mkPath_arrows 0 fig2Arc03 fig2Arc36 fig2Arc611 (by decide) a h1
        have ha2 := fig2_mkPath_arrows 0 fig2Arc05 fig2Arc58 fig2Arc811 (by decide) a h2
        rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ha2 with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
          simp [fig2Instance] at *
      convert sum_filter_pair_half (fig2Instance.feasiblePaths 0)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) hnot (fig2FracX 0)
        fig2FracX_apply_0
    · have hnot : ¬((⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path1_1.1.1.arrows ∧
          (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path1_2.1.1.arrows) := by
        rintro ⟨h1, h2⟩
        have ha1 := fig2_mkPath_arrows 1 fig2Arc13 fig2Arc36 fig2Arc69 (by decide) a h1
        have ha2 := fig2_mkPath_arrows 1 fig2Arc14 fig2Arc47 fig2Arc79 (by decide) a h2
        rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ha2 with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
          simp [fig2Instance] at *
      convert sum_filter_pair_half (fig2Instance.feasiblePaths 1)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) hnot (fig2FracX 1)
        fig2FracX_apply_1
    · have hnot : ¬((⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path2_1.1.1.arrows ∧
          (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path2_2.1.1.arrows) := by
        rintro ⟨h1, h2⟩
        have ha1 := fig2_mkPath_arrows 2 fig2Arc24 fig2Arc47 fig2Arc710 (by decide) a h1
        have ha2 := fig2_mkPath_arrows 2 fig2Arc25 fig2Arc58 fig2Arc810 (by decide) a h2
        rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ha2 with ⟨h', h''⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ <;>
          simp [fig2Instance] at *
      convert sum_filter_pair_half (fig2Instance.feasiblePaths 2)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) hnot (fig2FracX 2)
        fig2FracX_apply_2
  · rw [fig2Instance.isPathDemandMet_def]
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact sum_pair_half _ (fig2Instance.mem_feasiblePaths 0 fig2Path0_1)
        (fig2Instance.mem_feasiblePaths 0 fig2Path0_2) (fig2FracX 0) fig2FracX_apply_0
    · exact sum_pair_half _ (fig2Instance.mem_feasiblePaths 1 fig2Path1_1)
        (fig2Instance.mem_feasiblePaths 1 fig2Path1_2) (fig2FracX 1) fig2FracX_apply_1
    · exact sum_pair_half _ (fig2Instance.mem_feasiblePaths 2 fig2Path2_1)
        (fig2Instance.mem_feasiblePaths 2 fig2Path2_2) (fig2FracX 2) fig2FracX_apply_2
  · intro u v a
    simp only [fig2FracZ]
    constructor <;> norm_num
  · intro k p
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact bounds_pair_half (fig2_mkPath_ne 0 fig2Arc03 fig2Arc36 fig2Arc611 (by decide)
        fig2Arc05 fig2Arc58 fig2Arc811 (by decide) (by decide)) (fig2FracX 0)
        fig2FracX_apply_0 p
    · exact bounds_pair_half (fig2_mkPath_ne 1 fig2Arc13 fig2Arc36 fig2Arc69 (by decide)
        fig2Arc14 fig2Arc47 fig2Arc79 (by decide) (by decide)) (fig2FracX 1)
        fig2FracX_apply_1 p
    · exact bounds_pair_half (fig2_mkPath_ne 2 fig2Arc24 fig2Arc47 fig2Arc710 (by decide)
        fig2Arc25 fig2Arc58 fig2Arc810 (by decide) (by decide)) (fig2FracX 2)
        fig2FracX_apply_2 p

/-- Objective value of `(fig2FracZ, fig2FracX)` in the path-based LP on `fig2Instance` is
`3 / 2`. -/
theorem fig2_frac_obj : fig2Instance.pathObj fig2FracZ fig2FracX = 3 / 2 := by
  rw [fig2_pathObj_eq]
  simp only [fig2FracZ]
  norm_num

/-- Optimal integer arc-activation assignment on `fig2Instance`, activating `(3, 6)` and `(4, 7)`
together with the supporting outer arcs for `fig2Path0_1`, `fig2Path1_1`, and `fig2Path2_1`. -/
def fig2IntZ : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ := fun u v _ ↦
  if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 11) ∨
     (u = 1 ∧ v = 3) ∨ (u = 6 ∧ v = 9) ∨
     (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 7) ∨ (u = 7 ∧ v = 10) then 1 else 0

/-- Optimal integer path-flow assignment routing commodities `0, 1, 2` along `fig2Path0_1`,
`fig2Path1_1`, and `fig2Path2_1`. -/
noncomputable def fig2IntX (k : Fin 3) (p : fig2Instance.FeasiblePath k) : ℝ := by
  classical
  exact match k with
  | 0 => if p = fig2Path0_1 then 1 else 0
  | 1 => if p = fig2Path1_1 then 1 else 0
  | 2 => if p = fig2Path2_1 then 1 else 0

private lemma fig2IntX_apply_0 [DecidableEq (fig2Instance.FeasiblePath 0)]
    (p : fig2Instance.FeasiblePath 0) :
    fig2IntX 0 p = if p = fig2Path0_1 then 1 else 0 := by
  dsimp only [fig2IntX]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma fig2IntX_apply_1 [DecidableEq (fig2Instance.FeasiblePath 1)]
    (p : fig2Instance.FeasiblePath 1) :
    fig2IntX 1 p = if p = fig2Path1_1 then 1 else 0 := by
  dsimp only [fig2IntX]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma fig2IntX_apply_2 [DecidableEq (fig2Instance.FeasiblePath 2)]
    (p : fig2Instance.FeasiblePath 2) :
    fig2IntX 2 p = if p = fig2Path2_1 then 1 else 0 := by
  dsimp only [fig2IntX]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma sum_filter_single_one {α : Type*} [DecidableEq α] (S : Finset α) {p₀ : α}
    (P : α → Prop) [DecidablePred P] {c : ℝ} (himpl : P p₀ → (1 : ℝ) ≤ c) (hc0 : 0 ≤ c)
    (f : α → ℝ) (hf : ∀ p, f p = if p = p₀ then (1 : ℝ) else 0) :
    ∑ p ∈ S.filter P, f p ≤ c := by
  simp_rw [hf]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · exact himpl (Finset.mem_filter.mp hmem).2
  · exact hc0

private lemma sum_single_one {α : Type*} [DecidableEq α] (S : Finset α) {p₀ : α} (hp₀ : p₀ ∈ S)
    (f : α → ℝ) (hf : ∀ p, f p = if p = p₀ then (1 : ℝ) else 0) :
    ∑ p ∈ S, f p = 1 := by
  simp_rw [hf]
  rw [Finset.sum_ite_eq']
  simp [hp₀]

/-- The integer solution `(fig2IntZ, fig2IntX)` is path-ILP feasible on `fig2Instance`. -/
theorem fig2_int_feasible : fig2Instance.IsPathILPFeasible fig2IntZ fig2IntX := by
  classical
  rw [fig2Instance.isPathILPFeasible_def]
  have hzc : ∀ ⦃u v : Fin 12⦄ (a : fig2Instance.graph.AdjHom u v), 0 ≤ fig2IntZ a := by
    intro u v a; dsimp only [fig2IntZ]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fig2Instance.isPathLinking_def]
    intro k u v a
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have himpl : (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path0_1.1.1.arrows →
          (1 : ℝ) ≤ fig2IntZ a := by
        intro ha
        rcases fig2_mkPath_arrows 0 fig2Arc03 fig2Arc36 fig2Arc611 (by decide) a ha with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig2IntZ, fig2Instance]
      convert sum_filter_single_one (fig2Instance.feasiblePaths 0)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) himpl (hzc a)
        (fig2IntX 0) fig2IntX_apply_0
    · have himpl : (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path1_1.1.1.arrows →
          (1 : ℝ) ≤ fig2IntZ a := by
        intro ha
        rcases fig2_mkPath_arrows 1 fig2Arc13 fig2Arc36 fig2Arc69 (by decide) a ha with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig2IntZ, fig2Instance]
      convert sum_filter_single_one (fig2Instance.feasiblePaths 1)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) himpl (hzc a)
        (fig2IntX 1) fig2IntX_apply_1
    · have himpl : (⟨u, v, a⟩ : fig2Instance.Arc) ∈ fig2Path2_1.1.1.arrows →
          (1 : ℝ) ≤ fig2IntZ a := by
        intro ha
        rcases fig2_mkPath_arrows 2 fig2Arc24 fig2Arc47 fig2Arc710 (by decide) a ha with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig2IntZ, fig2Instance]
      convert sum_filter_single_one (fig2Instance.feasiblePaths 2)
        (fun p ↦ (⟨u, v, a⟩ : fig2Instance.Arc) ∈ p.1.1.arrows) himpl (hzc a)
        (fig2IntX 2) fig2IntX_apply_2
  · rw [fig2Instance.isPathDemandMet_def]
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact sum_single_one _ (fig2Instance.mem_feasiblePaths 0 fig2Path0_1)
        (fig2IntX 0) fig2IntX_apply_0
    · exact sum_single_one _ (fig2Instance.mem_feasiblePaths 1 fig2Path1_1)
        (fig2IntX 1) fig2IntX_apply_1
    · exact sum_single_one _ (fig2Instance.mem_feasiblePaths 2 fig2Path2_1)
        (fig2IntX 2) fig2IntX_apply_2
  · intro u v a
    dsimp only [fig2IntZ]
    split_ifs <;> simp
  · intro k p
    fin_cases k <;> dsimp only [fig2IntX] <;> split_ifs <;> simp

/-- Objective value of `(fig2IntZ, fig2IntX)` in the path-based ILP on `fig2Instance` is `2`. -/
theorem fig2_int_obj : fig2Instance.pathObj fig2IntZ fig2IntX = 2 := by
  rw [fig2_pathObj_eq]
  simp only [fig2IntZ]
  norm_num

/-- Strict integrality gap of the path-based LP relaxation on `fig2Instance`: the path LP
attains optimal value `3 / 2`, whereas the path ILP attains optimal value `2` (`3 / 2 < 2`). -/
theorem fig2_fractional_gap :
    (∃ z x, fig2Instance.IsPathLPFeasible z x ∧ fig2Instance.pathObj z x = 3 / 2) ∧
    (∀ z x, fig2Instance.IsPathLPFeasible z x → (3 / 2 : ℝ) ≤ fig2Instance.pathObj z x) ∧
    (∃ z x, fig2Instance.IsPathILPFeasible z x ∧ fig2Instance.pathObj z x = 2) ∧
    (∀ z x, fig2Instance.IsPathILPFeasible z x → (2 : ℝ) ≤ fig2Instance.pathObj z x) :=
  ⟨⟨fig2FracZ, fig2FracX, fig2_frac_feasible, fig2_frac_obj⟩,
   fun _ _ h ↦ fig2_pathLP_obj_ge h,
   ⟨fig2IntZ, fig2IntX, fig2_int_feasible, fig2_int_obj⟩,
   fun _ _ h ↦ fig2_pathILP_obj_ge h⟩

end FigureTwo

end Papers.arxiv_2107_01101
