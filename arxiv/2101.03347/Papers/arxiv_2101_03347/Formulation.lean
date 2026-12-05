module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, and Christophe Duhamel, "A min-max regret
approach for the Steiner Tree Problem with Interval Costs", arXiv:2101.03347,
https://arxiv.org/abs/2101.03347. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03347.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Min-Max Regret Steiner Tree Problem: Multi-Commodity Flow, Bilevel, and MILP Formulations

Mathematical formalization of Section 3 (``) of `arXiv:2101.03347`, establishing
exact equivalence between:
1. The repaired deterministic Steiner Tree Problem (STP) multi-commodity flow integer linear
   programs (undirected and bidirected) and `Papers.arxiv_2101_03347.optDetSteinerCost`;
2. The `0`–`1` bilevel integer linear program over flow-feasible edge variables and the
   combinatorial min-max regret optimal value `Papers.arxiv_2101_03347.mmrStpOptVal`;
3. The Aissi–Bazgan–Vanderpooten linearized mixed-integer linear program (MILP) with continuous
   variable `θ : ℝ` and exponential worst-case Steiner-tree cuts, including lifting of Steiner
   trees to MILP-feasible solutions, extraction of Steiner trees from MILP-feasible solutions under
   nonnegative interval bounds, exact optimal-value coincidence with
   `Papers.arxiv_2101_03347.mmrStpOptVal`, and recovery of MMR-STP optimal Steiner trees from MILP
   minimizers.

## Main declarations

- **Deterministic STP multi-commodity flow ILP**:
  `Papers.arxiv_2101_03347.sInf_detStpUndirectedFlow_eq_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.sInf_detStpDirectedFlow_eq_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.sInf_detStpDirectedFlow_proj_eq_optDetSteinerCost`.
- **Bilevel ILP reformulation**: `Papers.arxiv_2101_03347.bilevelInnerCost`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_def`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_apply`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_eq_steinerEdgeCost`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_indicator_eq_worstCase`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_eq_worstCase_of_eq_one_iff`,
  `Papers.arxiv_2101_03347.bilevelRegretObj`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_def`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_apply`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_eq_sub_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_indicator_eq_steinerRobustCost`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_eq_steinerRobustCost_of_undirectedFlow`,
  `Papers.arxiv_2101_03347.steinerRobustCost_le_bilevelRegretObj_of_subset`,
  `Papers.arxiv_2101_03347.sInf_bilevelUndirectedFlow_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.sInf_bilevelDirectedFlow_eq_mmrStpOptVal`.
- **Linearized MILP formulation**: `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`,
  `Papers.arxiv_2101_03347.isMMRSTPMIPFeasible_def`,
  `Papers.arxiv_2101_03347.isMMRSTPMIPFeasible_iff`,
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.flow`,
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.theta_le`,
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.theta_le_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`,
  `Papers.arxiv_2101_03347.isDirectedMMRSTPMIPFeasible_def`,
  `Papers.arxiv_2101_03347.isDirectedMMRSTPMIPFeasible_iff`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible.flow`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible.theta_le`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible.toUndirected`,
  `Papers.arxiv_2101_03347.mmrStpMipObj`,
  `Papers.arxiv_2101_03347.mmrStpMipObj_def`,
  `Papers.arxiv_2101_03347.mmrStpMipObj_apply`,
  `Papers.arxiv_2101_03347.mmrStpMipObj_undirectedOfDirected`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_le_mmrStpMipObj`,
  `Papers.arxiv_2101_03347.exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPMIPFeasible_of_isSteinerTree`,
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.exists_isSteinerTree_le`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible.exists_isSteinerTree_le`,
  `Papers.arxiv_2101_03347.sInf_mmrStpMipObj_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal_of_isMinOn_mip`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal_of_isMinOn_directedMip`.
- **Section 3 statement-discrepancy counterexample witnesses on `Fin 3` ($K_3$)**:
  `Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow`,
  `Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_three`,
  `Papers.arxiv_2101_03347.exists_directedArcInnerCost_ne_worstCase_fin_three`.

## Source correspondence

Corresponds to Section 3 (``) of `main.tex`
(`arXiv:2101.03347`):
- Deterministic STP multi-commodity flow ILP (``–``):
  `SimpleGraph.IsUndirectedSteinerFlow`, `SimpleGraph.IsDirectedSteinerFlow`,
  `Papers.arxiv_2101_03347.sInf_detStpUndirectedFlow_eq_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.sInf_detStpDirectedFlow_eq_optDetSteinerCost`.
- `0`–`1` bilevel ILP reformulation (``):
  `Papers.arxiv_2101_03347.bilevelInnerCost`,
  `Papers.arxiv_2101_03347.bilevelRegretObj`,
  `Papers.arxiv_2101_03347.bilevelInnerCost_indicator_eq_worstCase`,
  `Papers.arxiv_2101_03347.bilevelRegretObj_indicator_eq_steinerRobustCost`,
  `Papers.arxiv_2101_03347.sInf_bilevelUndirectedFlow_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.sInf_bilevelDirectedFlow_eq_mmrStpOptVal`.
- Linearized MILP formulation (``–``):
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`,
  `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`,
  `Papers.arxiv_2101_03347.mmrStpMipObj`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPMIPFeasible_of_isSteinerTree`,
  `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.exists_isSteinerTree_le`,
  `Papers.arxiv_2101_03347.sInf_mmrStpMipObj_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal_of_isMinOn_mip`.

## Formalization notes

Section 3 of `arXiv:2101.03347` contains four notational/formulation discrepancies that are
repaired in the definitions above:
1. **Root commodity exclusion (`k ∈ Q \ {r}`)**: Flow conservation `\eqref{eq:STP_flow}` and
   `\eqref{eq:MMR-STPFlow}` quantify over all `k ∈ Q` with right-hand side `1` if `j = r`, `-1` if
   `j = k`, and `0` otherwise. For `k = r`, summing flow conservation over all `j ∈ V` gives `0` on
   the left-hand side and `1` on the right-hand side (`j = r` matches the first branch), making the
   constraints infeasible whenever `r ∈ Q`
   (`Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow`). Restricting commodity indices
   to `k ∈ Q` with `k ≠ r` restores feasibility (`SimpleGraph.IsUndirectedSteinerFlow`,
   `SimpleGraph.IsDirectedSteinerFlow`).
2. **Projection/coupling inequalities**: Constraints `\eqref{eq:STP_projection}` and
   `\eqref{eq:MMR-STPyAndZ}` print `y_{ij}^k + y_{ij}^k ≤ x_{ij}` (`2 y_{ij}^k ≤ x_{ij}`), which for
   binary `x_{ij}, y_{ij}^k ∈ {0, 1}` forces `y_{ij}^k = 0` everywhere and is infeasible whenever
   `Q` contains a terminal `k ≠ r`
   (`Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_three`). In the undirected
   edge model this is repaired to `y k u v + y k v u ≤ x s(u, v)`, and in the bidirected arc model
   to `y k u v ≤ xDir u v` together with anti-parallel exclusion `xDir u v + xDir v u ≤ 1`.
3. **Undirected worst-case scenario indexing**: Equations `\eqref{eq:genericObj}` and
   `\eqref{eq:MMR-STPRobustCost}` sum `(l_{ij} + (u_{ij} - l_{ij}) x_{ij}) z_{ij}` over directed
   arcs `(i, j) ∈ A`. Because an undirected tree edge `{i, j}` may be oriented oppositely in `x`
   and `z` (`x_{ij} = 1`, `z_{ji} = 1`, `x_{ji} = 0`), directed arc-by-arc products assign cost
   `l_{ji}` instead of the worst-case cost `u_{ij}` to a shared undirected edge
   (`Papers.arxiv_2101_03347.exists_directedArcInnerCost_ne_worstCase_fin_three`). Indexing
   scenario weights on undirected edges `e : Sym2 V` (using `G.undirectedOfDirected xDir` in the
   bidirected model) preserves Averbakh's worst-case scenario cost.
4. **Feasible-tree vs. scenario-set symbol (`∀ Z ∈ Φ`)**: Constraint `\eqref{eq:MMR-STPRobustCost}`
   writes `∀ z ∈ Γ`, whereas Section 1 defines `Γ` as the scenario set and `Φ` as the set of
   Steiner trees; the inner minimization ranges over `Z ∈ steinerTrees G Q` (`Φ`).
-/

public section

namespace Papers.arxiv_2101_03347

open SimpleGraph

/-! ### 1. Repaired deterministic STP multi-commodity flow ILP -/

section DeterministicFlowILP

section SetOfHelper

variable {V : Type*} [Fintype V]

private lemma setOf_steinerEdgeCost_eq_image (G : SimpleGraph V) (Q : Finset V)
    (c : Sym2 V → ℝ) :
    {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧ z = steinerEdgeCost c T} =
      (fun T ↦ steinerEdgeCost c T) '' steinerTrees G Q := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_steinerTrees_iff]
  exact ⟨fun ⟨T, hT, hz⟩ ↦ ⟨T, hT, hz.symm⟩, fun ⟨T, hT, hz⟩ ↦ ⟨T, hT, hz.symm⟩⟩

end SetOfHelper

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Deterministic STP undirected multi-commodity flow equivalence**: on a connected finite graph
`G` with root terminal `r ∈ Q` and nonnegative edge costs `∀ e ∈ G.edgeSet, 0 ≤ c e`, the minimum
objective value of the undirected multi-commodity flow ILP equals `optDetSteinerCost G Q c`. -/
theorem sInf_detStpUndirectedFlow_eq_optDetSteinerCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e : Sym2 V, c e * x e} =
      optDetSteinerCost G Q c := by
  rw [sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost hG hr hc,
    setOf_steinerEdgeCost_eq_image, optDetSteinerCost_eq_sInf]

/-- **Deterministic STP bidirected multi-commodity flow equivalence**: on a connected finite graph
`G` with root terminal `r ∈ Q` and nonnegative edge costs `∀ e ∈ G.edgeSet, 0 ≤ c e`, the minimum
objective value of the bidirected multi-commodity flow ILP equals `optDetSteinerCost G Q c`. -/
theorem sInf_detStpDirectedFlow_eq_optDetSteinerCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
        z = ∑ u : V, ∑ v : V, c s(u, v) * xDir u v} =
      optDetSteinerCost G Q c := by
  rw [sInf_directedSteinerFlow_eq_sInf_steinerEdgeCost hG hr hc,
    setOf_steinerEdgeCost_eq_image, optDetSteinerCost_eq_sInf]

/-- Bidirected deterministic STP flow equivalence expressed via the undirected edge projection
`G.undirectedOfDirected xDir`. -/
theorem sInf_detStpDirectedFlow_proj_eq_optDetSteinerCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
        z = ∑ e : Sym2 V, c e * G.undirectedOfDirected xDir e} =
      optDetSteinerCost G Q c := by
  have hset :
      {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
          z = ∑ e : Sym2 V, c e * G.undirectedOfDirected xDir e} =
        {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
          z = ∑ u : V, ∑ v : V, c s(u, v) * xDir u v} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩ <;> rintro ⟨xDir, y, hflow, rfl⟩ <;> refine ⟨xDir, y, hflow, ?_⟩
    · exact sum_sym2_mul_undirectedOfDirected c (fun u v h ↦ hflow.xDir_eq_zero h)
    · exact (sum_sym2_mul_undirectedOfDirected c (fun u v h ↦ hflow.xDir_eq_zero h)).symm
  rw [hset, sInf_detStpDirectedFlow_eq_optDetSteinerCost hG hr hc]

end DeterministicFlowILP

/-! ### 2. `0`–`1` Bilevel ILP reformulation -/

section BilevelReformulation

variable {V : Type*} [Fintype V]

/-- Inner scenario cost of a subgraph `Z : G.Subgraph` induced by first-stage edge vector
`x : Sym2 V → ℝ` under interval bounds `[l, u]`:
`∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)`. -/
noncomputable def bilevelInnerCost (G : SimpleGraph V) (l u x : Sym2 V → ℝ)
    (Z : G.Subgraph) : ℝ :=
  ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)

/-- Definitional equality for `bilevelInnerCost`. -/
lemma bilevelInnerCost_def (G : SimpleGraph V) (l u x : Sym2 V → ℝ) (Z : G.Subgraph) :
    bilevelInnerCost G l u x Z = ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e) := by
  unfold bilevelInnerCost; rfl

/-- Evaluation formula for `bilevelInnerCost`. -/
@[simp, grind =]
lemma bilevelInnerCost_apply (G : SimpleGraph V) (l u x : Sym2 V → ℝ) (Z : G.Subgraph) :
    bilevelInnerCost G l u x Z = ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e) := by
  unfold bilevelInnerCost; rfl

/-- `bilevelInnerCost` agrees with `SimpleGraph.steinerEdgeCost` for the affine edge-cost function
`e ↦ l e + (u e - l e) * x e`. -/
theorem bilevelInnerCost_eq_steinerEdgeCost (G : SimpleGraph V) (l u x : Sym2 V → ℝ)
    (Z : G.Subgraph) :
    bilevelInnerCost G l u x Z = steinerEdgeCost (fun e ↦ l e + (u e - l e) * x e) Z := by
  rw [bilevelInnerCost_apply, steinerEdgeCost_apply]

/-- When `x` is the `0`–`1` edge-set indicator of `T : G.Subgraph`, `bilevelInnerCost G l u x Z`
equals `steinerEdgeCost (worstCaseSteinerScenario l u T) Z` for every `Z : G.Subgraph`. -/
theorem bilevelInnerCost_indicator_eq_worstCase {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T Z : G.Subgraph) [DecidablePred (· ∈ T.edgeSet)] :
    bilevelInnerCost G l u (fun e ↦ if e ∈ T.edgeSet then (1 : ℝ) else 0) Z =
      steinerEdgeCost (worstCaseSteinerScenario l u T) Z := by
  rw [bilevelInnerCost_apply, steinerEdgeCost_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases heT : e ∈ T.edgeSet
  · simp only [heT, ↓reduceIte, worstCaseSteinerScenario_of_mem_edgeSet heT]; ring
  · simp only [heT, ↓reduceIte, worstCaseSteinerScenario_of_notMem_edgeSet heT]; ring

/-- If a binary edge vector `x` on `G.edgeSet` satisfies `x e = 1 ↔ e ∈ T.edgeSet`, then
`bilevelInnerCost G l u x Z = steinerEdgeCost (worstCaseSteinerScenario l u T) Z` for every
`Z : G.Subgraph`. -/
theorem bilevelInnerCost_eq_worstCase_of_eq_one_iff {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    {x : Sym2 V → ℝ} {T : G.Subgraph} (hx_bin : ∀ e ∈ G.edgeSet, Optimization.IsBinary (x e))
    (hxT : ∀ e : Sym2 V, x e = 1 ↔ e ∈ T.edgeSet) (Z : G.Subgraph) :
    bilevelInnerCost G l u x Z = steinerEdgeCost (worstCaseSteinerScenario l u T) Z := by
  rw [bilevelInnerCost_apply, steinerEdgeCost_apply]
  refine Finset.sum_congr rfl fun e heZ ↦ ?_
  have heG : e ∈ G.edgeSet := Z.edgeSet_subset (Subgraph.mem_edgeFinset'.mp heZ)
  by_cases heT : e ∈ T.edgeSet
  · rw [(hxT e).mpr heT, worstCaseSteinerScenario_of_mem_edgeSet heT]; ring
  · have hx0 : x e = 0 := (hx_bin e heG).eq_zero_of_ne_one (mt (hxT e).mp heT)
    rw [hx0, worstCaseSteinerScenario_of_notMem_edgeSet heT]; ring

/-- Bilevel regret objective for edge vector `x : Sym2 V → ℝ`:
`(∑ e : Sym2 V, u e * x e) - sInf (bilevelInnerCost G l u x '' steinerTrees G Q)`. -/
noncomputable def bilevelRegretObj (G : SimpleGraph V) (Q : Finset V) (l u x : Sym2 V → ℝ) : ℝ :=
  (∑ e : Sym2 V, u e * x e) - sInf (bilevelInnerCost G l u x '' steinerTrees G Q)

/-- Definitional equality for `bilevelRegretObj`. -/
lemma bilevelRegretObj_def (G : SimpleGraph V) (Q : Finset V) (l u x : Sym2 V → ℝ) :
    bilevelRegretObj G Q l u x =
      (∑ e : Sym2 V, u e * x e) - sInf (bilevelInnerCost G l u x '' steinerTrees G Q) := by
  unfold bilevelRegretObj; rfl

/-- Evaluation formula for `bilevelRegretObj`. -/
@[simp, grind =]
lemma bilevelRegretObj_apply (G : SimpleGraph V) (Q : Finset V) (l u x : Sym2 V → ℝ) :
    bilevelRegretObj G Q l u x =
      (∑ e : Sym2 V, u e * x e) - sInf (bilevelInnerCost G l u x '' steinerTrees G Q) := by
  unfold bilevelRegretObj; rfl

/-- Reformulation of `bilevelRegretObj` via `optDetSteinerCost` at the affine scenario
`e ↦ l e + (u e - l e) * x e`. -/
theorem bilevelRegretObj_eq_sub_optDetSteinerCost (G : SimpleGraph V) (Q : Finset V)
    (l u x : Sym2 V → ℝ) :
    bilevelRegretObj G Q l u x =
      (∑ e : Sym2 V, u e * x e) -
        optDetSteinerCost G Q (fun e ↦ l e + (u e - l e) * x e) := by
  rw [bilevelRegretObj_apply, optDetSteinerCost_eq_sInf]
  exact congrArg ((∑ e : Sym2 V, u e * x e) - sInf ·)
    (Set.image_congr fun Z _ ↦ bilevelInnerCost_eq_steinerEdgeCost G l u x Z)

/-- Exact tree identity for the `0`–`1` indicator of any subgraph `T : G.Subgraph`:
`bilevelRegretObj G Q l u (if · ∈ T.edgeSet then 1 else 0) = steinerRobustCost G Q l u T`. -/
theorem bilevelRegretObj_indicator_eq_steinerRobustCost (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T : G.Subgraph) [DecidablePred (· ∈ T.edgeSet)] :
    bilevelRegretObj G Q l u (fun e ↦ if e ∈ T.edgeSet then (1 : ℝ) else 0) =
      steinerRobustCost G Q l u T := by
  have h1 : (∑ e : Sym2 V, u e * (if e ∈ T.edgeSet then (1 : ℝ) else 0)) =
      steinerEdgeCost u T := by
    rw [steinerEdgeCost_eq_sum_indicator]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ T.edgeSet <;> simp [he]
  have h2 : bilevelInnerCost G l u (fun e ↦ if e ∈ T.edgeSet then (1 : ℝ) else 0) ''
      steinerTrees G Q =
      (fun Z ↦ steinerEdgeCost (worstCaseSteinerScenario l u T) Z) '' steinerTrees G Q :=
    Set.image_congr fun Z _ ↦ bilevelInnerCost_indicator_eq_worstCase l u T Z
  rw [bilevelRegretObj_apply, h1, h2, ← optDetSteinerCost_eq_sInf, steinerRobustCost_eq_sub]

/-- If `(x, y)` is a valid undirected Steiner flow whose `1`-support is `T.edgeSet`, then
`bilevelRegretObj G Q l u x = steinerRobustCost G Q l u T`. -/
theorem bilevelRegretObj_eq_steinerRobustCost_of_undirectedFlow [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} {r : V} (l u : Sym2 V → ℝ)
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {T : G.Subgraph}
    (hflow : G.IsUndirectedSteinerFlow Q r x y)
    (hxT : ∀ e : Sym2 V, x e = 1 ↔ e ∈ T.edgeSet) :
    bilevelRegretObj G Q l u x = steinerRobustCost G Q l u T := by
  have h1 : (∑ e : Sym2 V, u e * x e) = steinerEdgeCost u T := by
    rw [steinerEdgeCost_apply, ← Finset.sum_subset (Finset.subset_univ T.edgeFinset')]
    · exact Finset.sum_congr rfl fun e he ↦ by
        rw [(hxT e).mpr (Subgraph.mem_edgeFinset'.mp he), mul_one]
    · intro e _ heT
      have he' : e ∉ T.edgeSet := mt Subgraph.mem_edgeFinset'.mpr heT
      by_cases heG : e ∈ G.edgeSet
      · rw [(hflow.x_isBinary heG).eq_zero_of_ne_one (mt (hxT e).mp he'), mul_zero]
      · rw [hflow.x_eq_zero heG, mul_zero]
  have h2 : bilevelInnerCost G l u x '' steinerTrees G Q =
      (fun Z ↦ steinerEdgeCost (worstCaseSteinerScenario l u T) Z) '' steinerTrees G Q :=
    Set.image_congr fun Z _ ↦
      bilevelInnerCost_eq_worstCase_of_eq_one_iff l u (fun _ he ↦ hflow.x_isBinary he) hxT Z
  rw [bilevelRegretObj_apply, h1, h2, ← optDetSteinerCost_eq_sInf, steinerRobustCost_eq_sub]

/-- Key pruning inequality on binary edge vectors: if `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`,
`x` is binary on `G.edgeSet` and vanishes off `G.edgeSet`, and `T ∈ steinerTrees G Q` satisfies
`T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1}`, then
`steinerRobustCost G Q l u T ≤ bilevelRegretObj G Q l u x`. -/
theorem steinerRobustCost_le_bilevelRegretObj_of_subset {G : SimpleGraph V} (Q : Finset V)
    {l u x : Sym2 V → ℝ} (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    (hx_bin : ∀ e ∈ G.edgeSet, Optimization.IsBinary (x e))
    (hx_zero : ∀ e ∉ G.edgeSet, x e = 0)
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q)
    (hsub : T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1}) :
    steinerRobustCost G Q l u T ≤ bilevelRegretObj G Q l u x := by
  classical
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | x e = 1}
  let H : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b ↦ G.Adj a b ∧ x s(a, b) = 1
      adj_sub := fun h ↦ h.1
      edge_vert := fun _ ↦ Set.mem_univ _
      symm.symm := fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩ }
  have hH_edge : H.edgeSet = E₁ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp [H, E₁, Subgraph.mem_edgeSet, mem_edgeSet]
  have hTH : T.edgeSet ⊆ H.edgeSet := hH_edge.symm ▸ hsub
  have hmono : steinerRobustCost G Q l u T ≤ steinerRobustCost G Q l u H :=
    steinerRobustCost_mono_of_edgeSet_subset Q hbounds hT hTH
  have hxH : ∀ e : Sym2 V, x e = 1 ↔ e ∈ H.edgeSet := by
    intro e
    rw [hH_edge]
    exact ⟨fun hx1 ↦ ⟨by by_contra heG; rw [hx_zero e heG] at hx1; norm_num at hx1, hx1⟩,
      fun he ↦ he.2⟩
  have h1 : steinerEdgeCost u H = ∑ e : Sym2 V, u e * x e := by
    rw [steinerEdgeCost_apply, ← Finset.sum_subset (Finset.subset_univ H.edgeFinset')]
    · exact Finset.sum_congr rfl fun e he ↦ by
        rw [(hxH e).mpr (Subgraph.mem_edgeFinset'.mp he), mul_one]
    · intro e _ heH
      have he' : e ∉ H.edgeSet := mt Subgraph.mem_edgeFinset'.mpr heH
      by_cases heG : e ∈ G.edgeSet
      · rw [(hx_bin e heG).eq_zero_of_ne_one (mt (hxH e).mp he'), mul_zero]
      · rw [hx_zero e heG, mul_zero]
  have h2 : bilevelInnerCost G l u x '' steinerTrees G Q =
      (fun Z ↦ steinerEdgeCost (worstCaseSteinerScenario l u H) Z) '' steinerTrees G Q :=
    Set.image_congr fun Z _ ↦ bilevelInnerCost_eq_worstCase_of_eq_one_iff l u hx_bin hxH Z
  have hEqH : steinerRobustCost G Q l u H = bilevelRegretObj G Q l u x := by
    rw [steinerRobustCost_eq_sub, h1, bilevelRegretObj_apply, h2, optDetSteinerCost_eq_sInf]
  exact hEqH ▸ hmono

/-- **Bilevel ILP equivalence (undirected flow variables)**: on a connected finite graph `G` with
`r ∈ Q` and `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, minimizing `bilevelRegretObj G Q l u x` over
all undirected Steiner flows `(x, y)` yields `mmrStpOptVal G Q l u`. -/
theorem sInf_bilevelUndirectedFlow_eq_mmrStpOptVal [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {Q : Finset V} {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) :
    sInf {v : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ v = bilevelRegretObj G Q l u x} =
      mmrStpOptVal G Q l u := by
  let S_B : Set ℝ :=
    {v : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ v = bilevelRegretObj G Q l u x}
  let S_T : Set ℝ := steinerRobustCost G Q l u '' steinerTrees G Q
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  have hT_ne : S_T.Nonempty := ⟨steinerRobustCost G Q l u T₀, T₀, hT₀, rfl⟩
  have hTB : S_T ⊆ S_B := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨x, y, hflow, hxT, _⟩ :=
      (mem_steinerTrees_iff.mp hT).exists_isUndirectedSteinerFlow hr
    exact ⟨x, y, hflow,
      (bilevelRegretObj_eq_steinerRobustCost_of_undirectedFlow l u hflow hxT).symm⟩
  have hB_bdd : BddBelow S_B := by
    refine ⟨mmrStpOptVal G Q l u, ?_⟩
    rintro v ⟨x, y, hflow, rfl⟩
    obtain ⟨T, hT, hsub⟩ := hflow.exists_isSteinerTree_subset hr
    have hT_mem : T ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hT
    exact (mmrStpOptVal_le hT_mem).trans
      (steinerRobustCost_le_bilevelRegretObj_of_subset Q hbounds
        (fun _ he ↦ hflow.x_isBinary he) (fun _ he ↦ hflow.x_eq_zero he) hT_mem hsub)
  rw [mmrStpOptVal_apply]
  refine le_antisymm ?_ ?_
  · exact le_csInf hT_ne fun v hv ↦ csInf_le hB_bdd (hTB hv)
  · refine le_csInf (hT_ne.mono hTB) ?_
    rintro v ⟨x, y, hflow, rfl⟩
    obtain ⟨T, hT, hsub⟩ := hflow.exists_isSteinerTree_subset hr
    have hT_mem : T ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hT
    rw [← mmrStpOptVal_apply]
    exact (mmrStpOptVal_le hT_mem).trans
      (steinerRobustCost_le_bilevelRegretObj_of_subset Q hbounds
        (fun _ he ↦ hflow.x_isBinary he) (fun _ he ↦ hflow.x_eq_zero he) hT_mem hsub)

/-- **Bilevel ILP equivalence (bidirected arc flow variables)**: on a connected finite graph `G`
with `r ∈ Q` and `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, minimizing
`bilevelRegretObj G Q l u (G.undirectedOfDirected xDir)` over all bidirected Steiner flows
`(xDir, y)` yields `mmrStpOptVal G Q l u`. -/
theorem sInf_bilevelDirectedFlow_eq_mmrStpOptVal [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {Q : Finset V} {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) :
    sInf {v : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
        v = bilevelRegretObj G Q l u (G.undirectedOfDirected xDir)} =
      mmrStpOptVal G Q l u := by
  let S_D : Set ℝ :=
    {v : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
      v = bilevelRegretObj G Q l u (G.undirectedOfDirected xDir)}
  let S_U : Set ℝ :=
    {v : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ v = bilevelRegretObj G Q l u x}
  let S_T : Set ℝ := steinerRobustCost G Q l u '' steinerTrees G Q
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  have hT_ne : S_T.Nonempty := ⟨steinerRobustCost G Q l u T₀, T₀, hT₀, rfl⟩
  have hTD : S_T ⊆ S_D := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨xDir, y, hflow, hxT, _⟩ :=
      (mem_steinerTrees_iff.mp hT).exists_isDirectedSteinerFlow hr
    exact ⟨xDir, y, hflow,
      (bilevelRegretObj_eq_steinerRobustCost_of_undirectedFlow l u hflow.toUndirected hxT).symm⟩
  have hDU : S_D ⊆ S_U := by
    rintro v ⟨xDir, y, hflow, rfl⟩
    exact ⟨G.undirectedOfDirected xDir, y, hflow.toUndirected, rfl⟩
  have hU_bdd : BddBelow S_U := by
    refine ⟨mmrStpOptVal G Q l u, ?_⟩
    rintro v ⟨x, y, hflow, rfl⟩
    obtain ⟨T, hT, hsub⟩ := hflow.exists_isSteinerTree_subset hr
    have hT_mem : T ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hT
    exact (mmrStpOptVal_le hT_mem).trans
      (steinerRobustCost_le_bilevelRegretObj_of_subset Q hbounds
        (fun _ he ↦ hflow.x_isBinary he) (fun _ he ↦ hflow.x_eq_zero he) hT_mem hsub)
  have h_le : sInf S_U ≤ sInf S_D :=
    le_csInf (hT_ne.mono hTD) fun v hv ↦ csInf_le hU_bdd (hDU hv)
  have h_ge : sInf S_D ≤ mmrStpOptVal G Q l u := by
    rw [mmrStpOptVal_apply]
    exact le_csInf hT_ne fun v hv ↦ csInf_le (hU_bdd.mono hDU) (hTD hv)
  exact le_antisymm h_ge ((sInf_bilevelUndirectedFlow_eq_mmrStpOptVal hG hr hbounds).symm ▸ h_le)

end BilevelReformulation

/-! ### 3. Linearized MILP formulation -/

section LinearizedMILP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the linearized undirected MMR-STP mixed-integer linear program:
`(x, y)` is a valid undirected Steiner flow for `(Q, r)` on `G`, and `θ` satisfies all worst-case
Steiner-tree optimality cuts `θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)` for
`Z ∈ steinerTrees G Q`. -/
def IsMMRSTPMIPFeasible (G : SimpleGraph V) (Q : Finset V) (r : V) (l u : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) : Prop :=
  G.IsUndirectedSteinerFlow Q r x y ∧
    ∀ Z ∈ steinerTrees G Q, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)

/-- Definitional equality for `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`. -/
lemma isMMRSTPMIPFeasible_def (G : SimpleGraph V) (Q : Finset V) (r : V) (l u : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) :
    IsMMRSTPMIPFeasible G Q r l u x y θ =
      (G.IsUndirectedSteinerFlow Q r x y ∧
        ∀ Z ∈ steinerTrees G Q, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)) := by
  unfold IsMMRSTPMIPFeasible; rfl

/-- Characterization of `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`. -/
@[simp, grind =]
lemma isMMRSTPMIPFeasible_iff {G : SimpleGraph V} {Q : Finset V} {r : V} {l u : Sym2 V → ℝ}
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ} :
    IsMMRSTPMIPFeasible G Q r l u x y θ ↔
      G.IsUndirectedSteinerFlow Q r x y ∧
        ∀ Z ∈ steinerTrees G Q, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e) := Iff.rfl

/-- Underlying undirected Steiner flow of an `IsMMRSTPMIPFeasible` solution. -/
theorem IsMMRSTPMIPFeasible.flow {G : SimpleGraph V} {Q : Finset V} {r : V} {l u : Sym2 V → ℝ}
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsMMRSTPMIPFeasible G Q r l u x y θ) :
    G.IsUndirectedSteinerFlow Q r x y := h.1

/-- Worst-case tree cut inequality for an `IsMMRSTPMIPFeasible` solution. -/
theorem IsMMRSTPMIPFeasible.theta_le {G : SimpleGraph V} {Q : Finset V} {r : V} {l u : Sym2 V → ℝ}
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsMMRSTPMIPFeasible G Q r l u x y θ) {Z : G.Subgraph} (hZ : Z ∈ steinerTrees G Q) :
    θ ≤ bilevelInnerCost G l u x Z := h.2 Z hZ

/-- On a connected graph `G`, any `IsMMRSTPMIPFeasible` solution satisfies
`θ ≤ optDetSteinerCost G Q (fun e ↦ l e + (u e - l e) * x e)`. -/
theorem IsMMRSTPMIPFeasible.theta_le_optDetSteinerCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} {l u : Sym2 V → ℝ} {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsMMRSTPMIPFeasible G Q r l u x y θ) :
    θ ≤ optDetSteinerCost G Q (fun e ↦ l e + (u e - l e) * x e) :=
  le_optDetSteinerCost hG fun Z hZ ↦ by
    rw [← bilevelInnerCost_eq_steinerEdgeCost]
    exact h.theta_le hZ

/-- Feasibility predicate for the linearized bidirected MMR-STP mixed-integer linear program:
`(xDir, y)` is a valid bidirected Steiner flow for `(Q, r)` on `G`, and `θ` satisfies all
worst-case Steiner-tree optimality cuts evaluated on `G.undirectedOfDirected xDir`. -/
def IsDirectedMMRSTPMIPFeasible (G : SimpleGraph V) (Q : Finset V) (r : V) (l u : Sym2 V → ℝ)
    (xDir : V → V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) : Prop :=
  G.IsDirectedSteinerFlow Q r xDir y ∧
    ∀ Z ∈ steinerTrees G Q,
      θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * G.undirectedOfDirected xDir e)

/-- Definitional equality for `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`. -/
lemma isDirectedMMRSTPMIPFeasible_def (G : SimpleGraph V) (Q : Finset V) (r : V)
    (l u : Sym2 V → ℝ) (xDir : V → V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) :
    IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ =
      (G.IsDirectedSteinerFlow Q r xDir y ∧
        ∀ Z ∈ steinerTrees G Q,
          θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * G.undirectedOfDirected xDir e)) := by
  unfold IsDirectedMMRSTPMIPFeasible; rfl

/-- Characterization of `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`. -/
@[simp, grind =]
lemma isDirectedMMRSTPMIPFeasible_iff {G : SimpleGraph V} {Q : Finset V} {r : V}
    {l u : Sym2 V → ℝ} {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ} :
    IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ ↔
      G.IsDirectedSteinerFlow Q r xDir y ∧
        ∀ Z ∈ steinerTrees G Q,
          θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * G.undirectedOfDirected xDir e) := Iff.rfl

/-- Underlying bidirected Steiner flow of an `IsDirectedMMRSTPMIPFeasible` solution. -/
theorem IsDirectedMMRSTPMIPFeasible.flow {G : SimpleGraph V} {Q : Finset V} {r : V}
    {l u : Sym2 V → ℝ} {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ) :
    G.IsDirectedSteinerFlow Q r xDir y := h.1

/-- Worst-case tree cut inequality for an `IsDirectedMMRSTPMIPFeasible` solution. -/
theorem IsDirectedMMRSTPMIPFeasible.theta_le {G : SimpleGraph V} {Q : Finset V} {r : V}
    {l u : Sym2 V → ℝ} {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ) {Z : G.Subgraph}
    (hZ : Z ∈ steinerTrees G Q) :
    θ ≤ bilevelInnerCost G l u (G.undirectedOfDirected xDir) Z := h.2 Z hZ

/-- Projecting a bidirected MILP-feasible solution `(xDir, y, θ)` via `G.undirectedOfDirected xDir`
yields an undirected MILP-feasible solution `(G.undirectedOfDirected xDir, y, θ)`. -/
theorem IsDirectedMMRSTPMIPFeasible.toUndirected {G : SimpleGraph V} {Q : Finset V} {r : V}
    {l u : Sym2 V → ℝ} {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (h : IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ) :
    IsMMRSTPMIPFeasible G Q r l u (G.undirectedOfDirected xDir) y θ :=
  ⟨h.1.toUndirected, h.2⟩

end LinearizedMILP

section MipObjective

variable {V : Type*} [Fintype V]

/-- Linearized MILP objective function: `(∑ e : Sym2 V, u e * x e) - θ`. -/
noncomputable def mmrStpMipObj (u x : Sym2 V → ℝ) (θ : ℝ) : ℝ :=
  (∑ e : Sym2 V, u e * x e) - θ

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrStpMipObj`. -/
lemma mmrStpMipObj_def (u x : Sym2 V → ℝ) (θ : ℝ) :
    mmrStpMipObj u x θ = (∑ e : Sym2 V, u e * x e) - θ := by
  unfold mmrStpMipObj; rfl

/-- Evaluation formula for `Papers.arxiv_2101_03347.mmrStpMipObj`. -/
@[simp, grind =]
lemma mmrStpMipObj_apply (u x : Sym2 V → ℝ) (θ : ℝ) :
    mmrStpMipObj u x θ = (∑ e : Sym2 V, u e * x e) - θ := by
  unfold mmrStpMipObj; rfl

/-- Expressing `mmrStpMipObj` on `G.undirectedOfDirected xDir` as a directed arc sum when `xDir`
vanishes off `G.Adj`. -/
theorem mmrStpMipObj_undirectedOfDirected {G : SimpleGraph V} (u : Sym2 V → ℝ)
    {xDir : V → V → ℝ} (hx0 : ∀ a b, ¬ G.Adj a b → xDir a b = 0) (θ : ℝ) :
    mmrStpMipObj u (G.undirectedOfDirected xDir) θ =
      (∑ a : V, ∑ b : V, u s(a, b) * xDir a b) - θ := by
  rw [mmrStpMipObj_apply, sum_sym2_mul_undirectedOfDirected u hx0]

end MipObjective

section LinearizedMILPEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a connected graph `G`, the linearized MILP objective dominates `bilevelRegretObj` on every
`IsMMRSTPMIPFeasible` tuple `(x, y, θ)`. -/
theorem bilevelRegretObj_le_mmrStpMipObj {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} {l u x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (hfeas : IsMMRSTPMIPFeasible G Q r l u x y θ) :
    bilevelRegretObj G Q l u x ≤ mmrStpMipObj u x θ := by
  have hθ := hfeas.theta_le_optDetSteinerCost hG
  rw [bilevelRegretObj_eq_sub_optDetSteinerCost, mmrStpMipObj_apply]
  linarith

/-- Soundness (lifting) for the bidirected MILP: any Steiner tree `T ∈ steinerTrees G Q` with root
`r ∈ Q` lifts to a bidirected MILP-feasible tuple `(xDir, y, θ)` whose objective equals
`steinerRobustCost G Q l u T`. -/
theorem exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) (l u : Sym2 V → ℝ) {T : G.Subgraph}
    (hT : G.IsSteinerTree (Q : Set V) T) :
    ∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ ∧
      (∀ e : Sym2 V, G.undirectedOfDirected xDir e = 1 ↔ e ∈ T.edgeSet) ∧
      mmrStpMipObj u (G.undirectedOfDirected xDir) θ = steinerRobustCost G Q l u T := by
  obtain ⟨xDir, y, hflow, hxT, hcost⟩ := hT.exists_isDirectedSteinerFlow hr
  let θ : ℝ := optDetSteinerCost G Q (worstCaseSteinerScenario l u T)
  have hcut : ∀ Z ∈ steinerTrees G Q,
      θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * G.undirectedOfDirected xDir e) := by
    intro Z hZ
    rw [← bilevelInnerCost_apply,
      bilevelInnerCost_eq_worstCase_of_eq_one_iff l u
        (fun _ he ↦ hflow.toUndirected.x_isBinary he) hxT Z]
    exact optDetSteinerCost_le hZ
  have hobj : mmrStpMipObj u (G.undirectedOfDirected xDir) θ = steinerRobustCost G Q l u T := by
    rw [mmrStpMipObj_undirectedOfDirected u (fun a b h ↦ hflow.xDir_eq_zero h), hcost u,
      steinerRobustCost_eq_sub]
  exact ⟨xDir, y, θ, ⟨hflow, hcut⟩, hxT, hobj⟩

/-- Soundness (lifting) for the undirected MILP: any Steiner tree `T ∈ steinerTrees G Q` with root
`r ∈ Q` lifts to an undirected MILP-feasible tuple `(x, y, θ)` whose objective equals
`steinerRobustCost G Q l u T`. -/
theorem exists_isMMRSTPMIPFeasible_of_isSteinerTree {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) (l u : Sym2 V → ℝ) {T : G.Subgraph}
    (hT : G.IsSteinerTree (Q : Set V) T) :
    ∃ x y θ, IsMMRSTPMIPFeasible G Q r l u x y θ ∧
      (∀ e : Sym2 V, x e = 1 ↔ e ∈ T.edgeSet) ∧
      mmrStpMipObj u x θ = steinerRobustCost G Q l u T := by
  obtain ⟨xDir, y, θ, hfeas, hxT, hobj⟩ :=
    exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree hr l u hT
  exact ⟨G.undirectedOfDirected xDir, y, θ, hfeas.toUndirected, hxT, hobj⟩

/-- Completeness (tree extraction) for the undirected MILP: when `r ∈ Q` and
`∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, any `(x, y, θ)` satisfying `IsMMRSTPMIPFeasible` contains a
Steiner tree `T ∈ steinerTrees G Q` in `{e ∈ G.edgeSet | x e = 1}` with
`steinerRobustCost G Q l u T ≤ mmrStpMipObj u x θ`. -/
theorem IsMMRSTPMIPFeasible.exists_isSteinerTree_le {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (hfeas : IsMMRSTPMIPFeasible G Q r l u x y θ) :
    ∃ T ∈ steinerTrees G Q, T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1} ∧
      steinerRobustCost G Q l u T ≤ mmrStpMipObj u x θ := by
  obtain ⟨T, hT, hsub⟩ := hfeas.flow.exists_isSteinerTree_subset hr
  have hT_mem : T ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hT
  have hRob_le_bil : steinerRobustCost G Q l u T ≤ bilevelRegretObj G Q l u x :=
    steinerRobustCost_le_bilevelRegretObj_of_subset Q hbounds
      (fun _ he ↦ hfeas.flow.x_isBinary he) (fun _ he ↦ hfeas.flow.x_eq_zero he) hT_mem hsub
  have hNe : (steinerTrees G Q).Nonempty := ⟨T, hT_mem⟩
  have hθ_le : θ ≤ sInf (bilevelInnerCost G l u x '' steinerTrees G Q) :=
    le_csInf (hNe.image _) (by rintro _ ⟨Z, hZ, rfl⟩; exact hfeas.theta_le hZ)
  have hBil_le_mip : bilevelRegretObj G Q l u x ≤ mmrStpMipObj u x θ := by
    rw [bilevelRegretObj_apply, mmrStpMipObj_apply]
    linarith
  exact ⟨T, hT_mem, hsub, hRob_le_bil.trans hBil_le_mip⟩

/-- Completeness (tree extraction) for the bidirected MILP: when `r ∈ Q` and
`∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, any `(xDir, y, θ)` satisfying `IsDirectedMMRSTPMIPFeasible`
contains a Steiner tree `T ∈ steinerTrees G Q` in
`{e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1}` with
`steinerRobustCost G Q l u T ≤ mmrStpMipObj u (G.undirectedOfDirected xDir) θ`. -/
theorem IsDirectedMMRSTPMIPFeasible.exists_isSteinerTree_le {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (hfeas : IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ) :
    ∃ T ∈ steinerTrees G Q,
      T.edgeSet ⊆ {e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1} ∧
      steinerRobustCost G Q l u T ≤ mmrStpMipObj u (G.undirectedOfDirected xDir) θ :=
  hfeas.toUndirected.exists_isSteinerTree_le hr hbounds

/-- **Exact MILP optimal-value theorem (undirected)**: on a connected finite graph `G` with `r ∈ Q`
and `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, the infimum of `mmrStpMipObj u x θ` over all undirected
MILP-feasible tuples `(x, y, θ)` equals `mmrStpOptVal G Q l u`. -/
theorem sInf_mmrStpMipObj_eq_mmrStpOptVal {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) :
    sInf {v : ℝ | ∃ x y θ, IsMMRSTPMIPFeasible G Q r l u x y θ ∧ v = mmrStpMipObj u x θ} =
      mmrStpOptVal G Q l u := by
  let S_M : Set ℝ :=
    {v : ℝ | ∃ x y θ, IsMMRSTPMIPFeasible G Q r l u x y θ ∧ v = mmrStpMipObj u x θ}
  let S_T : Set ℝ := steinerRobustCost G Q l u '' steinerTrees G Q
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  have hT_ne : S_T.Nonempty := ⟨steinerRobustCost G Q l u T₀, T₀, hT₀, rfl⟩
  have hTM : S_T ⊆ S_M := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨x, y, θ, hfeas, _, hobj⟩ :=
      exists_isMMRSTPMIPFeasible_of_isSteinerTree hr l u (mem_steinerTrees_iff.mp hT)
    exact ⟨x, y, θ, hfeas, hobj.symm⟩
  have hM_bdd : BddBelow S_M := by
    refine ⟨mmrStpOptVal G Q l u, ?_⟩
    rintro v ⟨x, y, θ, hfeas, rfl⟩
    obtain ⟨T, hT, _, hle⟩ := hfeas.exists_isSteinerTree_le hr hbounds
    exact (mmrStpOptVal_le hT).trans hle
  rw [mmrStpOptVal_apply]
  refine le_antisymm ?_ ?_
  · exact le_csInf hT_ne fun v hv ↦ csInf_le hM_bdd (hTM hv)
  · refine le_csInf (hT_ne.mono hTM) ?_
    rintro v ⟨x, y, θ, hfeas, rfl⟩
    obtain ⟨T, hT, _, hle⟩ := hfeas.exists_isSteinerTree_le hr hbounds
    rw [← mmrStpOptVal_apply]
    exact (mmrStpOptVal_le hT).trans hle

/-- **Exact MILP optimal-value theorem (bidirected)**: on a connected finite graph `G` with `r ∈ Q`
and `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, the infimum of
`mmrStpMipObj u (G.undirectedOfDirected xDir) θ` over all bidirected MILP-feasible tuples
`(xDir, y, θ)` equals `mmrStpOptVal G Q l u`. -/
theorem sInf_directedMmrStpMipObj_eq_mmrStpOptVal {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) :
    sInf {v : ℝ | ∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ ∧
        v = mmrStpMipObj u (G.undirectedOfDirected xDir) θ} =
      mmrStpOptVal G Q l u := by
  let S_D : Set ℝ :=
    {v : ℝ | ∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ ∧
      v = mmrStpMipObj u (G.undirectedOfDirected xDir) θ}
  let S_M : Set ℝ :=
    {v : ℝ | ∃ x y θ, IsMMRSTPMIPFeasible G Q r l u x y θ ∧ v = mmrStpMipObj u x θ}
  let S_T : Set ℝ := steinerRobustCost G Q l u '' steinerTrees G Q
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  have hT_ne : S_T.Nonempty := ⟨steinerRobustCost G Q l u T₀, T₀, hT₀, rfl⟩
  have hTD : S_T ⊆ S_D := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨xDir, y, θ, hfeas, _, hobj⟩ :=
      exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree hr l u (mem_steinerTrees_iff.mp hT)
    exact ⟨xDir, y, θ, hfeas, hobj.symm⟩
  have hDM : S_D ⊆ S_M := by
    rintro v ⟨xDir, y, θ, hfeas, rfl⟩
    exact ⟨G.undirectedOfDirected xDir, y, θ, hfeas.toUndirected, rfl⟩
  have hM_bdd : BddBelow S_M := by
    refine ⟨mmrStpOptVal G Q l u, ?_⟩
    rintro v ⟨x, y, θ, hfeas, rfl⟩
    obtain ⟨T, hT, _, hle⟩ := hfeas.exists_isSteinerTree_le hr hbounds
    exact (mmrStpOptVal_le hT).trans hle
  have h_le : sInf S_M ≤ sInf S_D :=
    le_csInf (hT_ne.mono hTD) fun v hv ↦ csInf_le hM_bdd (hDM hv)
  have h_ge : sInf S_D ≤ mmrStpOptVal G Q l u := by
    rw [mmrStpOptVal_apply]
    exact le_csInf hT_ne fun v hv ↦ csInf_le (hM_bdd.mono hDM) (hTD hv)
  exact le_antisymm h_ge ((sInf_mmrStpMipObj_eq_mmrStpOptVal hG hr hbounds).symm ▸ h_le)

/-- **Optimal Steiner tree extraction from any undirected MILP minimizer**: when `r ∈ Q` and
`∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, any minimizer `(x, y, θ)` of `mmrStpMipObj` over the
undirected MILP feasible set yields an MMR-STP optimal Steiner tree `T` in `{e ∈ G.edgeSet |
x e = 1}` attaining `steinerRobustCost G Q l u T = mmrStpMipObj u x θ`. -/
theorem exists_isMMRSTPOptimal_of_isMinOn_mip {G : SimpleGraph V} {Q : Finset V} {r : V}
    (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (hfeas : IsMMRSTPMIPFeasible G Q r l u x y θ)
    (hmin : IsMinOn (fun p : (Sym2 V → ℝ) × (V → V → V → ℝ) × ℝ ↦
        mmrStpMipObj u p.1 p.2.2)
      {p | IsMMRSTPMIPFeasible G Q r l u p.1 p.2.1 p.2.2} (x, y, θ)) :
    ∃ T : G.Subgraph, IsMMRSTPOptimal G Q l u T ∧
      T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1} ∧
      steinerRobustCost G Q l u T = mmrStpMipObj u x θ := by
  obtain ⟨T, hT, hsub, hle⟩ := hfeas.exists_isSteinerTree_le hr hbounds
  have h_le_all : ∀ T' ∈ steinerTrees G Q,
      mmrStpMipObj u x θ ≤ steinerRobustCost G Q l u T' := by
    intro T' hT'
    obtain ⟨x', y', θ', hfeas', _, hobj'⟩ :=
      exists_isMMRSTPMIPFeasible_of_isSteinerTree hr l u (mem_steinerTrees_iff.mp hT')
    have hm : mmrStpMipObj u x θ ≤ mmrStpMipObj u x' θ' := isMinOn_iff.mp hmin (x', y', θ') hfeas'
    exact hobj' ▸ hm
  have hEq : steinerRobustCost G Q l u T = mmrStpMipObj u x θ :=
    le_antisymm hle (h_le_all T hT)
  refine ⟨T, isMMRSTPOptimal_iff.mpr ⟨hT, isMinOn_iff.mpr fun T' hT' ↦ ?_⟩, hsub, hEq⟩
  exact hEq.trans_le (h_le_all T' hT')

/-- **Optimal Steiner tree extraction from any bidirected MILP minimizer**: when `r ∈ Q` and
`∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`, any minimizer `(xDir, y, θ)` of
`mmrStpMipObj u (G.undirectedOfDirected xDir) θ` over the bidirected MILP feasible set yields an
MMR-STP optimal Steiner tree `T` in `{e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1}`
attaining `steinerRobustCost G Q l u T = mmrStpMipObj u (G.undirectedOfDirected xDir) θ`. -/
theorem exists_isMMRSTPOptimal_of_isMinOn_directedMip {G : SimpleGraph V} {Q : Finset V} {r : V}
    (hr : r ∈ Q) {l u : Sym2 V → ℝ}
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    {xDir : V → V → ℝ} {y : V → V → V → ℝ} {θ : ℝ}
    (hfeas : IsDirectedMMRSTPMIPFeasible G Q r l u xDir y θ)
    (hmin : IsMinOn (fun p : (V → V → ℝ) × (V → V → V → ℝ) × ℝ ↦
        mmrStpMipObj u (G.undirectedOfDirected p.1) p.2.2)
      {p | IsDirectedMMRSTPMIPFeasible G Q r l u p.1 p.2.1 p.2.2} (xDir, y, θ)) :
    ∃ T : G.Subgraph, IsMMRSTPOptimal G Q l u T ∧
      T.edgeSet ⊆ {e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1} ∧
      steinerRobustCost G Q l u T = mmrStpMipObj u (G.undirectedOfDirected xDir) θ := by
  obtain ⟨T, hT, hsub, hle⟩ := hfeas.exists_isSteinerTree_le hr hbounds
  have h_le_all : ∀ T' ∈ steinerTrees G Q,
      mmrStpMipObj u (G.undirectedOfDirected xDir) θ ≤ steinerRobustCost G Q l u T' := by
    intro T' hT'
    obtain ⟨xDir', y', θ', hfeas', _, hobj'⟩ :=
      exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree hr l u (mem_steinerTrees_iff.mp hT')
    have hm : mmrStpMipObj u (G.undirectedOfDirected xDir) θ ≤
        mmrStpMipObj u (G.undirectedOfDirected xDir') θ' :=
      isMinOn_iff.mp hmin (xDir', y', θ') hfeas'
    exact hobj' ▸ hm
  have hEq : steinerRobustCost G Q l u T = mmrStpMipObj u (G.undirectedOfDirected xDir) θ :=
    le_antisymm hle (h_le_all T hT)
  refine ⟨T, isMMRSTPOptimal_iff.mpr ⟨hT, isMinOn_iff.mpr fun T' hT' ↦ ?_⟩, hsub, hEq⟩
  exact hEq.trans_le (h_le_all T' hT')

end LinearizedMILPEquivalence

/-! ### 4. Section 3 statement-discrepancy counterexample witnesses -/

section DiscrepancyWitnesses

/-- **Statement discrepancy 1 witness (root commodity `k = r`)**: on any finite graph `G` with
`r ∈ Q`, imposing the literal multi-commodity flow-conservation equations for all `k ∈ Q` (without
excluding `k = r`) is infeasible, as summing over `j : V` at `k = r` yields `0 = 1`. -/
theorem not_exists_literalRootCommodityFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Q : Finset V} {r : V} (hr : r ∈ Q) :
    ¬ ∃ y : V → V → V → ℝ, ∀ k ∈ Q, ∀ j : V,
      (∑ i : V, if G.Adj j i then y k j i else 0) -
        (∑ i : V, if G.Adj i j then y k i j else 0) =
        if j = r then 1 else if j = k then -1 else 0 := by
  rintro ⟨y, hy⟩
  have hsum : ∑ j : V,
      ((∑ i : V, if G.Adj j i then y r j i else 0) -
        (∑ i : V, if G.Adj i j then y r i j else 0)) =
      ∑ j : V, (if j = r then (1 : ℝ) else if j = r then -1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ hy r hr j
  have hL : ∑ j : V,
      ((∑ i : V, if G.Adj j i then y r j i else 0) -
        (∑ i : V, if G.Adj i j then y r i j else 0)) = 0 := by
    rw [Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun j i ↦ if G.Adj i j then y r i j else 0), sub_self]
  have hR : ∑ j : V, (if j = r then (1 : ℝ) else if j = r then -1 else 0) = 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; simp [hjr]
    · intro hrn; exact absurd (Finset.mem_univ r) hrn
  linarith

/-- **Statement discrepancy 2 witness (`y_{ij}^k + y_{ij}^k ≤ x_{ij}` on binary variables)**: on
`K_3` (`Fin 3`, connected) with terminals `Q = {0, 1}` and root `r = 0`, no binary variables
`xDir : Fin 3 → Fin 3 → ℝ` and `y : Fin 3 → Fin 3 → Fin 3 → ℝ` can satisfy flow conservation for
every `k ∈ Q \ {0}` together with the literal doubled coupling `y k u v + y k u v ≤ xDir u v`. -/
theorem not_exists_doubledCouplingBinaryFlow_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    ¬ ∃ (xDir : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∀ u v, G.Adj u v → Optimization.IsBinary (xDir u v)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ u v, G.Adj u v → Optimization.IsBinary (y k u v)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ j : Fin 3,
        (∑ i : Fin 3, if G.Adj j i then y k j i else 0) -
          (∑ i : Fin 3, if G.Adj i j then y k i j else 0) =
          if j = 0 then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ u v, G.Adj u v → y k u v + y k u v ≤ xDir u v) := by
  intro G Q
  rintro ⟨xDir, y, hxBin, hyBin, hfc, hcou⟩
  have h1Q : (1 : Fin 3) ∈ Q := by simp [Q]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hy0 : ∀ i : Fin 3, (if G.Adj 0 i then y 1 0 i else 0) = 0 ∧
      (if G.Adj i 0 then y 1 i 0 else 0) = 0 := by
    intro i
    by_cases hadj : G.Adj 0 i
    · have h1 := hcou 1 h1Q h10 0 i hadj
      have hx1 : xDir 0 i ≤ 1 := (hxBin 0 i hadj).le_one
      have hy_zero1 : y 1 0 i = 0 := by
        rcases hyBin 1 h1Q h10 0 i hadj with h0 | h1'
        · exact h0
        · exfalso; linarith
      have h2 := hcou 1 h1Q h10 i 0 hadj.symm
      have hx2 : xDir i 0 ≤ 1 := (hxBin i 0 hadj.symm).le_one
      have hy_zero2 : y 1 i 0 = 0 := by
        rcases hyBin 1 h1Q h10 i 0 hadj.symm with h0 | h1'
        · exact h0
        · exfalso; linarith
      simp [hadj, hadj.symm, hy_zero1, hy_zero2]
    · have hnadj : ¬ G.Adj i 0 := fun h ↦ hadj h.symm
      simp [hadj, hnadj]
  have hfc0 := hfc 1 h1Q h10 0
  have hs1 : (∑ i : Fin 3, if G.Adj 0 i then y 1 0 i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (hy0 i).1
  have hs2 : (∑ i : Fin 3, if G.Adj i 0 then y 1 i 0 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (hy0 i).2
  rw [hs1, hs2, sub_self] at hfc0
  norm_num at hfc0

private lemma singleArcDirectedFlow_fin_three {r t : Fin 3} (hrt : r ≠ t)
    (hQ : ({0, 1} : Finset (Fin 3)) = {r, t}) :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let xDir : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = r ∧ b = t then 1 else 0
    let y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦ if k = t ∧ a = r ∧ b = t then 1 else 0
    G.IsDirectedSteinerFlow Q r xDir y := by
  intro G Q xDir y
  refine isDirectedSteinerFlow_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ ?_⟩
    have hab : a = b := by simpa [G, top_adj] using h
    subst hab
    dsimp [xDir]
    split_ifs with h1
    · exact absurd (h1.1.symm.trans h1.2) hrt
    · rfl
  · intro a b _; dsimp [xDir]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.2) hrt
    · norm_num
    · norm_num
    · norm_num
  · intro k _ _ a b
    refine ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ ?_⟩
    have hab : a = b := by simpa [G, top_adj] using h
    subst hab; dsimp [y]
    split_ifs with h1
    · exact absurd (h1.2.1.symm.trans h1.2.2) hrt
    · rfl
  · intro k hk hkr j
    have hk' : k ∈ ({r, t} : Finset (Fin 3)) := hQ ▸ hk
    have hkt : k = t := (Finset.mem_insert.mp hk').resolve_left hkr |> Finset.mem_singleton.mp
    subst k
    have h1 : (∑ i : Fin 3, if G.Adj j i then y t j i else 0) = if j = r then 1 else 0 := by
      by_cases hjr : j = r
      · subst j
        rw [Finset.sum_eq_single t]
        · simp [G, y, hrt]
        · intro i _ hit; simp [y, hit]
        · intro htn; exact absurd (Finset.mem_univ t) htn
      · simp [y, hjr]
    have h2 : (∑ i : Fin 3, if G.Adj i j then y t i j else 0) = if j = t then 1 else 0 := by
      by_cases hjt : j = t
      · subst j
        rw [Finset.sum_eq_single r]
        · simp [G, y, hrt]
        · intro i _ hir; simp [y, hir]
        · intro hrn; exact absurd (Finset.mem_univ r) hrn
      · simp [y, hjt]
    rw [h1, h2]
    split_ifs with hjr hjt
    · exact absurd (hjr.symm.trans hjt) hrt
    · norm_num
    · norm_num
    · norm_num
  · intro k _ _ a b _; dsimp [xDir, y]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
    · norm_num
    · exact le_rfl

/-- **Statement discrepancy 3 witness (directed-arc vs. undirected worst-case scenario sum)**: on
`K_3` (`Fin 3`, connected) with `Q = {0, 1}`, `l ≡ 1`, and `u ≡ 5` (`0 < l < u`), there exist two
valid bidirected Steiner flows `xDir` (rooted at `0`) and `zDir` (rooted at `1`) both representing
the same single-edge Steiner tree `directTerminalSubgraph` (`{s(0, 1)}`) in `steinerTrees G Q`,
such that the literal directed-arc sum
`∑ i, ∑ j, (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j` equals `1`, whereas the
true worst-case cost
`steinerEdgeCost (worstCaseSteinerScenario l u directTerminalSubgraph) directTerminalSubgraph`
equals `5`. -/
theorem exists_directedArcInnerCost_ne_worstCase_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let u : Sym2 (Fin 3) → ℝ := fun _ ↦ 5
    (∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) ∧
    directTerminalSubgraph ∈ steinerTrees G Q ∧
    ∃ xDir yx zDir yz,
      G.IsDirectedSteinerFlow Q 0 xDir yx ∧
      G.IsDirectedSteinerFlow Q 1 zDir yz ∧
      (∀ e, G.undirectedOfDirected xDir e = 1 ↔ e ∈ directTerminalSubgraph.edgeSet) ∧
      (∀ e, G.undirectedOfDirected zDir e = 1 ↔ e ∈ directTerminalSubgraph.edgeSet) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) = 1 ∧
      steinerEdgeCost (worstCaseSteinerScenario l u directTerminalSubgraph)
        directTerminalSubgraph = 5 := by
  intro G Q l u
  have hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e := fun _ _ ↦ by dsimp [l, u]; norm_num
  have hT : directTerminalSubgraph ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph
  let xDir : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  let yx : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦ if k = 1 ∧ a = 0 ∧ b = 1 then 1 else 0
  let zDir : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
  let yz : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦ if k = 0 ∧ a = 1 ∧ b = 0 then 1 else 0
  have hxFlow : G.IsDirectedSteinerFlow Q 0 xDir yx :=
    singleArcDirectedFlow_fin_three (by decide) rfl
  have hzFlow : G.IsDirectedSteinerFlow Q 1 zDir yz :=
    singleArcDirectedFlow_fin_three (by decide) (by ext v; simp [or_comm])
  have hxEdge : ∀ e, G.undirectedOfDirected xDir e = 1 ↔ e ∈ directTerminalSubgraph.edgeSet := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    rw [undirectedOfDirected_mk, directTerminalSubgraph_def]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl <;>
      simp [G, xDir]
  have hzEdge : ∀ e, G.undirectedOfDirected zDir e = 1 ↔ e ∈ directTerminalSubgraph.edgeSet := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    rw [undirectedOfDirected_mk, directTerminalSubgraph_def]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl <;>
      simp [G, zDir]
  have hDirSum : (∑ i : Fin 3, ∑ j : Fin 3,
      (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) = 1 := by
    simp [l, u, xDir, zDir, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  have hWorst : steinerEdgeCost (worstCaseSteinerScenario l u directTerminalSubgraph)
      directTerminalSubgraph = 5 := by
    have hfin : directTerminalSubgraph.edgeFinset' = {s(0, 1)} := by
      ext e; simp [directTerminalSubgraph_def]
    rw [steinerEdgeCost_worstCaseSteinerScenario_self, steinerEdgeCost_apply, hfin,
      Finset.sum_singleton]
  exact ⟨hbounds, hT, xDir, yx, zDir, yz, hxFlow, hzFlow, hxEdge, hzEdge, hDirSum, hWorst⟩

end DiscrepancyWitnesses

end Papers.arxiv_2101_03347

end
