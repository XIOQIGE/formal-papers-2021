module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, and Christophe Duhamel, "A min-max regret
approach for the Steiner Tree Problem with Interval Costs", arXiv:2101.03347,
https://arxiv.org/abs/2101.03347. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Combinatorial.IntervalRegret
public import PaperLib.Optimization.Combinatorial.SteinerTree

/-!
# Min-Max Regret Steiner Tree Problem with Interval Costs: Problem Formulation

Core mathematical definitions and foundational properties for the Min-Max Regret Steiner Tree
Problem with Interval Costs (MMR-STP) on a finite simple graph `G : SimpleGraph V` with terminal
set `Q : Finset V` and real edge-cost intervals `[l e, u e]` for `e ∈ G.edgeSet`.

## Main declarations

- **Feasible Steiner trees and edge sets**: `Papers.arxiv_2101_03347.steinerTrees`,
  `Papers.arxiv_2101_03347.steinerTrees_def`,
  `Papers.arxiv_2101_03347.mem_steinerTrees_iff`,
  `Papers.arxiv_2101_03347.steinerTrees_nonempty`,
  `Papers.arxiv_2101_03347.steinerTrees_finite`,
  `Papers.arxiv_2101_03347.steinerEdgeSets`,
  `Papers.arxiv_2101_03347.steinerEdgeSets_def`,
  `Papers.arxiv_2101_03347.mem_steinerEdgeSets_iff`,
  `Papers.arxiv_2101_03347.edgeFinset'_mem_steinerEdgeSets`,
  `Papers.arxiv_2101_03347.steinerEdgeSets_nonempty`,
  `Papers.arxiv_2101_03347.steinerEdgeSets_finite`,
  `Papers.arxiv_2101_03347.detSolutionCost_edgeFinset'`,
  `Papers.arxiv_2101_03347.injOn_edgeFinset'_steinerTrees`.
- **Interval scenarios and box restriction**: `Papers.arxiv_2101_03347.scenarioSet`,
  `Papers.arxiv_2101_03347.scenarioSet_def`,
  `Papers.arxiv_2101_03347.mem_scenarioSet_iff`,
  `Papers.arxiv_2101_03347.left_mem_scenarioSet`,
  `Papers.arxiv_2101_03347.right_mem_scenarioSet`,
  `Papers.arxiv_2101_03347.scenarioSet_nonempty_iff`,
  `Papers.arxiv_2101_03347.intervalScenarioBox_subset_scenarioSet`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario_of_mem_edgeSet`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario_of_notMem_edgeSet`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario_mem_scenarioSet`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario_mem_intervalScenarioBox`,
  `Papers.arxiv_2101_03347.restrictIntervalScenario_mem_intervalScenarioBox_restrict`,
  `Papers.arxiv_2101_03347.steinerEdgeCost_restrictIntervalScenario`.
- **Deterministic cost and optimal STP value**:
  `Papers.arxiv_2101_03347.steinerEdgeCost_eq_sum_indicator`,
  `Papers.arxiv_2101_03347.steinerEdgeCost_eq_sum_edgeFinset_indicator`,
  `Papers.arxiv_2101_03347.optDetSteinerCost`,
  `Papers.arxiv_2101_03347.optDetSteinerCost_def`,
  `Papers.arxiv_2101_03347.optDetSteinerCost_eq_sInf`,
  `Papers.arxiv_2101_03347.exists_isMinOn_steinerTrees`,
  `Papers.arxiv_2101_03347.optDetSteinerCost_le`,
  `Papers.arxiv_2101_03347.le_optDetSteinerCost`,
  `Papers.arxiv_2101_03347.optDetSteinerCost_eq_of_isMinOn`.
- **Regret and Averbakh's worst-case scenario**: `Papers.arxiv_2101_03347.steinerRegret`,
  `Papers.arxiv_2101_03347.steinerRegret_def`,
  `Papers.arxiv_2101_03347.steinerRegret_apply`,
  `Papers.arxiv_2101_03347.steinerRegret_eq_scenarioRegret`,
  `Papers.arxiv_2101_03347.steinerRegret_nonneg`,
  `Papers.arxiv_2101_03347.steinerRegret_eq_zero_of_isMinOn`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_def`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_apply`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_of_mem_edgeSet`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_of_notMem_edgeSet`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_eq_add_indicator`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario_mem_scenarioSet`,
  `Papers.arxiv_2101_03347.steinerEdgeCost_worstCaseSteinerScenario_self`,
  `Papers.arxiv_2101_03347.averbakh_worstCaseSteinerScenario`,
  `Papers.arxiv_2101_03347.isMaxOn_worstCaseSteinerScenario`.
- **Robust cost, MMR-STP optimality, and deterministic reduction**:
  `Papers.arxiv_2101_03347.steinerRobustCost`,
  `Papers.arxiv_2101_03347.steinerRobustCost_def`,
  `Papers.arxiv_2101_03347.steinerRobustCost_apply`,
  `Papers.arxiv_2101_03347.steinerRobustCost_eq_robustCost`,
  `Papers.arxiv_2101_03347.steinerRobustCost_eq_sub`,
  `Papers.arxiv_2101_03347.steinerRobustCost_nonneg`,
  `Papers.arxiv_2101_03347.steinerRobustCost_eq_sSup`,
  `Papers.arxiv_2101_03347.steinerRobustCost_mono_of_edgeSet_subset`,
  `Papers.arxiv_2101_03347.mmrStpOptVal`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_def`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_apply`,
  `Papers.arxiv_2101_03347.IsMMRSTPOptimal`,
  `Papers.arxiv_2101_03347.isMMRSTPOptimal_def`,
  `Papers.arxiv_2101_03347.isMMRSTPOptimal_iff`,
  `Papers.arxiv_2101_03347.IsMMRSTPOptimal.mem_steinerTrees`,
  `Papers.arxiv_2101_03347.IsMMRSTPOptimal.isMinOn`,
  `Papers.arxiv_2101_03347.IsMMRSTPOptimal.mmrStpOptVal_eq`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_eq_optRobustCost`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_le`,
  `Papers.arxiv_2101_03347.le_mmrStpOptVal`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal`,
  `Papers.arxiv_2101_03347.steinerRobustCost_diag_eq`,
  `Papers.arxiv_2101_03347.isMMRSTPOptimal_diag_iff`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_diag_eq`.

## Source correspondence

Corresponds to Section 1 (``) of `main.tex`
(`arXiv:2101.03347`):
- Feasible Steiner trees `\Phi` and scenarios `\Gamma`: `Papers.arxiv_2101_03347.steinerTrees`,
  `Papers.arxiv_2101_03347.steinerEdgeSets`, `Papers.arxiv_2101_03347.scenarioSet`.
- Deterministic tree cost and optimal STP cost: `SimpleGraph.steinerEdgeCost`,
  `Papers.arxiv_2101_03347.steinerEdgeCost_eq_sum_indicator`,
  `Papers.arxiv_2101_03347.optDetSteinerCost`.
- Regret, worst-case scenario `S^x`, and Averbakh's lemma:
  `Papers.arxiv_2101_03347.steinerRegret`,
  `Papers.arxiv_2101_03347.worstCaseSteinerScenario`,
  `Papers.arxiv_2101_03347.averbakh_worstCaseSteinerScenario`,
  `Papers.arxiv_2101_03347.isMaxOn_worstCaseSteinerScenario`.
- Robust cost `Z(x)` and MMR-STP optimal solutions:
  `Papers.arxiv_2101_03347.steinerRobustCost`, `Papers.arxiv_2101_03347.mmrStpOptVal`,
  `Papers.arxiv_2101_03347.IsMMRSTPOptimal`,
  `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal`.
- Reduction from deterministic STP when `l e = c e = u e` on `G.edgeSet`:
  `Papers.arxiv_2101_03347.steinerRobustCost_diag_eq`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_diag_eq`,
  `Papers.arxiv_2101_03347.isMMRSTPOptimal_diag_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03347

open SimpleGraph

/-! ### Feasible Steiner trees and edge sets -/

section SteinerTrees

variable {V : Type*}

/-- The family of all Steiner trees spanning terminal set `Q` in `G`. -/
def steinerTrees (G : SimpleGraph V) (Q : Finset V) : Set G.Subgraph :=
  {T | G.IsSteinerTree (Q : Set V) T}

/-- Definitional equality for `steinerTrees`. -/
lemma steinerTrees_def (G : SimpleGraph V) (Q : Finset V) :
    steinerTrees G Q = {T | G.IsSteinerTree (Q : Set V) T} := by
  unfold steinerTrees; rfl

/-- Membership characterization for `steinerTrees`. -/
@[simp, grind =]
lemma mem_steinerTrees_iff {G : SimpleGraph V} {Q : Finset V} {T : G.Subgraph} :
    T ∈ steinerTrees G Q ↔ G.IsSteinerTree (Q : Set V) T := Iff.rfl

/-- Every connected graph admits at least one Steiner tree for any terminal set `Q`. -/
theorem steinerTrees_nonempty {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V) :
    (steinerTrees G Q).Nonempty :=
  hG.exists_isSteinerTree (Q : Set V)

/-- On a finite vertex type, the family of Steiner trees `steinerTrees G Q` is finite. -/
theorem steinerTrees_finite [Finite V] (G : SimpleGraph V) (Q : Finset V) :
    (steinerTrees G Q).Finite :=
  IsSteinerTree.finite_setOf G (Q : Set V)

end SteinerTrees

section SteinerEdgeSets

variable {V : Type*} [Fintype V]

/-- The family of finite edge sets `T.edgeFinset'` of Steiner trees `T ∈ steinerTrees G Q`. -/
noncomputable def steinerEdgeSets (G : SimpleGraph V) (Q : Finset V) : Set (Finset (Sym2 V)) :=
  Subgraph.edgeFinset' '' steinerTrees G Q

/-- Definitional equality for `steinerEdgeSets`. -/
lemma steinerEdgeSets_def (G : SimpleGraph V) (Q : Finset V) :
    steinerEdgeSets G Q = Subgraph.edgeFinset' '' steinerTrees G Q := by
  unfold steinerEdgeSets; rfl

/-- Membership characterization for `steinerEdgeSets`. -/
@[simp, grind =]
lemma mem_steinerEdgeSets_iff {G : SimpleGraph V} {Q : Finset V} {E' : Finset (Sym2 V)} :
    E' ∈ steinerEdgeSets G Q ↔ ∃ T ∈ steinerTrees G Q, T.edgeFinset' = E' := Iff.rfl

/-- Every Steiner tree `T ∈ steinerTrees G Q` maps to an element of `steinerEdgeSets G Q`. -/
theorem edgeFinset'_mem_steinerEdgeSets {G : SimpleGraph V} {Q : Finset V} {T : G.Subgraph}
    (hT : T ∈ steinerTrees G Q) : T.edgeFinset' ∈ steinerEdgeSets G Q :=
  ⟨T, hT, rfl⟩

/-- When `G` is connected, `steinerEdgeSets G Q` is nonempty. -/
theorem steinerEdgeSets_nonempty {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V) :
    (steinerEdgeSets G Q).Nonempty :=
  (steinerTrees_nonempty hG Q).image _

/-- On a finite vertex type, `steinerEdgeSets G Q` is finite. -/
theorem steinerEdgeSets_finite (G : SimpleGraph V) (Q : Finset V) :
    (steinerEdgeSets G Q).Finite :=
  (steinerTrees_finite G Q).image _

/-- Evaluating `Optimization.detSolutionCost c` on `T.edgeFinset'` agrees with
`SimpleGraph.steinerEdgeCost c T`. -/
theorem detSolutionCost_edgeFinset' {G : SimpleGraph V} (c : Sym2 V → ℝ) (T : G.Subgraph) :
    Optimization.detSolutionCost c T.edgeFinset' = steinerEdgeCost c T := by
  rw [Optimization.detSolutionCost_apply, steinerEdgeCost_apply]

/-- When `Q` is nonempty, `Subgraph.edgeFinset'` is injective on `steinerTrees G Q`. -/
theorem injOn_edgeFinset'_steinerTrees {G : SimpleGraph V} {Q : Finset V} (hQ : Q.Nonempty) :
    Set.InjOn Subgraph.edgeFinset' (steinerTrees G Q) := by
  intro T₁ hT₁ T₂ hT₂ hEq
  refine IsSteinerTree.injOn_edgeSet (G := G) (Q := (Q : Set V)) hQ hT₁ hT₂ ?_
  rw [← Subgraph.coe_edgeFinset', ← Subgraph.coe_edgeFinset', hEq]

end SteinerEdgeSets

/-! ### Interval scenarios and box restriction -/

section Scenarios

variable {V : Type*}

/-- The set of edge-cost scenarios `c : Sym2 V → ℝ` satisfying `l e ≤ c e ≤ u e` on all edges
`e ∈ G.edgeSet`. -/
def scenarioSet (G : SimpleGraph V) (l u : Sym2 V → ℝ) : Set (Sym2 V → ℝ) :=
  {c | ∀ e ∈ G.edgeSet, l e ≤ c e ∧ c e ≤ u e}

/-- Definitional equality for `scenarioSet`. -/
lemma scenarioSet_def (G : SimpleGraph V) (l u : Sym2 V → ℝ) :
    scenarioSet G l u = {c | ∀ e ∈ G.edgeSet, l e ≤ c e ∧ c e ≤ u e} := by
  unfold scenarioSet; rfl

/-- Membership characterization for `scenarioSet`. -/
@[simp, grind =]
lemma mem_scenarioSet_iff {G : SimpleGraph V} {l u c : Sym2 V → ℝ} :
    c ∈ scenarioSet G l u ↔ ∀ e ∈ G.edgeSet, l e ≤ c e ∧ c e ≤ u e := Iff.rfl

/-- When `l e ≤ u e` for all `e ∈ G.edgeSet`, the lower bound `l` belongs to `scenarioSet G l u`.
-/
theorem left_mem_scenarioSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) : l ∈ scenarioSet G l u :=
  mem_scenarioSet_iff.mpr fun e he ↦ ⟨le_rfl, hle e he⟩

/-- When `l e ≤ u e` for all `e ∈ G.edgeSet`, the upper bound `u` belongs to `scenarioSet G l u`.
-/
theorem right_mem_scenarioSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) : u ∈ scenarioSet G l u :=
  mem_scenarioSet_iff.mpr fun e he ↦ ⟨hle e he, le_rfl⟩

/-- `scenarioSet G l u` is nonempty if and only if `l e ≤ u e` for every `e ∈ G.edgeSet`. -/
theorem scenarioSet_nonempty_iff {G : SimpleGraph V} {l u : Sym2 V → ℝ} :
    (scenarioSet G l u).Nonempty ↔ ∀ e ∈ G.edgeSet, l e ≤ u e :=
  ⟨fun ⟨_, hc⟩ e he ↦ (hc e he).1.trans (hc e he).2, fun hle ↦ ⟨l, left_mem_scenarioSet hle⟩⟩

/-- Every scenario in `Optimization.intervalScenarioBox l u` belongs to `scenarioSet G l u`. -/
theorem intervalScenarioBox_subset_scenarioSet (G : SimpleGraph V) (l u : Sym2 V → ℝ) :
    Optimization.intervalScenarioBox l u ⊆ scenarioSet G l u := fun _ hc _ _ ↦
  Optimization.mem_intervalScenarioBox_iff.mp hc _

/-- Restrict `c` to `G.edgeSet` by agreeing with `l` outside `G.edgeSet`. -/
noncomputable def restrictIntervalScenario (G : SimpleGraph V) (l c : Sym2 V → ℝ) :
    Sym2 V → ℝ := by
  classical exact fun e ↦ if e ∈ G.edgeSet then c e else l e

/-- Evaluation of `restrictIntervalScenario` on edges `e ∈ G.edgeSet`. -/
theorem restrictIntervalScenario_of_mem_edgeSet {G : SimpleGraph V} {l c : Sym2 V → ℝ}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : restrictIntervalScenario G l c e = c e := by
  classical
  change (if e ∈ G.edgeSet then c e else l e) = c e
  simp [he]

/-- Evaluation of `restrictIntervalScenario` outside `G.edgeSet`. -/
theorem restrictIntervalScenario_of_notMem_edgeSet {G : SimpleGraph V} {l c : Sym2 V → ℝ}
    {e : Sym2 V} (he : e ∉ G.edgeSet) : restrictIntervalScenario G l c e = l e := by
  classical
  change (if e ∈ G.edgeSet then c e else l e) = l e
  simp [he]

/-- `restrictIntervalScenario G l c` belongs to `scenarioSet G l u` if and only if `c` does. -/
theorem restrictIntervalScenario_mem_scenarioSet {G : SimpleGraph V} {l u c : Sym2 V → ℝ} :
    restrictIntervalScenario G l c ∈ scenarioSet G l u ↔ c ∈ scenarioSet G l u := by
  simp only [mem_scenarioSet_iff]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · simpa only [restrictIntervalScenario_of_mem_edgeSet he] using h e he
  · rw [restrictIntervalScenario_of_mem_edgeSet he]; exact h e he

/-- If `l e ≤ u e` everywhere and `c ∈ scenarioSet G l u`, then `restrictIntervalScenario G l c`
belongs to `Optimization.intervalScenarioBox l u`. -/
theorem restrictIntervalScenario_mem_intervalScenarioBox {G : SimpleGraph V} {l u c : Sym2 V → ℝ}
    (hle : ∀ e, l e ≤ u e) (hc : c ∈ scenarioSet G l u) :
    restrictIntervalScenario G l c ∈ Optimization.intervalScenarioBox l u := by
  refine Optimization.mem_intervalScenarioBox_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · rw [restrictIntervalScenario_of_mem_edgeSet he]; exact hc e he
  · rw [restrictIntervalScenario_of_notMem_edgeSet he]; exact ⟨le_rfl, hle e⟩

/-- If `l e ≤ u e` on `G.edgeSet`, then `l e ≤ restrictIntervalScenario G l u e` everywhere. -/
theorem restrictIntervalScenario_lower_le {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) (e : Sym2 V) :
    l e ≤ restrictIntervalScenario G l u e := by
  by_cases he : e ∈ G.edgeSet
  · rw [restrictIntervalScenario_of_mem_edgeSet he]; exact hle e he
  · rw [restrictIntervalScenario_of_notMem_edgeSet he]

/-- If `l e ≤ u e` for all `e ∈ G.edgeSet` and `c ∈ scenarioSet G l u`, then
`restrictIntervalScenario G l c` belongs to
`Optimization.intervalScenarioBox l (restrictIntervalScenario G l u)`. -/
theorem restrictIntervalScenario_mem_intervalScenarioBox_restrict {G : SimpleGraph V}
    {l u c : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) (hc : c ∈ scenarioSet G l u) :
    restrictIntervalScenario G l c ∈
      Optimization.intervalScenarioBox l (restrictIntervalScenario G l u) := by
  refine Optimization.mem_intervalScenarioBox_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · rw [restrictIntervalScenario_of_mem_edgeSet he, restrictIntervalScenario_of_mem_edgeSet he]
    exact hc e he
  · rw [restrictIntervalScenario_of_notMem_edgeSet he]
    exact ⟨le_rfl, restrictIntervalScenario_lower_le hle e⟩

end Scenarios

/-! ### Edge-cost agreement and deterministic optimal STP cost -/

section DeterministicCost

variable {V : Type*} [Fintype V]

/-- If two cost functions agree on `G.edgeSet`, then their `SimpleGraph.steinerEdgeCost` values
agree on every subgraph `T : G.Subgraph`. -/
theorem steinerEdgeCost_eq_of_eqOn_edgeSet {G : SimpleGraph V} {c₁ c₂ : Sym2 V → ℝ}
    (hEq : ∀ e ∈ G.edgeSet, c₁ e = c₂ e) (T : G.Subgraph) :
    steinerEdgeCost c₁ T = steinerEdgeCost c₂ T := by
  rw [steinerEdgeCost_apply, steinerEdgeCost_apply]
  exact Finset.sum_congr rfl fun e he ↦
    hEq e (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he))

/-- `restrictIntervalScenario` preserves `SimpleGraph.steinerEdgeCost` on every subgraph
`T : G.Subgraph`. -/
theorem steinerEdgeCost_restrictIntervalScenario {G : SimpleGraph V} (l c : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerEdgeCost (restrictIntervalScenario G l c) T = steinerEdgeCost c T :=
  steinerEdgeCost_eq_of_eqOn_edgeSet
    (fun _ he ↦ restrictIntervalScenario_of_mem_edgeSet he) T

/-- Indicator-sum representation of `SimpleGraph.steinerEdgeCost`:
`steinerEdgeCost c T = ∑ e : Sym2 V, c e * Set.indicator T.edgeSet (fun _ ↦ 1) e`. -/
theorem steinerEdgeCost_eq_sum_indicator {G : SimpleGraph V} (c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerEdgeCost c T =
      ∑ e : Sym2 V, c e * Set.indicator T.edgeSet (fun _ ↦ (1 : ℝ)) e := by
  rw [steinerEdgeCost_apply, ← Finset.sum_subset (Finset.subset_univ T.edgeFinset')]
  · exact Finset.sum_congr rfl fun e he ↦ by
      rw [Set.indicator_of_mem (Subgraph.mem_edgeFinset'.mp he), mul_one]
  · intro e _ heT
    rw [Set.indicator_of_notMem (mt Subgraph.mem_edgeFinset'.mpr heT), mul_zero]

/-- Indicator-sum representation of `SimpleGraph.steinerEdgeCost` over `G.edgeFinset`. -/
theorem steinerEdgeCost_eq_sum_edgeFinset_indicator {G : SimpleGraph V} [Fintype G.edgeSet]
    (c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerEdgeCost c T =
      ∑ e ∈ G.edgeFinset, c e * Set.indicator T.edgeSet (fun _ ↦ (1 : ℝ)) e := by
  rw [steinerEdgeCost_apply, ← Finset.sum_subset T.edgeFinset'_subset]
  · exact Finset.sum_congr rfl fun e he ↦ by
      rw [Set.indicator_of_mem (Subgraph.mem_edgeFinset'.mp he), mul_one]
  · intro e _ heT
    rw [Set.indicator_of_notMem (mt Subgraph.mem_edgeFinset'.mpr heT), mul_zero]

/-- Optimal deterministic Steiner tree cost over `steinerTrees G Q` under scenario `c`. -/
noncomputable def optDetSteinerCost (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ) : ℝ :=
  Optimization.optDetValue (steinerEdgeSets G Q) c

/-- Definitional equality for `optDetSteinerCost`. -/
lemma optDetSteinerCost_def (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ) :
    optDetSteinerCost G Q c = Optimization.optDetValue (steinerEdgeSets G Q) c := by
  unfold optDetSteinerCost; rfl

/-- `optDetSteinerCost` equals the infimum of `steinerEdgeCost c` over `steinerTrees G Q`. -/
theorem optDetSteinerCost_eq_sInf (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ) :
    optDetSteinerCost G Q c = sInf ((fun T ↦ steinerEdgeCost c T) '' steinerTrees G Q) := by
  rw [optDetSteinerCost_def, Optimization.optDetValue_apply, steinerEdgeSets_def,
    Set.image_image]
  exact congrArg sInf (Set.image_congr fun T _ ↦ detSolutionCost_edgeFinset' c T)

/-- If two cost functions agree on `G.edgeSet`, they have the same `optDetSteinerCost`. -/
theorem optDetSteinerCost_eq_of_eqOn_edgeSet {G : SimpleGraph V} (Q : Finset V)
    {c₁ c₂ : Sym2 V → ℝ} (hEq : ∀ e ∈ G.edgeSet, c₁ e = c₂ e) :
    optDetSteinerCost G Q c₁ = optDetSteinerCost G Q c₂ := by
  rw [optDetSteinerCost_eq_sInf, optDetSteinerCost_eq_sInf]
  exact congrArg sInf (Set.image_congr fun T _ ↦ steinerEdgeCost_eq_of_eqOn_edgeSet hEq T)

/-- `restrictIntervalScenario` preserves `optDetSteinerCost`. -/
theorem optDetSteinerCost_restrictIntervalScenario (G : SimpleGraph V) (Q : Finset V)
    (l c : Sym2 V → ℝ) :
    optDetSteinerCost G Q (restrictIntervalScenario G l c) = optDetSteinerCost G Q c :=
  optDetSteinerCost_eq_of_eqOn_edgeSet Q fun _ he ↦
    restrictIntervalScenario_of_mem_edgeSet he

/-- Every connected finite graph admits a deterministic minimum-cost Steiner tree for `Q`. -/
theorem exists_isMinOn_steinerTrees {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    (c : Sym2 V → ℝ) :
    ∃ T ∈ steinerTrees G Q, IsMinOn (steinerEdgeCost c) (steinerTrees G Q) T := by
  classical
  let F : Finset G.Subgraph := (steinerTrees_finite G Q).toFinset
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  obtain ⟨T, hTF, hMin⟩ := F.exists_min_image (steinerEdgeCost c)
    ⟨T₀, (steinerTrees_finite G Q).mem_toFinset.mpr hT₀⟩
  exact ⟨T, (steinerTrees_finite G Q).mem_toFinset.mp hTF,
    isMinOn_iff.mpr fun T' hT' ↦ hMin T' ((steinerTrees_finite G Q).mem_toFinset.mpr hT')⟩

/-- For any Steiner tree `T ∈ steinerTrees G Q`, `optDetSteinerCost G Q c ≤ steinerEdgeCost c T`.
-/
theorem optDetSteinerCost_le {G : SimpleGraph V} {Q : Finset V} {c : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) :
    optDetSteinerCost G Q c ≤ steinerEdgeCost c T := by
  rw [optDetSteinerCost_def, ← detSolutionCost_edgeFinset']
  exact Optimization.optDetValue_le_of_finite (steinerEdgeSets_finite G Q)
    (edgeFinset'_mem_steinerEdgeSets hT)

/-- If `G` is connected and `m ≤ steinerEdgeCost c T` for all `T ∈ steinerTrees G Q`, then
`m ≤ optDetSteinerCost G Q c`. -/
theorem le_optDetSteinerCost {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    {c : Sym2 V → ℝ} {m : ℝ} (hle : ∀ T ∈ steinerTrees G Q, m ≤ steinerEdgeCost c T) :
    m ≤ optDetSteinerCost G Q c := by
  rw [optDetSteinerCost_eq_sInf]
  exact le_csInf ((steinerTrees_nonempty hG Q).image _) (by rintro _ ⟨T, hT, rfl⟩; exact hle T hT)

private lemma sInf_eq_value_of_isMinOn {α : Type*} {f : α → ℝ} {S : Set α} {x : α}
    (hMin : IsMinOn f S x) (hx : x ∈ S) : sInf (f '' S) = f x :=
  le_antisymm
    (csInf_le ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hMin hy⟩ ⟨x, hx, rfl⟩)
    (le_csInf ⟨f x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hMin hy))

/-- If `T ∈ steinerTrees G Q` minimizes `steinerEdgeCost c` on `steinerTrees G Q`, then
`optDetSteinerCost G Q c = steinerEdgeCost c T`. -/
theorem optDetSteinerCost_eq_of_isMinOn {G : SimpleGraph V} {Q : Finset V} {c : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q)
    (hMin : IsMinOn (steinerEdgeCost c) (steinerTrees G Q) T) :
    optDetSteinerCost G Q c = steinerEdgeCost c T := by
  rw [optDetSteinerCost_eq_sInf]
  exact sInf_eq_value_of_isMinOn hMin hT

end DeterministicCost

/-! ### Regret, worst-case scenario, and Averbakh's lemma -/

section RegretAndAverbakh

variable {V : Type*} [Fintype V]

/-- Regret of a subgraph `T : G.Subgraph` in scenario `c` relative to `steinerTrees G Q`:
`steinerEdgeCost c T - optDetSteinerCost G Q c`. -/
noncomputable def steinerRegret (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ)
    (T : G.Subgraph) : ℝ :=
  steinerEdgeCost c T - optDetSteinerCost G Q c

/-- Definitional equality for `steinerRegret`. -/
lemma steinerRegret_def (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerRegret G Q c T = steinerEdgeCost c T - optDetSteinerCost G Q c := by
  unfold steinerRegret; rfl

/-- Evaluation formula for `steinerRegret`. -/
@[simp, grind =]
lemma steinerRegret_apply (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerRegret G Q c T = steinerEdgeCost c T - optDetSteinerCost G Q c := by
  unfold steinerRegret; rfl

/-- Exact bridge between `steinerRegret` and `Optimization.scenarioRegret`. -/
theorem steinerRegret_eq_scenarioRegret (G : SimpleGraph V) (Q : Finset V) (c : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerRegret G Q c T = Optimization.scenarioRegret (steinerEdgeSets G Q) c T.edgeFinset' := by
  rw [steinerRegret_apply, Optimization.scenarioRegret_apply, detSolutionCost_edgeFinset',
    optDetSteinerCost_def]

/-- Regret of any feasible Steiner tree `T ∈ steinerTrees G Q` is nonnegative. -/
theorem steinerRegret_nonneg {G : SimpleGraph V} {Q : Finset V} (c : Sym2 V → ℝ)
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) : 0 ≤ steinerRegret G Q c T :=
  sub_nonneg.mpr (optDetSteinerCost_le hT)

/-- Any deterministic minimizer `T ∈ steinerTrees G Q` in scenario `c` has zero regret in `c`. -/
theorem steinerRegret_eq_zero_of_isMinOn {G : SimpleGraph V} {Q : Finset V} {c : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q)
    (hMin : IsMinOn (steinerEdgeCost c) (steinerTrees G Q) T) :
    steinerRegret G Q c T = 0 := by
  rw [steinerRegret_apply, optDetSteinerCost_eq_of_isMinOn hT hMin, sub_self]

/-- If two cost functions agree on `G.edgeSet`, they induce the same `steinerRegret`. -/
theorem steinerRegret_eq_of_eqOn_edgeSet {G : SimpleGraph V} (Q : Finset V) {c₁ c₂ : Sym2 V → ℝ}
    (hEq : ∀ e ∈ G.edgeSet, c₁ e = c₂ e) (T : G.Subgraph) :
    steinerRegret G Q c₁ T = steinerRegret G Q c₂ T := by
  rw [steinerRegret_apply, steinerRegret_apply, steinerEdgeCost_eq_of_eqOn_edgeSet hEq T,
    optDetSteinerCost_eq_of_eqOn_edgeSet Q hEq]

/-- `restrictIntervalScenario` preserves `steinerRegret`. -/
theorem steinerRegret_restrictIntervalScenario (G : SimpleGraph V) (Q : Finset V)
    (l c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerRegret G Q (restrictIntervalScenario G l c) T = steinerRegret G Q c T :=
  steinerRegret_eq_of_eqOn_edgeSet Q
    (fun _ he ↦ restrictIntervalScenario_of_mem_edgeSet he) T

/-- Worst-case cost scenario `S^T` for `T : G.Subgraph`: assigns `u e` on `e ∈ T.edgeFinset'`
and `l e` outside `T.edgeFinset'`. -/
noncomputable def worstCaseSteinerScenario {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T : G.Subgraph) : Sym2 V → ℝ := by
  classical exact Optimization.worstCaseScenario l u T.edgeFinset'

/-- Definitional equality for `worstCaseSteinerScenario`. -/
lemma worstCaseSteinerScenario_def [DecidableEq V] {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    worstCaseSteinerScenario l u T = Optimization.worstCaseScenario l u T.edgeFinset' := by
  simp only [worstCaseSteinerScenario]
  congr!

/-- Pointwise evaluation formula for `worstCaseSteinerScenario`. -/
@[simp, grind =]
lemma worstCaseSteinerScenario_apply [DecidableEq V] {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T : G.Subgraph) (e : Sym2 V) :
    worstCaseSteinerScenario l u T e = if e ∈ T.edgeFinset' then u e else l e := by
  rw [worstCaseSteinerScenario_def, Optimization.worstCaseScenario_apply]

/-- Evaluation of `worstCaseSteinerScenario` on an edge `e ∈ T.edgeSet`. -/
theorem worstCaseSteinerScenario_of_mem_edgeSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} {e : Sym2 V} (he : e ∈ T.edgeSet) :
    worstCaseSteinerScenario l u T e = u e := by
  classical
  simp [worstCaseSteinerScenario_apply, he]

/-- Evaluation of `worstCaseSteinerScenario` outside `T.edgeSet`. -/
theorem worstCaseSteinerScenario_of_notMem_edgeSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} {e : Sym2 V} (he : e ∉ T.edgeSet) :
    worstCaseSteinerScenario l u T e = l e := by
  classical
  simp [worstCaseSteinerScenario_apply, he]

/-- Indicator form of `worstCaseSteinerScenario`:
`worstCaseSteinerScenario l u T e = l e + Set.indicator T.edgeSet (fun e' ↦ u e' - l e') e`. -/
theorem worstCaseSteinerScenario_eq_add_indicator {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T : G.Subgraph) (e : Sym2 V) :
    worstCaseSteinerScenario l u T e =
      l e + Set.indicator T.edgeSet (fun e' ↦ u e' - l e') e := by
  classical
  rw [worstCaseSteinerScenario_def, Optimization.worstCaseScenario_eq_add_indicator,
    Subgraph.coe_edgeFinset']

/-- Whenever `l e ≤ u e` on `G.edgeSet`, `worstCaseSteinerScenario l u T` lies in
`scenarioSet G l u`. -/
theorem worstCaseSteinerScenario_mem_scenarioSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) (T : G.Subgraph) :
    worstCaseSteinerScenario l u T ∈ scenarioSet G l u := by
  refine mem_scenarioSet_iff.mpr fun e he ↦ ?_
  by_cases heT : e ∈ T.edgeSet
  · rw [worstCaseSteinerScenario_of_mem_edgeSet heT]; exact ⟨hle e he, le_rfl⟩
  · rw [worstCaseSteinerScenario_of_notMem_edgeSet heT]; exact ⟨le_rfl, hle e he⟩

/-- Evaluating `worstCaseSteinerScenario l u T` on `T` itself recovers `steinerEdgeCost u T`. -/
theorem steinerEdgeCost_worstCaseSteinerScenario_self {G : SimpleGraph V} (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerEdgeCost (worstCaseSteinerScenario l u T) T = steinerEdgeCost u T := by
  rw [steinerEdgeCost_apply, steinerEdgeCost_apply]
  exact Finset.sum_congr rfl fun e he ↦
    worstCaseSteinerScenario_of_mem_edgeSet (Subgraph.mem_edgeFinset'.mp he)

private lemma worstCaseSteinerScenario_eq_restrict [DecidableEq V] {G : SimpleGraph V}
    (l u : Sym2 V → ℝ) (T : G.Subgraph) :
    worstCaseSteinerScenario l u T =
      Optimization.worstCaseScenario l (restrictIntervalScenario G l u) T.edgeFinset' := by
  ext e
  rw [worstCaseSteinerScenario_apply, Optimization.worstCaseScenario_apply]
  split_ifs with he
  · exact (restrictIntervalScenario_of_mem_edgeSet
      (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he))).symm
  · rfl

/-- **Averbakh's worst-case scenario lemma**: on a connected finite graph `G` with
`∀ e ∈ G.edgeSet, l e ≤ u e`, for every scenario `c ∈ scenarioSet G l u` and every subgraph
`T : G.Subgraph`, the regret of `T` in `c` is at most its regret in
`worstCaseSteinerScenario l u T`. -/
theorem averbakh_worstCaseSteinerScenario {G : SimpleGraph V} (hG : G.Connected)
    (Q : Finset V) {l u c : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e)
    (hc : c ∈ scenarioSet G l u) (T : G.Subgraph) :
    steinerRegret G Q c T ≤ steinerRegret G Q (worstCaseSteinerScenario l u T) T := by
  classical
  have hBox : restrictIntervalScenario G l c ∈
      Optimization.intervalScenarioBox l (restrictIntervalScenario G l u) :=
    restrictIntervalScenario_mem_intervalScenarioBox_restrict hle hc
  have hReg := Optimization.scenarioRegret_le_worstCaseScenario
    (steinerEdgeSets_nonempty hG Q) (steinerEdgeSets_finite G Q) hBox T.edgeFinset'
  rw [Optimization.robustCost_apply, ← worstCaseSteinerScenario_eq_restrict,
    ← steinerRegret_eq_scenarioRegret, ← steinerRegret_eq_scenarioRegret,
    steinerRegret_restrictIntervalScenario] at hReg
  exact hReg

/-- For a connected finite graph `G` and any subgraph `T : G.Subgraph`,
`worstCaseSteinerScenario l u T` maximizes `c ↦ steinerRegret G Q c T` over `scenarioSet G l u`.
-/
theorem isMaxOn_worstCaseSteinerScenario {G : SimpleGraph V} (hG : G.Connected)
    (Q : Finset V) (l u : Sym2 V → ℝ) (T : G.Subgraph) :
    IsMaxOn (fun c ↦ steinerRegret G Q c T) (scenarioSet G l u)
      (worstCaseSteinerScenario l u T) := fun _ hc ↦
  averbakh_worstCaseSteinerScenario hG Q (fun e he ↦ (hc e he).1.trans (hc e he).2) hc T

end RegretAndAverbakh

/-! ### Robust cost, MMR-STP optimality, and deterministic reduction -/

section RobustCostAndMMRSTP

variable {V : Type*} [Fintype V]

/-- Robust cost (maximum regret) of a subgraph `T : G.Subgraph` over interval bounds `[l, u]`:
the regret of `T` in its worst-case scenario `worstCaseSteinerScenario l u T`. -/
noncomputable def steinerRobustCost (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) : ℝ :=
  steinerRegret G Q (worstCaseSteinerScenario l u T) T

/-- Definitional equality for `steinerRobustCost`. -/
lemma steinerRobustCost_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerRobustCost G Q l u T = steinerRegret G Q (worstCaseSteinerScenario l u T) T := by
  unfold steinerRobustCost; rfl

/-- Evaluation formula for `steinerRobustCost`. -/
@[simp, grind =]
lemma steinerRobustCost_apply (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerRobustCost G Q l u T = steinerRegret G Q (worstCaseSteinerScenario l u T) T := by
  unfold steinerRobustCost; rfl

/-- Exact bridge between `steinerRobustCost` and `Optimization.robustCost`. -/
theorem steinerRobustCost_eq_robustCost [DecidableEq V] (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerRobustCost G Q l u T =
      Optimization.robustCost l u (steinerEdgeSets G Q) T.edgeFinset' := by
  rw [steinerRobustCost_apply, steinerRegret_eq_scenarioRegret, worstCaseSteinerScenario_def,
    Optimization.robustCost_apply]

/-- Expanded form of `steinerRobustCost`:
`steinerEdgeCost u T - optDetSteinerCost G Q (worstCaseSteinerScenario l u T)`. -/
theorem steinerRobustCost_eq_sub (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    steinerRobustCost G Q l u T =
      steinerEdgeCost u T - optDetSteinerCost G Q (worstCaseSteinerScenario l u T) := by
  rw [steinerRobustCost_apply, steinerRegret_apply, steinerEdgeCost_worstCaseSteinerScenario_self]

/-- The robust cost of any feasible Steiner tree `T ∈ steinerTrees G Q` is nonnegative. -/
theorem steinerRobustCost_nonneg {G : SimpleGraph V} {Q : Finset V} (l u : Sym2 V → ℝ)
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) : 0 ≤ steinerRobustCost G Q l u T :=
  steinerRegret_nonneg _ hT

/-- Maximum-regret representation: on a connected finite graph `G` with
`∀ e ∈ G.edgeSet, l e ≤ u e`, `steinerRobustCost G Q l u T` equals the supremum of
`steinerRegret G Q c T` over `scenarioSet G l u`. -/
theorem steinerRobustCost_eq_sSup {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    {l u : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) (T : G.Subgraph) :
    steinerRobustCost G Q l u T =
      sSup ((fun c ↦ steinerRegret G Q c T) '' scenarioSet G l u) := by
  have hNe : ((fun c ↦ steinerRegret G Q c T) '' scenarioSet G l u).Nonempty :=
    (scenarioSet_nonempty_iff.mpr hle).image _
  have hBdd : BddAbove ((fun c ↦ steinerRegret G Q c T) '' scenarioSet G l u) :=
    ⟨steinerRobustCost G Q l u T, by
      rintro _ ⟨c, hc, rfl⟩; exact averbakh_worstCaseSteinerScenario hG Q hle hc T⟩
  refine le_antisymm
    (le_csSup hBdd
      ⟨worstCaseSteinerScenario l u T, worstCaseSteinerScenario_mem_scenarioSet hle T, rfl⟩)
    (csSup_le hNe (by
      rintro _ ⟨c, hc, rfl⟩; exact averbakh_worstCaseSteinerScenario hG Q hle hc T))

private lemma steinerRobustCost_eq_of_eqOn_edgeSet {G : SimpleGraph V} (Q : Finset V)
    {l₁ u₁ l₂ u₂ : Sym2 V → ℝ} (hl : ∀ e ∈ G.edgeSet, l₁ e = l₂ e)
    (hu : ∀ e ∈ G.edgeSet, u₁ e = u₂ e) (T : G.Subgraph) :
    steinerRobustCost G Q l₁ u₁ T = steinerRobustCost G Q l₂ u₂ T := by
  rw [steinerRobustCost_eq_sub, steinerRobustCost_eq_sub,
    steinerEdgeCost_eq_of_eqOn_edgeSet hu T]
  congr 1
  refine optDetSteinerCost_eq_of_eqOn_edgeSet Q fun e he ↦ ?_
  by_cases heT : e ∈ T.edgeSet
  · rw [worstCaseSteinerScenario_of_mem_edgeSet heT, worstCaseSteinerScenario_of_mem_edgeSet heT,
      hu e he]
  · rw [worstCaseSteinerScenario_of_notMem_edgeSet heT,
      worstCaseSteinerScenario_of_notMem_edgeSet heT, hl e he]

/-- Superset monotonicity of `steinerRobustCost`: when `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`,
`T₁ ∈ steinerTrees G Q`, and `T₁.edgeSet ⊆ T₂.edgeSet`, we have
`steinerRobustCost G Q l u T₁ ≤ steinerRobustCost G Q l u T₂`. -/
theorem steinerRobustCost_mono_of_edgeSet_subset {G : SimpleGraph V} (Q : Finset V)
    {l u : Sym2 V → ℝ} (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e)
    {T₁ T₂ : G.Subgraph} (hT₁ : T₁ ∈ steinerTrees G Q) (hsub : T₁.edgeSet ⊆ T₂.edgeSet) :
    steinerRobustCost G Q l u T₁ ≤ steinerRobustCost G Q l u T₂ := by
  classical
  let l₀ : Sym2 V → ℝ := restrictIntervalScenario G (fun _ ↦ 0) l
  let u₀ : Sym2 V → ℝ := restrictIntervalScenario G (fun _ ↦ 0) u
  have hl₀ : ∀ e, 0 ≤ l₀ e := fun e ↦ by
    dsimp only [l₀]
    by_cases he : e ∈ G.edgeSet
    · rw [restrictIntervalScenario_of_mem_edgeSet he]; exact (hbounds e he).1
    · rw [restrictIntervalScenario_of_notMem_edgeSet he]
  have hlu₀ : ∀ e, l₀ e ≤ u₀ e := fun e ↦ by
    dsimp only [l₀, u₀]
    by_cases he : e ∈ G.edgeSet
    · rw [restrictIntervalScenario_of_mem_edgeSet he, restrictIntervalScenario_of_mem_edgeSet he]
      exact (hbounds e he).2
    · rw [restrictIntervalScenario_of_notMem_edgeSet he,
        restrictIntervalScenario_of_notMem_edgeSet he]
  have hsubFin : T₁.edgeFinset' ⊆ T₂.edgeFinset' := fun e he ↦
    Subgraph.mem_edgeFinset'.mpr (hsub (Subgraph.mem_edgeFinset'.mp he))
  have hEq1 : steinerRobustCost G Q l u T₁ = steinerRobustCost G Q l₀ u₀ T₁ :=
    steinerRobustCost_eq_of_eqOn_edgeSet Q
      (fun _ he ↦ (restrictIntervalScenario_of_mem_edgeSet he).symm)
      (fun _ he ↦ (restrictIntervalScenario_of_mem_edgeSet he).symm) T₁
  have hEq2 : steinerRobustCost G Q l u T₂ = steinerRobustCost G Q l₀ u₀ T₂ :=
    steinerRobustCost_eq_of_eqOn_edgeSet Q
      (fun _ he ↦ (restrictIntervalScenario_of_mem_edgeSet he).symm)
      (fun _ he ↦ (restrictIntervalScenario_of_mem_edgeSet he).symm) T₂
  rw [hEq1, hEq2, steinerRobustCost_eq_robustCost, steinerRobustCost_eq_robustCost]
  exact Optimization.robustCost_mono_of_subset hl₀ hlu₀ (steinerEdgeSets_finite G Q)
    (edgeFinset'_mem_steinerEdgeSets hT₁) hsubFin

/-- Optimal min-max regret value for MMR-STP:
`sInf (steinerRobustCost G Q l u '' steinerTrees G Q)`. -/
noncomputable def mmrStpOptVal (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ) : ℝ :=
  sInf (steinerRobustCost G Q l u '' steinerTrees G Q)

/-- Definitional equality for `mmrStpOptVal`. -/
lemma mmrStpOptVal_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ) :
    mmrStpOptVal G Q l u = sInf (steinerRobustCost G Q l u '' steinerTrees G Q) := by
  unfold mmrStpOptVal; rfl

/-- Evaluation formula for `mmrStpOptVal`. -/
@[simp, grind =]
lemma mmrStpOptVal_apply (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ) :
    mmrStpOptVal G Q l u = sInf (steinerRobustCost G Q l u '' steinerTrees G Q) := by
  unfold mmrStpOptVal; rfl

/-- `T : G.Subgraph` is an optimal solution to MMR-STP if `T ∈ steinerTrees G Q` and `T`
minimizes `steinerRobustCost G Q l u` over `steinerTrees G Q`. -/
def IsMMRSTPOptimal (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) : Prop :=
  T ∈ steinerTrees G Q ∧ IsMinOn (steinerRobustCost G Q l u) (steinerTrees G Q) T

/-- Definitional equality for `IsMMRSTPOptimal`. -/
lemma isMMRSTPOptimal_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (T : G.Subgraph) :
    IsMMRSTPOptimal G Q l u T =
      (T ∈ steinerTrees G Q ∧ IsMinOn (steinerRobustCost G Q l u) (steinerTrees G Q) T) := by
  unfold IsMMRSTPOptimal; rfl

/-- Characterization of `IsMMRSTPOptimal`. -/
@[simp, grind =]
lemma isMMRSTPOptimal_iff {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} :
    IsMMRSTPOptimal G Q l u T ↔
      T ∈ steinerTrees G Q ∧ IsMinOn (steinerRobustCost G Q l u) (steinerTrees G Q) T :=
  Iff.rfl

/-- Every MMR-STP optimal solution belongs to `steinerTrees G Q`. -/
theorem IsMMRSTPOptimal.mem_steinerTrees {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : IsMMRSTPOptimal G Q l u T) : T ∈ steinerTrees G Q :=
  hT.1

/-- Every MMR-STP optimal solution minimizes `steinerRobustCost G Q l u` on `steinerTrees G Q`. -/
theorem IsMMRSTPOptimal.isMinOn {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : IsMMRSTPOptimal G Q l u T) :
    IsMinOn (steinerRobustCost G Q l u) (steinerTrees G Q) T :=
  hT.2

/-- An MMR-STP optimal solution attains `mmrStpOptVal G Q l u`. -/
theorem IsMMRSTPOptimal.mmrStpOptVal_eq {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : IsMMRSTPOptimal G Q l u T) :
    mmrStpOptVal G Q l u = steinerRobustCost G Q l u T := by
  rw [mmrStpOptVal_apply]
  exact sInf_eq_value_of_isMinOn
    (IsMMRSTPOptimal.isMinOn hT) (IsMMRSTPOptimal.mem_steinerTrees hT)

/-- Exact bridge between `mmrStpOptVal` and `Optimization.optRobustCost`. -/
theorem mmrStpOptVal_eq_optRobustCost [DecidableEq V] (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) :
    mmrStpOptVal G Q l u = Optimization.optRobustCost l u (steinerEdgeSets G Q) := by
  rw [mmrStpOptVal_apply, Optimization.optRobustCost_apply, steinerEdgeSets_def, Set.image_image]
  exact congrArg sInf (Set.image_congr fun T _ ↦ steinerRobustCost_eq_robustCost G Q l u T)

/-- For any Steiner tree `T ∈ steinerTrees G Q`,
`mmrStpOptVal G Q l u ≤ steinerRobustCost G Q l u T`. -/
theorem mmrStpOptVal_le {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) :
    mmrStpOptVal G Q l u ≤ steinerRobustCost G Q l u T :=
  csInf_le ((steinerTrees_finite G Q).image _).bddBelow ⟨T, hT, rfl⟩

/-- If `G` is connected and `m ≤ steinerRobustCost G Q l u T` for all `T ∈ steinerTrees G Q`, then
`m ≤ mmrStpOptVal G Q l u`. -/
theorem le_mmrStpOptVal {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    {l u : Sym2 V → ℝ} {m : ℝ}
    (hle : ∀ T ∈ steinerTrees G Q, m ≤ steinerRobustCost G Q l u T) :
    m ≤ mmrStpOptVal G Q l u := by
  rw [mmrStpOptVal_apply]
  exact le_csInf ((steinerTrees_nonempty hG Q).image _) (by rintro _ ⟨T, hT, rfl⟩; exact hle T hT)

/-- Every connected finite graph admits an MMR-STP optimal Steiner tree for any terminal set `Q`
and interval bounds `l, u`. -/
theorem exists_isMMRSTPOptimal {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    (l u : Sym2 V → ℝ) :
    ∃ T : G.Subgraph, IsMMRSTPOptimal G Q l u T := by
  classical
  let F : Finset G.Subgraph := (steinerTrees_finite G Q).toFinset
  obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
  obtain ⟨T, hTF, hMin⟩ := F.exists_min_image (steinerRobustCost G Q l u)
    ⟨T₀, (steinerTrees_finite G Q).mem_toFinset.mpr hT₀⟩
  exact ⟨T, isMMRSTPOptimal_iff.mpr
    ⟨(steinerTrees_finite G Q).mem_toFinset.mp hTF,
      isMinOn_iff.mpr fun T' hT' ↦ hMin T' ((steinerTrees_finite G Q).mem_toFinset.mpr hT')⟩⟩

/-- Diagonal reduction for robust cost: when `l e = c e` and `u e = c e` on every `e ∈ G.edgeSet`,
`steinerRobustCost G Q l u T` equals `steinerEdgeCost c T - optDetSteinerCost G Q c`. -/
theorem steinerRobustCost_diag_eq {G : SimpleGraph V} (Q : Finset V)
    {l u c : Sym2 V → ℝ} (hdiag : ∀ e ∈ G.edgeSet, l e = c e ∧ u e = c e)
    (T : G.Subgraph) :
    steinerRobustCost G Q l u T = steinerEdgeCost c T - optDetSteinerCost G Q c := by
  rw [steinerRobustCost_eq_of_eqOn_edgeSet Q (fun e he ↦ (hdiag e he).1)
    (fun e he ↦ (hdiag e he).2) T, steinerRobustCost_eq_sub]
  congr 1
  refine optDetSteinerCost_eq_of_eqOn_edgeSet Q fun e _ ↦ ?_
  by_cases heT : e ∈ T.edgeSet
  · exact worstCaseSteinerScenario_of_mem_edgeSet heT
  · exact worstCaseSteinerScenario_of_notMem_edgeSet heT

/-- Diagonal reduction for MMR-STP optimality (NP-hardness reduction): when `l e = c e` and
`u e = c e` on every `e ∈ G.edgeSet`, MMR-STP optimal solutions coincide with deterministic
minimum-cost Steiner trees under `c`. -/
theorem isMMRSTPOptimal_diag_iff {G : SimpleGraph V} (Q : Finset V)
    {l u c : Sym2 V → ℝ} (hdiag : ∀ e ∈ G.edgeSet, l e = c e ∧ u e = c e)
    (T : G.Subgraph) :
    IsMMRSTPOptimal G Q l u T ↔
      T ∈ steinerTrees G Q ∧ IsMinOn (steinerEdgeCost c) (steinerTrees G Q) T := by
  simp only [isMMRSTPOptimal_iff, IsMinOn, IsMinFilter, Filter.eventually_principal,
    steinerRobustCost_diag_eq Q hdiag, sub_le_sub_iff_right]

/-- Diagonal reduction for optimal value: on a connected finite graph `G`, when `l e = c e` and
`u e = c e` on every `e ∈ G.edgeSet`, `mmrStpOptVal G Q l u = 0`. -/
theorem mmrStpOptVal_diag_eq {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    {l u c : Sym2 V → ℝ} (hdiag : ∀ e ∈ G.edgeSet, l e = c e ∧ u e = c e) :
    mmrStpOptVal G Q l u = 0 := by
  obtain ⟨T, hT, hMin⟩ := exists_isMinOn_steinerTrees hG Q c
  have hOpt : IsMMRSTPOptimal G Q l u T :=
    (isMMRSTPOptimal_diag_iff Q hdiag T).mpr ⟨hT, hMin⟩
  rw [IsMMRSTPOptimal.mmrStpOptVal_eq hOpt, steinerRobustCost_diag_eq Q hdiag,
    optDetSteinerCost_eq_of_isMinOn hT hMin, sub_self]

end RobustCostAndMMRSTP

end Papers.arxiv_2101_03347

end
