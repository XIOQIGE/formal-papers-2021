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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heuristics for the Min-Max Regret Steiner Tree Problem with Interval Costs

Formalization of the three interval-data min-max regret heuristics for the Steiner Tree Problem
with Interval Costs (MMR-STP) — Algorithm Mean (AM), Algorithm Upper (AU), and Algorithm Mean
Upper (AMU) — together with their approximation and unboundedness properties, warm-start bound
relationship to optimal MMR-STP cost, and a concrete non-terminal Steiner-tree benchmark on
`Fin 4`.

## Main declarations

- **Algorithm Mean (AM)**: `Papers.arxiv_2101_03347.midpointSteinerScenario`,
  `Papers.arxiv_2101_03347.midpointSteinerScenario_def`,
  `Papers.arxiv_2101_03347.midpointSteinerScenario_apply`,
  `Papers.arxiv_2101_03347.midpointSteinerScenario_mem_scenarioSet`,
  `Papers.arxiv_2101_03347.IsAMSolution`, `Papers.arxiv_2101_03347.isAMSolution_def`,
  `Papers.arxiv_2101_03347.isAMSolution_iff`,
  `Papers.arxiv_2101_03347.IsAMSolution.mem_steinerTrees`,
  `Papers.arxiv_2101_03347.IsAMSolution.isMinOn`,
  `Papers.arxiv_2101_03347.exists_isAMSolution`,
  `Papers.arxiv_2101_03347.IsAMSolution.two_approx`,
  `Papers.arxiv_2101_03347.IsAMSolution.robustCost_le_two_mul_opt`.
- **Algorithm Upper (AU)**: `Papers.arxiv_2101_03347.IsAUSolution`,
  `Papers.arxiv_2101_03347.isAUSolution_def`, `Papers.arxiv_2101_03347.isAUSolution_iff`,
  `Papers.arxiv_2101_03347.IsAUSolution.mem_steinerTrees`,
  `Papers.arxiv_2101_03347.IsAUSolution.isMinOn`,
  `Papers.arxiv_2101_03347.exists_isAUSolution`,
  `Papers.arxiv_2101_03347.exists_isAUSolution_unbounded_ratio`.
- **Algorithm Mean Upper (AMU) and warm-start bounds**:
  `Papers.arxiv_2101_03347.amuSteinerTree`, `Papers.arxiv_2101_03347.amuSteinerTree_def`,
  `Papers.arxiv_2101_03347.amuSteinerTree_mem_steinerTrees`,
  `Papers.arxiv_2101_03347.steinerRobustCost_amuSteinerTree_eq_min`,
  `Papers.arxiv_2101_03347.steinerRobustCost_amuSteinerTree_le_left`,
  `Papers.arxiv_2101_03347.steinerRobustCost_amuSteinerTree_le_right`,
  `Papers.arxiv_2101_03347.amuSteinerTree_two_approx`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_le_amuSteinerTree`.
- **Concrete `Fin 4` Steiner-tree benchmark**:
  `Papers.arxiv_2101_03347.steinerHubGraph`,
  `Papers.arxiv_2101_03347.steinerHubGraph_def`,
  `Papers.arxiv_2101_03347.steinerHubGraph_connected`,
  `Papers.arxiv_2101_03347.steinerHubTerminals`,
  `Papers.arxiv_2101_03347.steinerHubTerminals_def`,
  `Papers.arxiv_2101_03347.steinerHubLower`,
  `Papers.arxiv_2101_03347.steinerHubLower_def`,
  `Papers.arxiv_2101_03347.steinerHubLower_apply`,
  `Papers.arxiv_2101_03347.steinerHubUpper`,
  `Papers.arxiv_2101_03347.steinerHubUpper_def`,
  `Papers.arxiv_2101_03347.steinerHubUpper_apply`,
  `Papers.arxiv_2101_03347.steinerHubLower_pos_and_le_upper`,
  `Papers.arxiv_2101_03347.steinerHubStarTree`,
  `Papers.arxiv_2101_03347.steinerHubStarTree_def`,
  `Papers.arxiv_2101_03347.steinerHubStarTree_mem_steinerTrees`,
  `Papers.arxiv_2101_03347.steinerHubPathTree`,
  `Papers.arxiv_2101_03347.steinerHubPathTree_def`,
  `Papers.arxiv_2101_03347.steinerHubPathTree_mem_steinerTrees`,
  `Papers.arxiv_2101_03347.steinerHubBenchmark`.

## Source correspondence

Corresponds to Section 5 (``) and Section 6 (``,
warm-start relationship) of `main.tex` (`arXiv:2101.03347`):
- Midpoint scenario `s^=`, Algorithm Mean (AM), and the Kasperski–Zieliński `2`-approximation
  guarantee: `Papers.arxiv_2101_03347.midpointSteinerScenario`,
  `Papers.arxiv_2101_03347.IsAMSolution`, `Papers.arxiv_2101_03347.exists_isAMSolution`,
  `Papers.arxiv_2101_03347.IsAMSolution.two_approx`,
  `Papers.arxiv_2101_03347.IsAMSolution.robustCost_le_two_mul_opt`.
- Upper scenario `s^+`, Algorithm Upper (AU), and unboundedness of the AU approximation ratio:
  `Papers.arxiv_2101_03347.IsAUSolution`, `Papers.arxiv_2101_03347.exists_isAUSolution`,
  `Papers.arxiv_2101_03347.exists_isAUSolution_unbounded_ratio`.
- Algorithm Mean Upper (AMU), `2`-approximation inheritance, and Section 6 comparison against
  `mmrStpOptVal`: `Papers.arxiv_2101_03347.amuSteinerTree`,
  `Papers.arxiv_2101_03347.steinerRobustCost_amuSteinerTree_eq_min`,
  `Papers.arxiv_2101_03347.amuSteinerTree_two_approx`,
  `Papers.arxiv_2101_03347.mmrStpOptVal_le_amuSteinerTree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03347

open SimpleGraph

/-! ### 1. Algorithm Mean (AM) and the 2-Approximation Guarantee -/

section AlgorithmMean

section MidpointScenario

variable {V : Type*}

/-- Midpoint edge-cost scenario `s^=` assigning `(l e + u e) / 2` to every edge `e : Sym2 V`. -/
noncomputable def midpointSteinerScenario (l u : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Optimization.midpointScenario l u

/-- Definitional equality for `midpointSteinerScenario`. -/
lemma midpointSteinerScenario_def (l u : Sym2 V → ℝ) :
    midpointSteinerScenario l u = Optimization.midpointScenario l u := by
  unfold midpointSteinerScenario; rfl

/-- Pointwise evaluation formula for `midpointSteinerScenario`. -/
@[simp, grind =]
lemma midpointSteinerScenario_apply (l u : Sym2 V → ℝ) (e : Sym2 V) :
    midpointSteinerScenario l u e = (l e + u e) / 2 := by
  unfold midpointSteinerScenario; rfl

/-- Whenever `l e ≤ u e` for every `e ∈ G.edgeSet`, `midpointSteinerScenario l u` belongs to
`scenarioSet G l u`. -/
theorem midpointSteinerScenario_mem_scenarioSet {G : SimpleGraph V} {l u : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) :
    midpointSteinerScenario l u ∈ scenarioSet G l u := by
  refine mem_scenarioSet_iff.mpr fun e he ↦ ?_
  rw [midpointSteinerScenario_apply]
  constructor <;> linarith [hle e he]

end MidpointScenario

variable {V : Type*} [Fintype V]

/-- `T : G.Subgraph` is an Algorithm Mean (AM) heuristic solution for terminals `Q` and interval
bounds `[l, u]` if `T` is a feasible Steiner tree minimizing `steinerEdgeCost` in
`midpointSteinerScenario l u`. -/
def IsAMSolution (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ) (T : G.Subgraph) : Prop :=
  T ∈ steinerTrees G Q ∧
    IsMinOn (steinerEdgeCost (midpointSteinerScenario l u)) (steinerTrees G Q) T

/-- Definitional equality for `IsAMSolution`. -/
lemma isAMSolution_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ) (T : G.Subgraph) :
    IsAMSolution G Q l u T = (T ∈ steinerTrees G Q ∧
      IsMinOn (steinerEdgeCost (midpointSteinerScenario l u)) (steinerTrees G Q) T) := by
  unfold IsAMSolution; rfl

/-- Characterization of `IsAMSolution`. -/
@[simp, grind =]
lemma isAMSolution_iff {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ} {T : G.Subgraph} :
    IsAMSolution G Q l u T ↔ T ∈ steinerTrees G Q ∧
      IsMinOn (steinerEdgeCost (midpointSteinerScenario l u)) (steinerTrees G Q) T := Iff.rfl

/-- Every AM solution is a feasible Steiner tree for `Q` in `G`. -/
theorem IsAMSolution.mem_steinerTrees {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hAM : IsAMSolution G Q l u T) : T ∈ steinerTrees G Q := hAM.1

/-- Every AM solution minimizes `steinerEdgeCost (midpointSteinerScenario l u)` over
`steinerTrees G Q`. -/
theorem IsAMSolution.isMinOn {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {T : G.Subgraph} (hAM : IsAMSolution G Q l u T) :
    IsMinOn (steinerEdgeCost (midpointSteinerScenario l u)) (steinerTrees G Q) T := hAM.2

/-- Every connected finite graph admits at least one Algorithm Mean (AM) solution for any terminal
set `Q` and interval bounds `l, u`. -/
theorem exists_isAMSolution {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    (l u : Sym2 V → ℝ) : ∃ T : G.Subgraph, IsAMSolution G Q l u T := by
  obtain ⟨T, hT, hMin⟩ := exists_isMinOn_steinerTrees hG Q (midpointSteinerScenario l u)
  exact ⟨T, isAMSolution_iff.mpr ⟨hT, hMin⟩⟩

private lemma steinerRobustCost_restrictIntervalScenario_right (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerRobustCost G Q l (restrictIntervalScenario G l u) T =
      steinerRobustCost G Q l u T := by
  rw [steinerRobustCost_eq_sub, steinerRobustCost_eq_sub,
    steinerEdgeCost_restrictIntervalScenario l u T]
  congr 1; refine optDetSteinerCost_eq_of_eqOn_edgeSet Q fun e he ↦ ?_
  by_cases heT : e ∈ T.edgeSet
  · rw [worstCaseSteinerScenario_of_mem_edgeSet heT, worstCaseSteinerScenario_of_mem_edgeSet heT,
      restrictIntervalScenario_of_mem_edgeSet he]
  · rw [worstCaseSteinerScenario_of_notMem_edgeSet heT,
      worstCaseSteinerScenario_of_notMem_edgeSet heT]

private lemma isMinOn_midpoint_steinerEdgeSets {G : SimpleGraph V} {Q : Finset V}
    {l u : Sym2 V → ℝ} {T_AM : G.Subgraph} (hAM : IsAMSolution G Q l u T_AM) :
    IsMinOn (Optimization.detSolutionCost
        (Optimization.midpointScenario l (restrictIntervalScenario G l u)))
      (steinerEdgeSets G Q) T_AM.edgeFinset' := by
  have hMidEq : ∀ H : G.Subgraph,
      Optimization.detSolutionCost
          (Optimization.midpointScenario l (restrictIntervalScenario G l u)) H.edgeFinset' =
        steinerEdgeCost (midpointSteinerScenario l u) H := fun H ↦ by
    rw [detSolutionCost_edgeFinset']; refine steinerEdgeCost_eq_of_eqOn_edgeSet (fun e he ↦ ?_) H
    rw [Optimization.midpointScenario_apply, midpointSteinerScenario_apply,
      restrictIntervalScenario_of_mem_edgeSet he]
  refine isMinOn_iff.mpr fun _ hx ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_steinerEdgeSets_iff.mp hx
  change Optimization.detSolutionCost
      (Optimization.midpointScenario l (restrictIntervalScenario G l u)) T_AM.edgeFinset' ≤
    Optimization.detSolutionCost
      (Optimization.midpointScenario l (restrictIntervalScenario G l u)) T.edgeFinset'
  rw [hMidEq T_AM, hMidEq T]; exact isMinOn_iff.mp hAM.isMinOn T hT

/-- **Kasperski–Zieliński 2-approximation theorem for Algorithm Mean (AM)**: on a connected finite
graph `G` with `∀ e ∈ G.edgeSet, l e ≤ u e`, any AM solution `T_AM` has robust cost at most twice
the robust cost of any feasible Steiner tree `T ∈ steinerTrees G Q`. -/
theorem IsAMSolution.two_approx {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    {l u : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) {T_AM : G.Subgraph}
    (hAM : IsAMSolution G Q l u T_AM) :
    ∀ T ∈ steinerTrees G Q,
      steinerRobustCost G Q l u T_AM ≤ 2 * steinerRobustCost G Q l u T := by
  classical
  intro T hT
  have hBound := Optimization.robustCost_le_two_mul_of_isMinOn_midpoint
    (restrictIntervalScenario_lower_le hle)
    (steinerEdgeSets_nonempty hG Q) (steinerEdgeSets_finite G Q)
    (edgeFinset'_mem_steinerEdgeSets hAM.mem_steinerTrees)
    (isMinOn_midpoint_steinerEdgeSets hAM) (edgeFinset'_mem_steinerEdgeSets hT)
  rwa [← steinerRobustCost_eq_robustCost, ← steinerRobustCost_eq_robustCost,
    steinerRobustCost_restrictIntervalScenario_right,
    steinerRobustCost_restrictIntervalScenario_right] at hBound

/-- **Global 2-approximation bound for Algorithm Mean (AM)**: on a connected finite graph `G` with
`∀ e ∈ G.edgeSet, l e ≤ u e`, any AM solution `T_AM` satisfies
`steinerRobustCost G Q l u T_AM ≤ 2 * mmrStpOptVal G Q l u`. -/
theorem IsAMSolution.robustCost_le_two_mul_opt {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {l u : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) {T_AM : G.Subgraph}
    (hAM : IsAMSolution G Q l u T_AM) :
    steinerRobustCost G Q l u T_AM ≤ 2 * mmrStpOptVal G Q l u := by
  have hHalf : steinerRobustCost G Q l u T_AM / 2 ≤ mmrStpOptVal G Q l u :=
    le_mmrStpOptVal hG fun T hT ↦ by linarith [hAM.two_approx hG hle T hT]
  linarith

end AlgorithmMean

/-! ### 2. Algorithm Upper (AU) and Unbounded Approximation Ratio -/

section AlgorithmUpper

variable {V : Type*} [Fintype V]

/-- `T : G.Subgraph` is an Algorithm Upper (AU) heuristic solution for terminals `Q` and upper
scenario `u` if `T` is a feasible Steiner tree minimizing `steinerEdgeCost u`. -/
def IsAUSolution (G : SimpleGraph V) (Q : Finset V) (u : Sym2 V → ℝ) (T : G.Subgraph) : Prop :=
  T ∈ steinerTrees G Q ∧ IsMinOn (steinerEdgeCost u) (steinerTrees G Q) T

/-- Definitional equality for `IsAUSolution`. -/
lemma isAUSolution_def (G : SimpleGraph V) (Q : Finset V) (u : Sym2 V → ℝ) (T : G.Subgraph) :
    IsAUSolution G Q u T =
      (T ∈ steinerTrees G Q ∧ IsMinOn (steinerEdgeCost u) (steinerTrees G Q) T) := by
  unfold IsAUSolution; rfl

/-- Characterization of `IsAUSolution`. -/
@[simp, grind =]
lemma isAUSolution_iff {G : SimpleGraph V} {Q : Finset V} {u : Sym2 V → ℝ} {T : G.Subgraph} :
    IsAUSolution G Q u T ↔
      T ∈ steinerTrees G Q ∧ IsMinOn (steinerEdgeCost u) (steinerTrees G Q) T := Iff.rfl

/-- Every AU solution is a feasible Steiner tree for `Q` in `G`. -/
theorem IsAUSolution.mem_steinerTrees {G : SimpleGraph V} {Q : Finset V} {u : Sym2 V → ℝ}
    {T : G.Subgraph} (hAU : IsAUSolution G Q u T) : T ∈ steinerTrees G Q := hAU.1

/-- Every AU solution minimizes `steinerEdgeCost u` over `steinerTrees G Q`. -/
theorem IsAUSolution.isMinOn {G : SimpleGraph V} {Q : Finset V} {u : Sym2 V → ℝ}
    {T : G.Subgraph} (hAU : IsAUSolution G Q u T) :
    IsMinOn (steinerEdgeCost u) (steinerTrees G Q) T := hAU.2

/-- Every connected finite graph admits at least one Algorithm Upper (AU) solution for any terminal
set `Q` and upper cost function `u`. -/
theorem exists_isAUSolution {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    (u : Sym2 V → ℝ) : ∃ T : G.Subgraph, IsAUSolution G Q u T := by
  obtain ⟨T, hT, hMin⟩ := exists_isMinOn_steinerTrees hG Q u
  exact ⟨T, isAUSolution_iff.mpr ⟨hT, hMin⟩⟩

end AlgorithmUpper

section AUUnboundedWitness

private def auUnboundedLower (M : ℕ) (e : Sym2 (Fin 3)) : ℕ :=
  if e = s(0, 1) then M + 1 else 1

private def auUnboundedUpper (M : ℕ) (e : Sym2 (Fin 3)) : ℕ :=
  if e = s(0, 1) ∨ e = s(0, 2) then M + 1 else 1

private lemma one_le_auUnboundedLower (M : ℕ) (e : Sym2 (Fin 3)) :
    (1 : ℝ) ≤ (auUnboundedLower M e : ℝ) := by
  dsimp [auUnboundedLower]; split_ifs <;> exact Nat.one_le_cast.mpr (by omega)

private lemma one_le_auUnboundedUpper (M : ℕ) (e : Sym2 (Fin 3)) :
    (1 : ℝ) ≤ (auUnboundedUpper M e : ℝ) := by
  dsimp [auUnboundedUpper]; split_ifs <;> exact Nat.one_le_cast.mpr (by omega)

private lemma directTerminalSubgraph_edgeFinset :
    directTerminalSubgraph.edgeFinset' = {s(0, 1)} := by
  ext e; simp [directTerminalSubgraph_def]

private lemma steinerNodeSubgraph_edgeFinset :
    steinerNodeSubgraph.edgeFinset' = {s(0, 2), s(1, 2)} := by
  ext e; simp [steinerNodeSubgraph_def, or_comm]

private lemma steinerTrees_fin_three_edgeFinset_cases {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : T ∈ steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))) :
    T = directTerminalSubgraph ∨ T.edgeFinset'.card = 2 := by
  rw [mem_steinerTrees_iff] at hT
  have h0 : (0 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  have h1 : (1 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  by_cases h2 : (2 : Fin 3) ∈ T.verts
  · right; have hv : T.verts = Set.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hc := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc; omega
  · left; have hv : T.verts = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hc := hT.card_edgeFinset'_add_one; rw [hv, Set.ncard_pair (by decide)] at hc
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : T.edgeFinset'.card = 1)
    have he_set : e ∈ T.edgeSet := Subgraph.mem_edgeFinset'.mp (he ▸ Finset.mem_singleton_self e)
    have he_eq : e = s(0, 1) := by
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ T.verts := T.edge_vert he_set; have hb : b ∈ T.verts := T.edge_vert he_set.symm
      rw [hv] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl (T.adj_sub he_set).ne | rfl | rw [Sym2.eq_swap]
    refine injOn_edgeFinset'_steinerTrees ⟨0, by simp⟩ (mem_steinerTrees_iff.mpr hT)
      (mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph) ?_
    rw [he, he_eq, directTerminalSubgraph_edgeFinset]

private lemma card_two_sub_top_fin_three_has_expensive_edge {E' : Finset (Sym2 (Fin 3))}
    (hsub : ∀ e ∈ E', e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet) (hcard : E'.card = 2) :
    s(0, 1) ∈ E' ∨ s(0, 2) ∈ E' := by
  by_contra hnone; rw [not_or] at hnone; rcases hnone with ⟨h01, h02⟩
  have h10 : s(1, 0) ∉ E' := Sym2.eq_swap ▸ h01
  have h20 : s(2, 0) ∉ E' := Sym2.eq_swap ▸ h02
  have hsub1 : E' ⊆ {s(1, 2)} := fun e he ↦ by
    have heG := hsub e he; induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, top_adj] at heG; fin_cases a <;> fin_cases b <;> dsimp at he heG ⊢ <;>
      first | exact absurd rfl heG | contradiction | simp
  have hle := Finset.card_le_card hsub1; simp [hcard] at hle

private lemma sum_card_two_ge_of_expensive {c : Sym2 (Fin 3) → ℝ} (B : ℝ)
    (hc1 : ∀ e, (1 : ℝ) ≤ c e) (hc01 : B ≤ c s(0, 1)) (hc02 : B ≤ c s(0, 2))
    {T : (⊤ : SimpleGraph (Fin 3)).Subgraph} (hcard : T.edgeFinset'.card = 2) :
    B + 1 ≤ steinerEdgeCost c T := by
  obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.mp hcard
  have hexp := card_two_sub_top_fin_three_has_expensive_edge
    (fun e he ↦ T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he)) hcard
  rw [steinerEdgeCost_apply, hE, Finset.sum_pair hab]
  rw [hE] at hexp; simp only [Finset.mem_insert, Finset.mem_singleton] at hexp
  rcases hexp with (rfl | rfl) | (rfl | rfl) <;> first | linarith [hc1 b] | linarith [hc1 a]

private lemma card_two_upper_cost_ge (M : ℕ) {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hcard : T.edgeFinset'.card = 2) :
    (M : ℝ) + 2 ≤ steinerEdgeCost (fun e ↦ (auUnboundedUpper M e : ℝ)) T := by
  have h := sum_card_two_ge_of_expensive ((M : ℝ) + 1) (one_le_auUnboundedUpper M)
    (by simp [auUnboundedUpper]) (by simp [auUnboundedUpper]) hcard; linarith

private lemma lower_bound_worstCase_direct {M : ℕ} (hM1 : 1 ≤ M)
    {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : T ∈ steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))) :
    (2 : ℝ) ≤ steinerEdgeCost (worstCaseSteinerScenario (fun e ↦ (auUnboundedLower M e : ℝ))
      (fun e ↦ (auUnboundedUpper M e : ℝ)) directTerminalSubgraph) T := by
  have hge1 : ∀ e, (1 : ℝ) ≤ worstCaseSteinerScenario (fun x ↦ (auUnboundedLower M x : ℝ))
      (fun x ↦ (auUnboundedUpper M x : ℝ)) directTerminalSubgraph e := fun e ↦ by
    by_cases he : e ∈ directTerminalSubgraph.edgeSet
    · rw [worstCaseSteinerScenario_of_mem_edgeSet he]; exact one_le_auUnboundedUpper M e
    · rw [worstCaseSteinerScenario_of_notMem_edgeSet he]; exact one_le_auUnboundedLower M e
  rcases steinerTrees_fin_three_edgeFinset_cases hT with rfl | hcard2
  · rw [steinerEdgeCost_worstCaseSteinerScenario_self, steinerEdgeCost_apply,
      directTerminalSubgraph_edgeFinset, Finset.sum_singleton]
    have hM1' : ((auUnboundedUpper M s(0, 1) : ℕ) : ℝ) = (M : ℝ) + 1 := by simp [auUnboundedUpper]
    linarith [(by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  · obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.mp hcard2
    rw [steinerEdgeCost_apply, hE, Finset.sum_pair hab]; linarith [hge1 a, hge1 b]

private lemma lower_bound_worstCase_steinerNode (M : ℕ)
    {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : T ∈ steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))) :
    (M : ℝ) + 1 ≤ steinerEdgeCost (worstCaseSteinerScenario (fun e ↦ (auUnboundedLower M e : ℝ))
      (fun e ↦ (auUnboundedUpper M e : ℝ)) steinerNodeSubgraph) T := by
  let cS := worstCaseSteinerScenario
    (fun e ↦ (auUnboundedLower M e : ℝ)) (fun e ↦ (auUnboundedUpper M e : ℝ)) steinerNodeSubgraph
  have hcS_ge1 : ∀ e, (1 : ℝ) ≤ cS e := fun e ↦ by
    dsimp [cS]; by_cases he : e ∈ steinerNodeSubgraph.edgeSet
    · rw [worstCaseSteinerScenario_of_mem_edgeSet he]; exact one_le_auUnboundedUpper M e
    · rw [worstCaseSteinerScenario_of_notMem_edgeSet he]; exact one_le_auUnboundedLower M e
  have hcS01 : cS s(0, 1) = (M : ℝ) + 1 := by
    dsimp [cS]; rw [worstCaseSteinerScenario_of_notMem_edgeSet (by
      rw [← Subgraph.mem_edgeFinset', steinerNodeSubgraph_edgeFinset]; decide)]
    simp [auUnboundedLower]
  have hcS02 : cS s(0, 2) = (M : ℝ) + 1 := by
    dsimp [cS]; rw [worstCaseSteinerScenario_of_mem_edgeSet (by
      rw [← Subgraph.mem_edgeFinset', steinerNodeSubgraph_edgeFinset]; simp)]
    simp [auUnboundedUpper]
  rcases steinerTrees_fin_three_edgeFinset_cases hT with rfl | hcard2
  · rw [steinerEdgeCost_apply, directTerminalSubgraph_edgeFinset, Finset.sum_singleton]
    change (M : ℝ) + 1 ≤ cS s(0, 1); linarith
  · have h2 := sum_card_two_ge_of_expensive ((M : ℝ) + 1) hcS_ge1 (le_of_eq hcS01.symm)
      (le_of_eq hcS02.symm) hcard2
    change (M : ℝ) + 1 ≤ steinerEdgeCost cS T; linarith

/-- **Unboundedness of the Algorithm Upper (AU) approximation ratio**: for every constant `C : ℝ`,
there exist positive natural-number interval edge bounds `lNat, uNat : Sym2 (Fin 3) → ℕ` on the
connected complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) with terminals `Q = {0, 1}` and root
`0 ∈ Q` such that `directTerminalSubgraph` is the unique AU solution, `0 < mmrStpOptVal`, and the
robust cost of `directTerminalSubgraph` strictly exceeds `C * mmrStpOptVal`. -/
theorem exists_isAUSolution_unbounded_ratio (C : ℝ) :
    let G := (⊤ : SimpleGraph (Fin 3)); let Q : Finset (Fin 3) := {0, 1}
    ∃ (lNat uNat : Sym2 (Fin 3) → ℕ),
      let l : Sym2 (Fin 3) → ℝ := fun e ↦ (lNat e : ℝ)
      let u : Sym2 (Fin 3) → ℝ := fun e ↦ (uNat e : ℝ)
      G.Connected ∧ (0 : Fin 3) ∈ Q ∧
      (∀ e ∈ G.edgeSet, 0 < lNat e ∧ lNat e ≤ uNat e) ∧
      (∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e) ∧
      IsAUSolution G Q u directTerminalSubgraph ∧
      (∀ T, IsAUSolution G Q u T → T = directTerminalSubgraph) ∧
      0 < mmrStpOptVal G Q l u ∧
      C * mmrStpOptVal G Q l u < steinerRobustCost G Q l u directTerminalSubgraph := by
  intro G Q; obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 + 2); let M : ℕ := N + 2
  have hMC : C + 2 < (M : ℝ) :=
    by linarith [le_max_left C 0, (by exact_mod_cast rfl : (N : ℝ) + 2 = M)]
  refine ⟨auUnboundedLower M, auUnboundedUpper M, ?_⟩; intro l u
  have hBoundsNat : ∀ e ∈ G.edgeSet, 0 < auUnboundedLower M e ∧
      auUnboundedLower M e ≤ auUnboundedUpper M e := fun e _ ↦ by
    dsimp [auUnboundedLower, auUnboundedUpper]; by_cases h01 : e = s(0, 1)
    · simp [h01]
    · by_cases h02 : e = s(0, 2) <;> simp [h01, h02]
  have hBoundsReal : ∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e := fun e he ↦
    ⟨Nat.cast_pos.mpr (hBoundsNat e he).1, Nat.cast_le.mpr (hBoundsNat e he).2⟩
  have hD_mem : directTerminalSubgraph ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph
  have hS_mem : steinerNodeSubgraph ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_steinerNodeSubgraph
  have hCostUD : steinerEdgeCost u directTerminalSubgraph = (M : ℝ) + 1 := by
    rw [steinerEdgeCost_apply, directTerminalSubgraph_edgeFinset, Finset.sum_singleton]
    simp [u, auUnboundedUpper]
  have hCostU_gt : ∀ T ∈ steinerTrees G Q, T ≠ directTerminalSubgraph →
      (M : ℝ) + 2 ≤ steinerEdgeCost u T := fun T hT hne ↦
    (steinerTrees_fin_three_edgeFinset_cases hT).elim (fun h ↦ absurd h hne)
      (card_two_upper_cost_ge M)
  have hAU_D : IsAUSolution G Q u directTerminalSubgraph := by
    refine isAUSolution_iff.mpr ⟨hD_mem, isMinOn_iff.mpr fun T hT ↦ ?_⟩
    by_cases hEq : T = directTerminalSubgraph
    · rw [hEq]
    · have hgt := hCostU_gt T hT hEq
      change steinerEdgeCost u directTerminalSubgraph ≤ steinerEdgeCost u T; linarith
  have hAU_uniq : ∀ T, IsAUSolution G Q u T → T = directTerminalSubgraph := fun T hAU ↦ by
    by_contra hne; have hle := isMinOn_iff.mp hAU.isMinOn directTerminalSubgraph hD_mem
    have hgt := hCostU_gt T hAU.mem_steinerTrees hne
    change steinerEdgeCost u T ≤ steinerEdgeCost u directTerminalSubgraph at hle; linarith
  have hOptWC_D :
      optDetSteinerCost G Q (worstCaseSteinerScenario l u directTerminalSubgraph) = 2 := by
    refine le_antisymm ((optDetSteinerCost_le hS_mem).trans ?_)
      (le_optDetSteinerCost connected_top fun T hT ↦ lower_bound_worstCase_direct (by omega) hT)
    rw [steinerEdgeCost_apply, steinerNodeSubgraph_edgeFinset, Finset.sum_pair (by decide),
      worstCaseSteinerScenario_of_notMem_edgeSet (by
        rw [← Subgraph.mem_edgeFinset', directTerminalSubgraph_edgeFinset]; decide),
      worstCaseSteinerScenario_of_notMem_edgeSet (by
        rw [← Subgraph.mem_edgeFinset', directTerminalSubgraph_edgeFinset]; decide)]
    simp [l, auUnboundedLower]; norm_num
  have hRobD : steinerRobustCost G Q l u directTerminalSubgraph = (M : ℝ) - 1 := by
    rw [steinerRobustCost_eq_sub, hCostUD, hOptWC_D]; ring
  have hCostUS : steinerEdgeCost u steinerNodeSubgraph = (M : ℝ) + 2 := by
    rw [steinerEdgeCost_apply, steinerNodeSubgraph_edgeFinset, Finset.sum_pair (by decide)]
    simp [u, auUnboundedUpper]; ring
  have hOptWC_S :
      optDetSteinerCost G Q (worstCaseSteinerScenario l u steinerNodeSubgraph) = (M : ℝ) + 1 := by
    refine le_antisymm ((optDetSteinerCost_le hD_mem).trans ?_)
      (le_optDetSteinerCost connected_top fun T hT ↦ lower_bound_worstCase_steinerNode M hT)
    rw [steinerEdgeCost_apply, directTerminalSubgraph_edgeFinset, Finset.sum_singleton,
      worstCaseSteinerScenario_of_notMem_edgeSet (by
        rw [← Subgraph.mem_edgeFinset', steinerNodeSubgraph_edgeFinset]; decide)]
    simp [l, auUnboundedLower]
  have hRobS : steinerRobustCost G Q l u steinerNodeSubgraph = 1 := by
    rw [steinerRobustCost_eq_sub, hCostUS, hOptWC_S]; ring
  have hOptVal : mmrStpOptVal G Q l u = 1 := by
    refine le_antisymm (hRobS ▸ mmrStpOptVal_le hS_mem)
      (le_mmrStpOptVal connected_top fun T hT ↦ ?_)
    rcases steinerTrees_fin_three_edgeFinset_cases hT with rfl | hcard2
    · change (1 : ℝ) ≤ steinerRobustCost G Q l u directTerminalSubgraph
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : 2 ≤ M)
      rw [hRobD]; linarith
    · rw [steinerRobustCost_eq_sub]
      have hUT : (M : ℝ) + 2 ≤ steinerEdgeCost u T := card_two_upper_cost_ge M hcard2
      have hOptLe : optDetSteinerCost G Q (worstCaseSteinerScenario l u T) ≤ (M : ℝ) + 1 := by
        refine (optDetSteinerCost_le hD_mem).trans ?_
        rw [steinerEdgeCost_apply, directTerminalSubgraph_edgeFinset, Finset.sum_singleton]
        by_cases h01 : s(0, 1) ∈ T.edgeSet
        · rw [worstCaseSteinerScenario_of_mem_edgeSet h01]; simp [u, auUnboundedUpper]
        · rw [worstCaseSteinerScenario_of_notMem_edgeSet h01]; simp [l, auUnboundedLower]
      linarith
  exact ⟨connected_top, by simp [Q], hBoundsNat, hBoundsReal, hAU_D, hAU_uniq,
    by rw [hOptVal]; norm_num, by rw [hOptVal, hRobD]; linarith⟩

end AUUnboundedWitness

/-! ### 3. Algorithm Mean Upper (AMU) and Warm-Start Bounds -/

section AlgorithmMeanUpper

variable {V : Type*} [Fintype V]

/-- Algorithm Mean Upper (AMU) heuristic solution: returns whichever of `T_AM` and `T_AU` achieves
the smaller `steinerRobustCost Q l u`. -/
noncomputable def amuSteinerTree (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T_AM T_AU : G.Subgraph) : G.Subgraph := by
  classical
  exact if steinerRobustCost G Q l u T_AM ≤ steinerRobustCost G Q l u T_AU then T_AM else T_AU

/-- Definitional formula for `amuSteinerTree`. -/
lemma amuSteinerTree_def (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T_AM T_AU : G.Subgraph)
    [Decidable (steinerRobustCost G Q l u T_AM ≤ steinerRobustCost G Q l u T_AU)] :
    amuSteinerTree G Q l u T_AM T_AU =
      if steinerRobustCost G Q l u T_AM ≤ steinerRobustCost G Q l u T_AU then T_AM else T_AU := by
  unfold amuSteinerTree; congr!

/-- If `T_AM` and `T_AU` are feasible Steiner trees for `Q` in `G`, then so is
`amuSteinerTree G Q l u T_AM T_AU`. -/
theorem amuSteinerTree_mem_steinerTrees {G : SimpleGraph V} {Q : Finset V}
    {l u : Sym2 V → ℝ} {T_AM T_AU : G.Subgraph} (hAM : T_AM ∈ steinerTrees G Q)
    (hAU : T_AU ∈ steinerTrees G Q) : amuSteinerTree G Q l u T_AM T_AU ∈ steinerTrees G Q := by
  classical
  rw [amuSteinerTree_def]; split_ifs <;> assumption

/-- The robust cost of `amuSteinerTree G Q l u T_AM T_AU` equals the minimum of the robust costs of
`T_AM` and `T_AU`. -/
@[grind =]
theorem steinerRobustCost_amuSteinerTree_eq_min (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T_AM T_AU : G.Subgraph) :
    steinerRobustCost G Q l u (amuSteinerTree G Q l u T_AM T_AU) =
      min (steinerRobustCost G Q l u T_AM) (steinerRobustCost G Q l u T_AU) := by
  classical
  rw [amuSteinerTree_def]
  split_ifs with hle
  · exact (min_eq_left hle).symm
  · exact (min_eq_right (le_of_not_ge hle)).symm

/-- The robust cost of `amuSteinerTree G Q l u T_AM T_AU` is at most that of `T_AM`. -/
theorem steinerRobustCost_amuSteinerTree_le_left (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (T_AM T_AU : G.Subgraph) :
    steinerRobustCost G Q l u (amuSteinerTree G Q l u T_AM T_AU) ≤
      steinerRobustCost G Q l u T_AM :=
  by rw [steinerRobustCost_amuSteinerTree_eq_min]; exact min_le_left _ _

/-- The robust cost of `amuSteinerTree G Q l u T_AM T_AU` is at most that of `T_AU`. -/
theorem steinerRobustCost_amuSteinerTree_le_right (G : SimpleGraph V)
    (Q : Finset V) (l u : Sym2 V → ℝ) (T_AM T_AU : G.Subgraph) :
    steinerRobustCost G Q l u (amuSteinerTree G Q l u T_AM T_AU) ≤
      steinerRobustCost G Q l u T_AU :=
  by rw [steinerRobustCost_amuSteinerTree_eq_min]; exact min_le_right _ _

/-- **2-Approximation Guarantee for Algorithm Mean Upper (AMU)**: on a connected finite graph `G`
with `∀ e ∈ G.edgeSet, l e ≤ u e`, if `T_AM` is an AM solution, then for any candidate subgraph
`T_AU`, `amuSteinerTree G Q l u T_AM T_AU` achieves robust cost at most `2 * mmrStpOptVal G Q l u`.
-/
theorem amuSteinerTree_two_approx {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {l u : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, l e ≤ u e) {T_AM : G.Subgraph}
    (hAM : IsAMSolution G Q l u T_AM) (T_AU : G.Subgraph) :
    steinerRobustCost G Q l u (amuSteinerTree G Q l u T_AM T_AU) ≤ 2 * mmrStpOptVal G Q l u :=
  (steinerRobustCost_amuSteinerTree_le_left G Q l u T_AM T_AU).trans
    (hAM.robustCost_le_two_mul_opt hG hle)

/-- **Warm-start upper bound over optimal MMR-STP cost**: when `T_AM` and `T_AU` belong to
`steinerTrees G Q`, the optimal MMR-STP value `mmrStpOptVal G Q l u` is at most the robust cost of
the initial AMU solution `amuSteinerTree G Q l u T_AM T_AU`. -/
theorem mmrStpOptVal_le_amuSteinerTree {G : SimpleGraph V} {Q : Finset V}
    {l u : Sym2 V → ℝ} {T_AM T_AU : G.Subgraph} (hAM : T_AM ∈ steinerTrees G Q)
    (hAU : T_AU ∈ steinerTrees G Q) :
    mmrStpOptVal G Q l u ≤ steinerRobustCost G Q l u (amuSteinerTree G Q l u T_AM T_AU) :=
  mmrStpOptVal_le (amuSteinerTree_mem_steinerTrees hAM hAU)

end AlgorithmMeanUpper

/-! ### 4. Concrete `Fin 4` Non-Terminal Steiner-Tree Benchmark -/

section FinFourBenchmark

/-- Complete graph `K_4` on `Fin 4` used for the non-terminal Steiner-hub benchmark. -/
def steinerHubGraph : SimpleGraph (Fin 4) := ⊤

/-- Definitional equality for `steinerHubGraph`. -/
lemma steinerHubGraph_def : steinerHubGraph = (⊤ : SimpleGraph (Fin 4)) := by
  unfold steinerHubGraph; rfl

/-- `steinerHubGraph` is connected. -/
theorem steinerHubGraph_connected : steinerHubGraph.Connected := by
  rw [steinerHubGraph_def]; exact connected_top

/-- Proper terminal subset `Q = {0, 1, 2}` in `Fin 4`, leaving `3 : Fin 4` as a non-terminal
Steiner vertex. -/
def steinerHubTerminals : Finset (Fin 4) := {0, 1, 2}

/-- Definitional equality for `steinerHubTerminals`. -/
lemma steinerHubTerminals_def : steinerHubTerminals = ({0, 1, 2} : Finset (Fin 4)) := by
  unfold steinerHubTerminals; rfl

/-- Lower interval edge costs on `steinerHubGraph`: `1` on Steiner-hub edges
`s(0, 3), s(1, 3), s(2, 3)`, `5` on terminal-path edges `s(0, 1), s(1, 2)`, and `10` on `s(0, 2)`
(with `1` on diagonals). -/
def steinerHubLower (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 1
  else if e = s(0, 1) ∨ e = s(1, 2) then 5 else if e = s(0, 2) then 10 else 1

/-- Definitional equality for `steinerHubLower`. -/
lemma steinerHubLower_def (e : Sym2 (Fin 4)) : steinerHubLower e =
    if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 1
    else if e = s(0, 1) ∨ e = s(1, 2) then 5 else if e = s(0, 2) then 10 else 1 := by
  unfold steinerHubLower; rfl

/-- Evaluation formula for `steinerHubLower`. -/
@[grind =]
lemma steinerHubLower_apply (e : Sym2 (Fin 4)) : steinerHubLower e =
    if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 1
    else if e = s(0, 1) ∨ e = s(1, 2) then 5 else if e = s(0, 2) then 10 else 1 := by
  unfold steinerHubLower; rfl

/-- Upper interval edge costs on `steinerHubGraph`: `5` on Steiner-hub edges
`s(0, 3), s(1, 3), s(2, 3)`, `6` on terminal-path edges `s(0, 1), s(1, 2)`, and `10` on `s(0, 2)`
(with `1` on diagonals). -/
def steinerHubUpper (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 5
  else if e = s(0, 1) ∨ e = s(1, 2) then 6 else if e = s(0, 2) then 10 else 1

/-- Definitional equality for `steinerHubUpper`. -/
lemma steinerHubUpper_def (e : Sym2 (Fin 4)) : steinerHubUpper e =
    if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 5
    else if e = s(0, 1) ∨ e = s(1, 2) then 6 else if e = s(0, 2) then 10 else 1 := by
  unfold steinerHubUpper; rfl

/-- Evaluation formula for `steinerHubUpper`. -/
@[grind =]
lemma steinerHubUpper_apply (e : Sym2 (Fin 4)) : steinerHubUpper e =
    if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then 5
    else if e = s(0, 1) ∨ e = s(1, 2) then 6 else if e = s(0, 2) then 10 else 1 := by
  unfold steinerHubUpper; rfl

/-- All edge interval bounds on `steinerHubGraph` are positive integers satisfying
`0 < steinerHubLower e ∧ steinerHubLower e ≤ steinerHubUpper e`. -/
theorem steinerHubLower_pos_and_le_upper :
    ∀ e ∈ steinerHubGraph.edgeSet, 0 < steinerHubLower e ∧ steinerHubLower e ≤ steinerHubUpper e :=
  fun e _ ↦ by rw [steinerHubLower_apply, steinerHubUpper_apply]; split_ifs <;> constructor <;>
    norm_num

/-- Star Steiner tree on `steinerHubGraph` connecting terminals `{0, 1, 2}` through the
non-terminal Steiner hub `3 : Fin 4` via edges `{s(0, 3), s(1, 3), s(2, 3)}`. -/
def steinerHubStarTree : steinerHubGraph.Subgraph :=
  steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 0 3) ⊔
    steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 1 3) ⊔
    steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 2 3)

/-- Definitional equality for `steinerHubStarTree`. -/
lemma steinerHubStarTree_def :
    steinerHubStarTree =
      (steinerHubGraph.subgraphOfAdj
          (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 0 3) ⊔
        steinerHubGraph.subgraphOfAdj
          (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 1 3) ⊔
        steinerHubGraph.subgraphOfAdj
          (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 2 3)) := by
  unfold steinerHubStarTree; rfl

/-- Terminal-only path Steiner tree on `steinerHubGraph` connecting `{0, 1, 2}` via
edges `{s(0, 1), s(1, 2)}` without using the Steiner hub `3`. -/
def steinerHubPathTree : steinerHubGraph.Subgraph :=
  steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 0 1) ⊔
    steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 1 2)

/-- Definitional equality for `steinerHubPathTree`. -/
lemma steinerHubPathTree_def :
    steinerHubPathTree =
      (steinerHubGraph.subgraphOfAdj
          (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 0 1) ⊔
        steinerHubGraph.subgraphOfAdj
          (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 1 2)) := by
  unfold steinerHubPathTree; rfl

private lemma steinerHubStarTree_verts : steinerHubStarTree.verts = Set.univ := by
  ext v; simp only [steinerHubStarTree_def, Subgraph.verts_sup, subgraphOfAdj_verts,
    Set.mem_union, Set.mem_univ, iff_true]; fin_cases v <;> simp

private lemma steinerHubStarTree_edgeSet :
    steinerHubStarTree.edgeSet = {s(0, 3), s(1, 3), s(2, 3)} := by
  ext e; simp only [steinerHubStarTree_def, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto

private lemma steinerHubStarTree_edgeFinset :
    steinerHubStarTree.edgeFinset' = {s(0, 3), s(1, 3), s(2, 3)} := by
  ext e; rw [Subgraph.mem_edgeFinset', steinerHubStarTree_edgeSet]; simp

private lemma steinerHubPathTree_verts : steinerHubPathTree.verts = {0, 1, 2} := by
  ext v; simp only [steinerHubPathTree_def, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union]
  fin_cases v <;> simp

private lemma steinerHubPathTree_edgeSet : steinerHubPathTree.edgeSet = {s(0, 1), s(1, 2)} := by
  ext e; simp only [steinerHubPathTree_def, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]

private lemma steinerHubPathTree_edgeFinset :
    steinerHubPathTree.edgeFinset' = {s(0, 1), s(1, 2)} := by
  ext e; rw [Subgraph.mem_edgeFinset', steinerHubPathTree_edgeSet]; simp

private lemma steinerHub_coe_edgeSet_card (H : steinerHubGraph.Subgraph) :
    Nat.card H.coe.edgeSet = H.edgeFinset'.card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : H.verts → Fin 4)) := by
    intro e₁ e₂ h; induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ => simpa [Sym2.eq, Subtype.ext_iff] using h
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj, H.image_coe_edgeSet_coe,
    ← Subgraph.coe_edgeFinset', Set.ncard_coe_finset]

/-- `steinerHubStarTree` belongs to `steinerTrees steinerHubGraph steinerHubTerminals` and uses
the non-terminal hub `3`. -/
theorem steinerHubStarTree_mem_steinerTrees :
    steinerHubStarTree ∈ steinerTrees steinerHubGraph steinerHubTerminals := by
  rw [mem_steinerTrees_iff, isSteinerTree_iff]
  have h01 : (steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 0 3) ⊔
      steinerHubGraph.subgraphOfAdj
      (by rw [steinerHubGraph_def, top_adj]; decide : steinerHubGraph.Adj 1 3)).Connected :=
    Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected _).preconnected
      (Subgraph.subgraphOfAdj_connected _).preconnected ⟨3, by simp⟩
  have hconn : steinerHubStarTree.Connected := by
    rw [steinerHubStarTree_def]; exact Subgraph.connected_sup h01.preconnected
      (Subgraph.subgraphOfAdj_connected _).preconnected ⟨3, by simp⟩
  have hE : Nat.card steinerHubStarTree.coe.edgeSet = 3 :=
    by rw [steinerHub_coe_edgeSet_card, steinerHubStarTree_edgeFinset]; decide
  have hV : Nat.card steinerHubStarTree.verts = 4 :=
    by rw [steinerHubStarTree_verts, Nat.card_coe_set_eq, Set.ncard_univ]; simp
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hconn.coe, by omega⟩, ?_⟩
  simp [steinerHubStarTree_verts]

/-- `steinerHubPathTree` belongs to `steinerTrees steinerHubGraph steinerHubTerminals`. -/
theorem steinerHubPathTree_mem_steinerTrees :
    steinerHubPathTree ∈ steinerTrees steinerHubGraph steinerHubTerminals := by
  rw [mem_steinerTrees_iff, isSteinerTree_iff]
  have hconn : steinerHubPathTree.Connected := by
    rw [steinerHubPathTree_def]; exact Subgraph.connected_sup
      (Subgraph.subgraphOfAdj_connected _).preconnected
      (Subgraph.subgraphOfAdj_connected _).preconnected ⟨1, by simp⟩
  have hE : Nat.card steinerHubPathTree.coe.edgeSet = 2 :=
    by rw [steinerHub_coe_edgeSet_card, steinerHubPathTree_edgeFinset]; decide
  have hV : Nat.card steinerHubPathTree.verts = 3 := by
    rw [steinerHubPathTree_verts]
    have hc : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [hc, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hconn.coe, by omega⟩, ?_⟩
  rw [steinerHubPathTree_verts, steinerHubTerminals_def]; intro v hv; simpa using hv

private lemma steinerHub_steinerTree_cases {T : steinerHubGraph.Subgraph}
    (hT : T ∈ steinerTrees steinerHubGraph steinerHubTerminals) :
    (3 ∈ T.verts ∧ T.edgeFinset'.card = 3) ∨
      (3 ∉ T.verts ∧ T.edgeFinset'.card = 2 ∧
        ∀ e ∈ T.edgeFinset', e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 2)) := by
  rw [mem_steinerTrees_iff] at hT
  have h0 : (0 : Fin 4) ∈ T.verts := hT.subset_verts (by simp [steinerHubTerminals_def])
  have h1 : (1 : Fin 4) ∈ T.verts := hT.subset_verts (by simp [steinerHubTerminals_def])
  have h2 : (2 : Fin 4) ∈ T.verts := hT.subset_verts (by simp [steinerHubTerminals_def])
  by_cases h3 : (3 : Fin 4) ∈ T.verts
  · left; have hv : T.verts = Set.univ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hc := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc; exact ⟨h3, by omega⟩
  · right; have hv : T.verts = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hc := hT.card_edgeFinset'_add_one; rw [hv, Set.ncard_coe_finset] at hc
    have hc3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    rw [hc3] at hc; refine ⟨h3, by omega, fun e he ↦ ?_⟩
    have he_set : e ∈ T.edgeSet := Subgraph.mem_edgeFinset'.mp he
    have hne : ¬ e.IsDiag := steinerHubGraph.not_isDiag_of_mem_edgeSet (T.edgeSet_subset he_set)
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ T.verts := T.edge_vert he_set; have hb : b ∈ T.verts := T.edge_vert he_set.symm
    rw [hv] at ha hb; rw [Sym2.mk_isDiag_iff] at hne
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

private lemma steinerEdgeCost_ge_of_edge_lower {c : Sym2 (Fin 4) → ℝ} (b3 b2 : ℝ)
    (hge3 : ∀ e ∈ steinerHubGraph.edgeSet, b3 ≤ c e)
    (hge2 : b2 ≤ c s(0, 1) ∧ b2 ≤ c s(1, 2) ∧ b2 ≤ c s(0, 2))
    {T : steinerHubGraph.Subgraph} (hT : T ∈ steinerTrees steinerHubGraph steinerHubTerminals) :
    min (3 * b3) (2 * b2) ≤ steinerEdgeCost c T := by
  rcases steinerHub_steinerTree_cases hT with ⟨_, hc3⟩ | ⟨_, hc2, hEdges⟩
  · have hsum : ∑ _e ∈ T.edgeFinset', b3 ≤ steinerEdgeCost c T := by
      rw [steinerEdgeCost_apply]
      exact Finset.sum_le_sum fun e he ↦ hge3 e (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he))
    simp only [Finset.sum_const, hc3, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    exact (min_le_left _ _).trans hsum
  · have hsum : ∑ _e ∈ T.edgeFinset', b2 ≤ steinerEdgeCost c T := by
      rw [steinerEdgeCost_apply]; refine Finset.sum_le_sum fun e he ↦ ?_
      rcases hEdges e he with rfl | rfl | rfl <;>
        first | exact hge2.1 | exact hge2.2.1 | exact hge2.2.2
    simp only [Finset.sum_const, hc2, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    exact (min_le_right _ _).trans hsum

private lemma steinerHub_nonhub_edge_cases {e : Sym2 (Fin 4)}
    (he : e ∈ steinerHubGraph.edgeSet) (hnot : ¬ (e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3))) :
    (e = s(0, 1) ∨ e = s(1, 2)) ∨ e = s(0, 2) := by
  have hne : ¬ e.IsDiag := steinerHubGraph.not_isDiag_of_mem_edgeSet he
  induction e using Sym2.ind with | _ a b =>
  rw [Sym2.mk_isDiag_iff] at hne; fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

private lemma steinerHub_starTree_isAMSolution :
    IsAMSolution steinerHubGraph steinerHubTerminals steinerHubLower steinerHubUpper
      steinerHubStarTree := by
  have hStarCost : steinerEdgeCost (midpointSteinerScenario steinerHubLower steinerHubUpper)
      steinerHubStarTree = 9 := by
    rw [steinerEdgeCost_apply, steinerHubStarTree_edgeFinset]
    simp [midpointSteinerScenario_apply, steinerHubLower_apply, steinerHubUpper_apply]; norm_num
  have hMidGe3 : ∀ e ∈ steinerHubGraph.edgeSet,
      (3 : ℝ) ≤ midpointSteinerScenario steinerHubLower steinerHubUpper e := fun e he ↦ by
    rw [midpointSteinerScenario_apply, steinerHubLower_apply, steinerHubUpper_apply]
    split_ifs with h1 h2 h3 <;> [norm_num; norm_num; norm_num;
      exact absurd (steinerHub_nonhub_edge_cases he h1) (not_or.mpr ⟨h2, h3⟩)]
  have hMidTerm : (11 / 2 : ℝ) ≤ midpointSteinerScenario steinerHubLower steinerHubUpper s(0, 1) ∧
      (11 / 2 : ℝ) ≤ midpointSteinerScenario steinerHubLower steinerHubUpper s(1, 2) ∧
      (11 / 2 : ℝ) ≤ midpointSteinerScenario steinerHubLower steinerHubUpper s(0, 2) := by
    norm_num [midpointSteinerScenario_apply, steinerHubLower_apply, steinerHubUpper_apply]
  refine isAMSolution_iff.mpr ⟨steinerHubStarTree_mem_steinerTrees, isMinOn_iff.mpr fun T hT ↦ ?_⟩
  have hlb := steinerEdgeCost_ge_of_edge_lower 3 (11 / 2) hMidGe3 hMidTerm hT
  change steinerEdgeCost (midpointSteinerScenario steinerHubLower steinerHubUpper)
      steinerHubStarTree ≤
    steinerEdgeCost (midpointSteinerScenario steinerHubLower steinerHubUpper) T
  linarith [(by norm_num : min (3 * (3 : ℝ)) (2 * (11 / 2 : ℝ)) = 9)]

private lemma steinerHub_upper_ge_five {e : Sym2 (Fin 4)} (he : e ∈ steinerHubGraph.edgeSet) :
    (5 : ℝ) ≤ steinerHubUpper e := by
  have hne : ¬ e.IsDiag := steinerHubGraph.not_isDiag_of_mem_edgeSet he
  rw [steinerHubUpper_apply]; split_ifs <;> [norm_num; norm_num; norm_num; skip]
  exfalso; induction e using Sym2.ind with | _ a b =>
  rw [Sym2.mk_isDiag_iff] at hne; fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

private lemma steinerHub_pathTree_isAUSolution :
    IsAUSolution steinerHubGraph steinerHubTerminals steinerHubUpper steinerHubPathTree := by
  have hPathCost : steinerEdgeCost steinerHubUpper steinerHubPathTree = 12 := by
    rw [steinerEdgeCost_apply, steinerHubPathTree_edgeFinset, Finset.sum_pair (by decide)]
    norm_num [steinerHubUpper_apply]
  refine isAUSolution_iff.mpr ⟨steinerHubPathTree_mem_steinerTrees, isMinOn_iff.mpr fun T hT ↦ ?_⟩
  change steinerEdgeCost steinerHubUpper steinerHubPathTree ≤ steinerEdgeCost steinerHubUpper T
  have hlb := steinerEdgeCost_ge_of_edge_lower 5 6 (fun _ he ↦ steinerHub_upper_ge_five he)
    ⟨by norm_num [steinerHubUpper_apply], by norm_num [steinerHubUpper_apply],
      by norm_num [steinerHubUpper_apply]⟩ hT
  linarith [(by norm_num : min (3 * (5 : ℝ)) (2 * (6 : ℝ)) = 12)]

private lemma steinerHub_star_worstCase_of_notMem {T : steinerHubGraph.Subgraph}
    (hn3 : 3 ∉ T.verts) :
    steinerEdgeCost (worstCaseSteinerScenario steinerHubLower steinerHubUpper T)
      steinerHubStarTree = 3 := by
  have hHubDisj : ∀ a : Fin 4, s(a, 3) ∉ T.edgeSet := fun a hm ↦ hn3 (T.edge_vert hm.symm)
  rw [steinerEdgeCost_apply, steinerHubStarTree_edgeFinset, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    worstCaseSteinerScenario_of_notMem_edgeSet (hHubDisj 0),
    worstCaseSteinerScenario_of_notMem_edgeSet (hHubDisj 1),
    worstCaseSteinerScenario_of_notMem_edgeSet (hHubDisj 2)]; norm_num [steinerHubLower_apply]

private lemma steinerHub_hub_worstCase_le_five {T : steinerHubGraph.Subgraph} {e : Sym2 (Fin 4)}
    (he : e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3)) :
    worstCaseSteinerScenario steinerHubLower steinerHubUpper T e ≤ 5 := by
  by_cases heT : e ∈ T.edgeSet
  · rw [worstCaseSteinerScenario_of_mem_edgeSet heT, steinerHubUpper_apply]; simp [he]
  · rw [worstCaseSteinerScenario_of_notMem_edgeSet heT, steinerHubLower_apply]
    simp only [he, ↓reduceIte]; norm_num

private lemma steinerHub_robustCost_starTree :
    steinerRobustCost steinerHubGraph steinerHubTerminals steinerHubLower steinerHubUpper
      steinerHubStarTree = 5 := by
  let cStar := worstCaseSteinerScenario steinerHubLower steinerHubUpper steinerHubStarTree
  have hUStar : steinerEdgeCost steinerHubUpper steinerHubStarTree = 15 := by
    rw [steinerEdgeCost_apply, steinerHubStarTree_edgeFinset]; simp [steinerHubUpper_apply]
    norm_num
  have hcStar_ge5 : ∀ e ∈ steinerHubGraph.edgeSet, (5 : ℝ) ≤ cStar e := fun e he ↦ by
    dsimp [cStar]; by_cases heS : e ∈ steinerHubStarTree.edgeSet
    · rw [worstCaseSteinerScenario_of_mem_edgeSet heS]; exact steinerHub_upper_ge_five he
    · rw [worstCaseSteinerScenario_of_notMem_edgeSet heS, steinerHubLower_apply]
      have hnot : ¬ (e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3)) := by
        rwa [steinerHubStarTree_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at heS
      rcases steinerHub_nonhub_edge_cases he hnot with h12 | h02
      · simp [hnot, h12]
      · simp [h02]; norm_num
  have hPathCStar : steinerEdgeCost cStar steinerHubPathTree = 10 := by
    rw [steinerEdgeCost_apply, steinerHubPathTree_edgeFinset, Finset.sum_pair (by decide)]
    dsimp [cStar]; rw [worstCaseSteinerScenario_of_notMem_edgeSet (by
      rw [steinerHubStarTree_edgeSet]; decide), worstCaseSteinerScenario_of_notMem_edgeSet (by
      rw [steinerHubStarTree_edgeSet]; decide)]; norm_num [steinerHubLower_apply]
  have hOptStar : optDetSteinerCost steinerHubGraph steinerHubTerminals cStar = 10 := by
    refine le_antisymm (hPathCStar ▸ optDetSteinerCost_le steinerHubPathTree_mem_steinerTrees)
      (le_optDetSteinerCost steinerHubGraph_connected fun T hT ↦ ?_)
    have hlb := steinerEdgeCost_ge_of_edge_lower 5 5 hcStar_ge5 ⟨hcStar_ge5 _ (by
      rw [steinerHubGraph_def]; decide), hcStar_ge5 _ (by rw [steinerHubGraph_def]; decide),
      hcStar_ge5 _ (by rw [steinerHubGraph_def]; decide)⟩ hT
    linarith [(by norm_num : min (3 * (5 : ℝ)) (2 * (5 : ℝ)) = 10)]
  rw [steinerRobustCost_eq_sub, hUStar, hOptStar]; norm_num

private lemma steinerHub_robustCost_pathTree :
    steinerRobustCost steinerHubGraph steinerHubTerminals steinerHubLower steinerHubUpper
      steinerHubPathTree = 9 := by
  let cPath := worstCaseSteinerScenario steinerHubLower steinerHubUpper steinerHubPathTree
  have hUPath : steinerEdgeCost steinerHubUpper steinerHubPathTree = 12 := by
    rw [steinerEdgeCost_apply, steinerHubPathTree_edgeFinset, Finset.sum_pair (by decide)]
    norm_num [steinerHubUpper_apply]
  have hcPath_ge1 : ∀ e ∈ steinerHubGraph.edgeSet, (1 : ℝ) ≤ cPath e := fun e _ ↦ by
    dsimp [cPath]; by_cases heP : e ∈ steinerHubPathTree.edgeSet
    · rw [worstCaseSteinerScenario_of_mem_edgeSet heP, steinerHubUpper_apply]
      split_ifs <;> norm_num
    · rw [worstCaseSteinerScenario_of_notMem_edgeSet heP, steinerHubLower_apply]
      split_ifs <;> norm_num
  have hStarCPath : steinerEdgeCost cPath steinerHubStarTree = 3 :=
    steinerHub_star_worstCase_of_notMem (by rw [steinerHubPathTree_verts]; decide)
  have hcPath_term : (6 : ℝ) ≤ cPath s(0, 1) ∧ (6 : ℝ) ≤ cPath s(1, 2) ∧
      (6 : ℝ) ≤ cPath s(0, 2) := by
    dsimp [cPath]; rw [worstCaseSteinerScenario_of_mem_edgeSet (by
        rw [steinerHubPathTree_edgeSet]; simp), worstCaseSteinerScenario_of_mem_edgeSet (by
        rw [steinerHubPathTree_edgeSet]; simp), worstCaseSteinerScenario_of_notMem_edgeSet (by
        rw [steinerHubPathTree_edgeSet]; decide)]
    norm_num [steinerHubUpper_apply, steinerHubLower_apply]
  have hOptPath : optDetSteinerCost steinerHubGraph steinerHubTerminals cPath = 3 := by
    refine le_antisymm (hStarCPath ▸ optDetSteinerCost_le steinerHubStarTree_mem_steinerTrees)
      (le_optDetSteinerCost steinerHubGraph_connected fun T hT ↦ ?_)
    have hlb := steinerEdgeCost_ge_of_edge_lower 1 6 hcPath_ge1 hcPath_term hT
    linarith [(by norm_num : min (3 * (1 : ℝ)) (2 * (6 : ℝ)) = 3)]
  rw [steinerRobustCost_eq_sub, hUPath, hOptPath]; norm_num

private lemma steinerHub_robustCost_lower_bound {T : steinerHubGraph.Subgraph}
    (hT : T ∈ steinerTrees steinerHubGraph steinerHubTerminals) :
    (5 : ℝ) ≤ steinerRobustCost steinerHubGraph steinerHubTerminals steinerHubLower
      steinerHubUpper T := by
  let cT := worstCaseSteinerScenario steinerHubLower steinerHubUpper T
  rcases steinerHub_steinerTree_cases hT with ⟨_, hc3⟩ | ⟨hn3, hc2, hEdges⟩
  · by_cases hEqStar : T.edgeFinset' = {s(0, 3), s(1, 3), s(2, 3)}
    · have hTeq : T = steinerHubStarTree := injOn_edgeFinset'_steinerTrees
        ⟨0, by simp [steinerHubTerminals_def]⟩ hT steinerHubStarTree_mem_steinerTrees
        (hEqStar.trans steinerHubStarTree_edgeFinset.symm)
      rw [hTeq, steinerHub_robustCost_starTree]
    · have hCardHub : ({s(0, 3), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
      obtain ⟨eMiss, heMissHub, heMissNotT⟩ := Finset.not_subset.mp fun h ↦
        hEqStar (Finset.eq_of_subset_of_card_le h (by omega)).symm
      obtain ⟨eOut, heOutT, heOutNotHub⟩ := Finset.not_subset.mp fun h ↦
        hEqStar (Finset.eq_of_subset_of_card_le h (by omega))
      have huOut6 : (6 : ℝ) ≤ steinerHubUpper eOut := by
        have hnot : ¬ (eOut = s(0, 3) ∨ eOut = s(1, 3) ∨ eOut = s(2, 3)) := by
          simpa using heOutNotHub
        rw [steinerHubUpper_apply]
        rcases steinerHub_nonhub_edge_cases (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp heOutT))
          hnot with h12 | h02 <;> [simp [hnot, h12]; (simp [h02]; norm_num)]
      have hUT16 : (16 : ℝ) ≤ steinerEdgeCost steinerHubUpper T := by
        rw [steinerEdgeCost_apply, ← Finset.insert_erase heOutT,
          Finset.sum_insert (Finset.notMem_erase eOut T.edgeFinset')]
        have hcE : (T.edgeFinset'.erase eOut).card = 2 := by
          rw [Finset.card_erase_of_mem heOutT, hc3]
        have hs := Finset.sum_le_sum (s := T.edgeFinset'.erase eOut) (f := fun _ ↦ (5 : ℝ))
          (g := steinerHubUpper) fun e he ↦ steinerHub_upper_ge_five
            (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp (Finset.mem_of_mem_erase he)))
        simp only [Finset.sum_const, hcE, nsmul_eq_mul, Nat.cast_ofNat] at hs; linarith
      have hStar11 : steinerEdgeCost cT steinerHubStarTree ≤ 11 := by
        rw [steinerEdgeCost_apply, steinerHubStarTree_edgeFinset, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have hm : cT eMiss = 1 := by
          dsimp [cT]; rw [worstCaseSteinerScenario_of_notMem_edgeSet
            (fun h ↦ heMissNotT (Subgraph.mem_edgeFinset'.mpr h)), steinerHubLower_apply]
          simp only [Finset.mem_insert, Finset.mem_singleton] at heMissHub; simp [heMissHub]
        simp only [Finset.mem_insert, Finset.mem_singleton] at heMissHub
        rcases heMissHub with rfl | rfl | rfl <;> change _ + (_ + _) ≤ 11 <;>
          linarith [steinerHub_hub_worstCase_le_five (T := T) (Or.inl rfl),
            steinerHub_hub_worstCase_le_five (T := T) (Or.inr (Or.inl rfl)),
            steinerHub_hub_worstCase_le_five (T := T) (Or.inr (Or.inr rfl))]
      rw [steinerRobustCost_eq_sub]
      linarith [(optDetSteinerCost_le steinerHubStarTree_mem_steinerTrees).trans hStar11]
  · have hStar3 := steinerHub_star_worstCase_of_notMem hn3
    have hUT12 : (12 : ℝ) ≤ steinerEdgeCost steinerHubUpper T := by
      have hs := Finset.sum_le_sum (s := T.edgeFinset') (f := fun _ ↦ (6 : ℝ))
        (g := steinerHubUpper) fun e he ↦ by
          rcases hEdges e he with rfl | rfl | rfl <;> norm_num [steinerHubUpper_apply]
      simp only [Finset.sum_const, hc2, nsmul_eq_mul, Nat.cast_ofNat] at hs
      rw [steinerEdgeCost_apply]; linarith
    rw [steinerRobustCost_eq_sub]
    linarith [(optDetSteinerCost_le steinerHubStarTree_mem_steinerTrees).trans (le_of_eq hStar3)]

/-- **Intended-Domain `Fin 4` Non-Vacuity Benchmark**: on `steinerHubGraph` (`K_4`) with proper
terminal set `steinerHubTerminals = {0, 1, 2}` (so `3 ∉ steinerHubTerminals` is a genuine
non-terminal Steiner node) and positive integer interval costs `[steinerHubLower, steinerHubUpper]`,
all standing hypotheses and heuristic guarantees hold jointly:
- `steinerHubStarTree` (using Steiner node `3`) is an AM solution with robust cost `5`,
- `steinerHubPathTree` (using only terminals) is an AU solution with robust cost `9`,
- `amuSteinerTree` selects `steinerHubStarTree`, belongs to `steinerTrees`, attains the exact
  optimal MMR-STP value `mmrStpOptVal = 5 > 0`, strictly improves upon AU (`5 < 9`), and satisfies
  both the warm-start lower bound and the `2`-approximation upper bound. -/
theorem steinerHubBenchmark :
    let G := steinerHubGraph; let Q := steinerHubTerminals
    let l := steinerHubLower; let u := steinerHubUpper
    let T_AM := steinerHubStarTree; let T_AU := steinerHubPathTree
    let T_AMU := amuSteinerTree G Q l u T_AM T_AU
    G.Connected ∧ (0 : Fin 4) ∈ Q ∧ (3 : Fin 4) ∉ Q ∧ (3 : Fin 4) ∈ T_AM.verts ∧
    (∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e) ∧ IsAMSolution G Q l u T_AM ∧
    IsAUSolution G Q u T_AU ∧ T_AMU ∈ steinerTrees G Q ∧ T_AMU = T_AM ∧
    steinerRobustCost G Q l u T_AM = 5 ∧ steinerRobustCost G Q l u T_AU = 9 ∧
    steinerRobustCost G Q l u T_AMU = 5 ∧ mmrStpOptVal G Q l u = 5 ∧
    IsMMRSTPOptimal G Q l u T_AMU ∧
    steinerRobustCost G Q l u T_AMU < steinerRobustCost G Q l u T_AU ∧
    mmrStpOptVal G Q l u ≤ steinerRobustCost G Q l u T_AMU ∧
    steinerRobustCost G Q l u T_AMU ≤ 2 * mmrStpOptVal G Q l u := by
  intro G Q l u T_AM T_AU T_AMU
  have hAM : IsAMSolution G Q l u T_AM := steinerHub_starTree_isAMSolution
  have hAU : IsAUSolution G Q u T_AU := steinerHub_pathTree_isAUSolution
  have hRobAM : steinerRobustCost G Q l u T_AM = 5 := steinerHub_robustCost_starTree
  have hRobAU : steinerRobustCost G Q l u T_AU = 9 := steinerHub_robustCost_pathTree
  have hAMU_eq : T_AMU = T_AM := by
    classical
    dsimp [T_AMU]; rw [amuSteinerTree_def]
    split_ifs with hle <;> [rfl; exact absurd hle (by linarith)]
  have hRobAMU : steinerRobustCost G Q l u T_AMU = 5 := by rw [hAMU_eq, hRobAM]
  have hOptVal : mmrStpOptVal G Q l u = 5 := le_antisymm (hRobAM ▸ mmrStpOptVal_le
    hAM.mem_steinerTrees) (le_mmrStpOptVal steinerHubGraph_connected fun _ hT ↦
      steinerHub_robustCost_lower_bound hT)
  have hAMU_mem : T_AMU ∈ steinerTrees G Q :=
    amuSteinerTree_mem_steinerTrees hAM.mem_steinerTrees hAU.mem_steinerTrees
  have hOptAMU : IsMMRSTPOptimal G Q l u T_AMU := by
    refine isMMRSTPOptimal_iff.mpr ⟨hAMU_mem, isMinOn_iff.mpr fun T hT ↦ ?_⟩
    change steinerRobustCost G Q l u T_AMU ≤ steinerRobustCost G Q l u T
    rw [hRobAMU]; exact steinerHub_robustCost_lower_bound hT
  have hle : ∀ e ∈ G.edgeSet, l e ≤ u e := fun e he ↦ (steinerHubLower_pos_and_le_upper e he).2
  exact ⟨steinerHubGraph_connected, by decide, by decide, by rw [steinerHubStarTree_verts]; trivial,
    steinerHubLower_pos_and_le_upper, hAM, hAU, hAMU_mem, hAMU_eq, hRobAM, hRobAU, hRobAMU,
    hOptVal, hOptAMU, by linarith, mmrStpOptVal_le_amuSteinerTree hAM.mem_steinerTrees
      hAU.mem_steinerTrees, amuSteinerTree_two_approx steinerHubGraph_connected hle hAM T_AU⟩

end FinFourBenchmark

end Papers.arxiv_2101_03347

end
