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
import Mathlib.Tactic.Ring

/-!
# Benders-Like Decomposition for the Min-Max Regret Steiner Tree Problem

Formalization of the Benders-like cutting-plane decomposition for the Min-Max Regret Steiner Tree
Problem with Interval Costs (MMR-STP) on a finite simple graph `G : SimpleGraph V` with terminal
set `Q : Finset V` and real edge-cost intervals `[l e, u e]` for `e ∈ G.edgeSet`.

1. **Tree-indexed and multi-commodity flow relaxed master problems**:
   - `Papers.arxiv_2101_03347.mmrBendersMasterFeasible`,
     `Papers.arxiv_2101_03347.mmrBendersMasterObj`, and
     `Papers.arxiv_2101_03347.mmrBendersMasterLB`, bridged directly to
     `Optimization.regretMasterFeasible`, `Optimization.regretMasterObj`, and
     `Optimization.regretMasterLowerBound` on `steinerEdgeSets G Q`
     (`Papers.arxiv_2101_03347.mmrBendersMasterFeasible_iff_regretMasterFeasible`,
     `Papers.arxiv_2101_03347.mmrBendersMasterFeasible_iff_regretMasterFeasible_and_verts`,
     `Papers.arxiv_2101_03347.mmrBendersMasterObj_eq_regretMasterObj`,
     `Papers.arxiv_2101_03347.mmrBendersMasterLB_eq_regretMasterLowerBound`).
   - `Papers.arxiv_2101_03347.mmrFlowMasterFeasible` and
     `Papers.arxiv_2101_03347.mmrFlowMasterObj` over undirected multi-commodity Steiner flows
     `(x, y, θ)` (`SimpleGraph.IsUndirectedSteinerFlow`), together with the exact lower-bound
     equivalence `Papers.arxiv_2101_03347.sInf_mmrFlowMaster_eq_mmrBendersMasterLB` proving that
     relaxing the tree domain to multi-commodity flows under `0 ≤ l e ≤ u e` on `G.edgeSet` yields
     the identical master lower bound.
2. **Unboundedness at `Γ = ∅`, boundedness for nonempty cut pools, and lower-bound monotonicity**:
   - `Papers.arxiv_2101_03347.not_bddBelow_mmrBendersMaster_empty` explaining why the initial
     cut pool `Γ¹` must be nonempty, and
     `Papers.arxiv_2101_03347.bddBelow_mmrBendersMaster_of_nonempty` proving boundedness whenever
     `Γ` is nonempty.
   - Lower-bound validity (`Papers.arxiv_2101_03347.mmrBendersMasterLB_le_optVal`,
     `Papers.arxiv_2101_03347.isMinOn_mmrBendersMaster_le_optVal`), cut-pool monotonicity
     (`Papers.arxiv_2101_03347.mmrBendersMasterLB_mono`), tight-cut exactness
     (`Papers.arxiv_2101_03347.mmrBenders_exact_of_tight_cut`), and full-pool exactness
     (`Papers.arxiv_2101_03347.mmrBendersMasterLB_full_eq_optVal`).
3. **Subproblem separation and incumbent upper-bound sequence**:
   - `Papers.arxiv_2101_03347.mmrBendersUBSequence` defined recursively via
     `Optimization.bendersUpperBoundUpdate`, with closed-form `Finset.inf'` representation
     (`Papers.arxiv_2101_03347.mmrBendersUBSequence_eq_min`), upper-bound validity
     (`Papers.arxiv_2101_03347.optVal_le_mmrBendersUBSequence`), pointwise bounds
     (`Papers.arxiv_2101_03347.mmrBendersUBSequence_le`), antitonicity
     (`Papers.arxiv_2101_03347.mmrBendersUBSequence_antitone`), and incumbent index attainment
     (`Papers.arxiv_2101_03347.exists_index_le_eq_mmrBendersUBSequence`).
4. **Finite termination, exact optimality, and heuristic warm-start preservation**:
   - `Papers.arxiv_2101_03347.mmrBenders_finite_termination`: bridged directly to
     `Optimization.regretBenders_finite_termination_of_master` via edge-set injectivity on
     `steinerTrees G Q` when `Q` is nonempty; under a connected graph `G` and nonempty initial cut
     pool `Γ₀ ⊆ steinerTrees G Q`, the Benders loop brackets `mmrStpOptVal G Q l u` at every step,
     never repeats a separated subproblem tree `Y h` across iterations with `lb h < ub h`,
     terminates within `(steinerTrees G Q).ncard` iterations with
     `lb T = mmrStpOptVal G Q l u = ub T`, and certifies `IsMMRSTPOptimal G Q l u (X k)` for the
     incumbent `X k` (`k ≤ T`) attaining `ub T`.
   - `Papers.arxiv_2101_03347.mmrBenders_warmStart_le`: when `X 0` has robust cost `≤ R` or some
     initial cut `T₀ ∈ Γ 0` has robust cost `≤ R` with `steinerRobustCost G Q l u (X 0) ≤ Z(T₀)`
     (such as warm-starting with `AMU`), every subsequent upper bound and the returned optimal
     Steiner tree have robust cost at most `R`.

## Main declarations

- **Tree-indexed and flow-indexed master formulations**:
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible`,
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible_def`,
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible_iff`,
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible_iff_regretMasterFeasible`,
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible_iff_regretMasterFeasible_and_verts`,
  `Papers.arxiv_2101_03347.mmrBendersMasterObj`,
  `Papers.arxiv_2101_03347.mmrBendersMasterObj_def`,
  `Papers.arxiv_2101_03347.mmrBendersMasterObj_apply`,
  `Papers.arxiv_2101_03347.mmrBendersMasterObj_eq_regretMasterObj`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_def`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_apply`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_eq_regretMasterLowerBound`,
  `Papers.arxiv_2101_03347.mmrFlowMasterFeasible`,
  `Papers.arxiv_2101_03347.mmrFlowMasterFeasible_def`,
  `Papers.arxiv_2101_03347.mmrFlowMasterFeasible_iff`,
  `Papers.arxiv_2101_03347.mmrFlowMasterObj`,
  `Papers.arxiv_2101_03347.mmrFlowMasterObj_def`,
  `Papers.arxiv_2101_03347.mmrFlowMasterObj_apply`,
  `Papers.arxiv_2101_03347.sInf_mmrFlowMaster_eq_mmrBendersMasterLB`.
- **Master boundedness, lower bounds, and monotonicity**:
  `Papers.arxiv_2101_03347.not_bddBelow_mmrBendersMaster_empty`,
  `Papers.arxiv_2101_03347.bddBelow_mmrBendersMaster_of_nonempty`,
  `Papers.arxiv_2101_03347.isMinOn_mmrBendersMaster_le_robustCost`,
  `Papers.arxiv_2101_03347.isMinOn_mmrBendersMaster_le_optVal`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_le_robustCost`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_le_optVal`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_mono`,
  `Papers.arxiv_2101_03347.mmrBenders_exact_of_tight_cut`,
  `Papers.arxiv_2101_03347.mmrBendersMasterLB_full_eq_optVal`.
- **Incumbent upper-bound sequence**: `Papers.arxiv_2101_03347.mmrBendersUBSequence`,
  `Papers.arxiv_2101_03347.mmrBendersUBSequence_zero`,
  `Papers.arxiv_2101_03347.mmrBendersUBSequence_succ`,
  `Papers.arxiv_2101_03347.mmrBendersUBSequence_eq_min`,
  `Papers.arxiv_2101_03347.mmrBendersUBSequence_le`,
  `Papers.arxiv_2101_03347.mmrBendersUBSequence_antitone`,
  `Papers.arxiv_2101_03347.exists_index_le_eq_mmrBendersUBSequence`,
  `Papers.arxiv_2101_03347.optVal_le_mmrBendersUBSequence`.
- **Finite termination and warm-start guarantee**:
  `Papers.arxiv_2101_03347.mmrBenders_finite_termination`,
  `Papers.arxiv_2101_03347.mmrBenders_warmStart_le`.

## Source correspondence

Corresponds to Section 3 (``, Equations `\eqref{eq:MMR-STPObjective}`–
`\eqref{eq:MMR-STPThetaDomain}`), Section 4 (``), and Section 6
(``, warm-start remark on `AMU`) of
`main.tex` (`arXiv:2101.03347`):
- Linearized MMR-STP master objective `\eqref{eq:MMR-STPObjective}` and relaxed cut constraints
  `\eqref{eq:MMR-STPRobustCost}` over `\Gamma^h`:
  `Papers.arxiv_2101_03347.mmrBendersMasterFeasible`,
  `Papers.arxiv_2101_03347.mmrBendersMasterObj`, `Papers.arxiv_2101_03347.mmrBendersMasterLB`,
  `Papers.arxiv_2101_03347.mmrFlowMasterFeasible`, `Papers.arxiv_2101_03347.mmrFlowMasterObj`,
  `Papers.arxiv_2101_03347.sInf_mmrFlowMaster_eq_mmrBendersMasterLB`.
- Unboundedness of an uninitialized master (`\Gamma = \emptyset`) and initialization with a
  nonempty heuristic pool `\Gamma^1`:
  `Papers.arxiv_2101_03347.not_bddBelow_mmrBendersMaster_empty`,
  `Papers.arxiv_2101_03347.bddBelow_mmrBendersMaster_of_nonempty`.
- STP subproblem separation in `s(X^h)`, incumbent upper-bound tracking, stopping criterion, and
  finite exact convergence: `Papers.arxiv_2101_03347.mmrBendersUBSequence`,
  `Papers.arxiv_2101_03347.mmrBenders_finite_termination`,
  `Papers.arxiv_2101_03347.mmrBenders_warmStart_le`.

## Formalization notes

Section 3 (`\eqref{eq:MMR-STPRobustCost}`) and Section 4 (``) of
`arXiv:2101.03347` use two notational conventions relative to Section 1:
1. **Cut-pool symbol `\Gamma` vs `\Phi`**: Section 1 defines `\Gamma` as the set of edge-cost
   scenarios and `\Phi` as the set of Steiner trees, whereas constraint
   `\eqref{eq:MMR-STPRobustCost}` (`\forall z \in \Gamma`) and Section 4 (`\Gamma^h \subseteq
   \Gamma`, `Y^h \in \Gamma`) reuse `\Gamma` for the family of Steiner trees indexing Benders cuts.
   Here `Γ : Set G.Subgraph` denotes a subset of `steinerTrees G Q`, matching Section 4's
   cut-pool notation while keeping `scenarioSet G l u` distinct.
2. **Incumbent index in stopping test**: At the end of Section 4, the continuation test is
   written `z^h < \min_{l \in \{1, \dots, h\}} \rho^{s(X^h)}(X^h)` with superscript/argument `h`
   and symbol `\rho` for the robust cost `Z`.
   `Papers.arxiv_2101_03347.mmrBendersUBSequence` and
   `Papers.arxiv_2101_03347.mmrBenders_finite_termination` formalize the intended incumbent
   minimum `\min_{0 \le k \le h} Z(X^k)`.
-/

public section

namespace Papers.arxiv_2101_03347

open SimpleGraph

/-! ### 1. Master problem (tree-indexed and flow-indexed formulations) -/

section MasterFormulations

variable {V : Type*} [Fintype V]

/-- Feasibility of `(T, θ)` in the tree-indexed MMR-STP Benders relaxed master problem with cut
pool `Γ : Set G.Subgraph`: `T` is a Steiner tree for `Q` in `G` and `θ` underestimates
`steinerEdgeCost (worstCaseSteinerScenario l u T) Z` for every `Z ∈ Γ`. -/
def mmrBendersMasterFeasible (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) (T : G.Subgraph) (θ : ℝ) : Prop :=
  T ∈ steinerTrees G Q ∧
    ∀ Z ∈ Γ, θ ≤ steinerEdgeCost (worstCaseSteinerScenario l u T) Z

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrBendersMasterFeasible`. -/
lemma mmrBendersMasterFeasible_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) (T : G.Subgraph) (θ : ℝ) :
    mmrBendersMasterFeasible G Q l u Γ T θ =
      (T ∈ steinerTrees G Q ∧
        ∀ Z ∈ Γ, θ ≤ steinerEdgeCost (worstCaseSteinerScenario l u T) Z) := by
  unfold mmrBendersMasterFeasible; rfl

@[simp, grind =]
lemma mmrBendersMasterFeasible_iff {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {Γ : Set G.Subgraph} {T : G.Subgraph} {θ : ℝ} :
    mmrBendersMasterFeasible G Q l u Γ T θ ↔
      T ∈ steinerTrees G Q ∧
        ∀ Z ∈ Γ, θ ≤ steinerEdgeCost (worstCaseSteinerScenario l u T) Z := Iff.rfl

/-- Exact bridge between `Papers.arxiv_2101_03347.mmrBendersMasterFeasible` and
`Optimization.regretMasterFeasible` on `steinerEdgeSets G Q` for any Steiner tree
`T ∈ steinerTrees G Q`. -/
theorem mmrBendersMasterFeasible_iff_regretMasterFeasible [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} {T : G.Subgraph}
    (hT : T ∈ steinerTrees G Q) {θ : ℝ} :
    mmrBendersMasterFeasible G Q l u Γ T θ ↔
      Optimization.regretMasterFeasible l u (steinerEdgeSets G Q)
        (Subgraph.edgeFinset' '' Γ) T.edgeFinset' θ := by
  rw [mmrBendersMasterFeasible_iff, Optimization.regretMasterFeasible_iff]
  refine ⟨fun ⟨_, hCuts⟩ ↦ ⟨edgeFinset'_mem_steinerEdgeSets hT, ?_⟩, fun ⟨_, hCuts⟩ ↦ ⟨hT, ?_⟩⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    rw [← worstCaseSteinerScenario_def, detSolutionCost_edgeFinset']
    exact hCuts Z hZ
  · intro Z hZ
    have h := hCuts Z.edgeFinset' ⟨Z, hZ, rfl⟩
    rwa [← worstCaseSteinerScenario_def, detSolutionCost_edgeFinset'] at h

/-- Full subgraph-level characterization of `Papers.arxiv_2101_03347.mmrBendersMasterFeasible` via
`Optimization.regretMasterFeasible` on `steinerEdgeSets G Q` when `Q` is nonempty: an arbitrary
subgraph `T : G.Subgraph` and scalar `θ` are master-feasible if and only if `(T.edgeFinset', θ)`
satisfies `Optimization.regretMasterFeasible` and `T` has no isolated non-root vertices
(`∀ r ∈ Q, T.verts = insert r {v | ∃ e ∈ T.edgeSet, v ∈ e}`). -/
theorem mmrBendersMasterFeasible_iff_regretMasterFeasible_and_verts [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} (hQ : Q.Nonempty) {l u : Sym2 V → ℝ}
    {Γ : Set G.Subgraph} {T : G.Subgraph} {θ : ℝ} :
    mmrBendersMasterFeasible G Q l u Γ T θ ↔
      Optimization.regretMasterFeasible l u (steinerEdgeSets G Q)
        (Subgraph.edgeFinset' '' Γ) T.edgeFinset' θ ∧
        ∀ r ∈ Q, T.verts = insert r {v | ∃ e ∈ T.edgeSet, v ∈ e} := by
  refine ⟨fun hFeas ↦ ⟨(mmrBendersMasterFeasible_iff_regretMasterFeasible hFeas.1).mp hFeas,
    fun r hr ↦ (mem_steinerTrees_iff.mp hFeas.1).verts_eq_of_mem hr⟩, ?_⟩
  rintro ⟨hFeasR, hVerts⟩
  obtain ⟨r, hr⟩ := hQ
  obtain ⟨hMem, _⟩ := Optimization.regretMasterFeasible_iff.mp hFeasR
  obtain ⟨T', hT', hEdgeEq⟩ := mem_steinerEdgeSets_iff.mp hMem
  have hEdgeSet : T'.edgeSet = T.edgeSet := by
    rw [← Subgraph.coe_edgeFinset', ← Subgraph.coe_edgeFinset', hEdgeEq]
  have hTT' : T' = T := by
    ext v w
    · rw [(mem_steinerTrees_iff.mp hT').verts_eq_of_mem hr, hVerts r hr, hEdgeSet]
    · rw [← Subgraph.mem_edgeSet (G' := T'), ← Subgraph.mem_edgeSet (G' := T), hEdgeSet]
  subst hTT'
  exact (mmrBendersMasterFeasible_iff_regretMasterFeasible hT').mpr hFeasR

/-- Tree-indexed Benders master objective `steinerEdgeCost u T - θ`. -/
noncomputable def mmrBendersMasterObj {G : SimpleGraph V} (u : Sym2 V → ℝ) (T : G.Subgraph)
    (θ : ℝ) : ℝ :=
  steinerEdgeCost u T - θ

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrBendersMasterObj`. -/
lemma mmrBendersMasterObj_def {G : SimpleGraph V} (u : Sym2 V → ℝ) (T : G.Subgraph) (θ : ℝ) :
    mmrBendersMasterObj u T θ = steinerEdgeCost u T - θ := by
  unfold mmrBendersMasterObj; rfl

@[simp, grind =]
lemma mmrBendersMasterObj_apply {G : SimpleGraph V} (u : Sym2 V → ℝ) (T : G.Subgraph) (θ : ℝ) :
    mmrBendersMasterObj u T θ = steinerEdgeCost u T - θ := by
  unfold mmrBendersMasterObj; rfl

/-- Exact bridge between `Papers.arxiv_2101_03347.mmrBendersMasterObj` and
`Optimization.regretMasterObj`. -/
theorem mmrBendersMasterObj_eq_regretMasterObj {G : SimpleGraph V} (u : Sym2 V → ℝ)
    (T : G.Subgraph) (θ : ℝ) :
    mmrBendersMasterObj u T θ = Optimization.regretMasterObj u T.edgeFinset' θ := by
  rw [mmrBendersMasterObj_apply, Optimization.regretMasterObj_apply, detSolutionCost_edgeFinset']

/-- Optimal objective value (lower bound) of the tree-indexed MMR-STP Benders relaxed master
problem with cut pool `Γ`. -/
noncomputable def mmrBendersMasterLB (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) : ℝ :=
  sInf {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧ v = mmrBendersMasterObj u T θ}

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrBendersMasterLB`. -/
lemma mmrBendersMasterLB_def (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) :
    mmrBendersMasterLB G Q l u Γ =
      sInf {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧ v = mmrBendersMasterObj u T θ} := by
  unfold mmrBendersMasterLB; rfl

@[simp, grind =]
lemma mmrBendersMasterLB_apply (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) :
    mmrBendersMasterLB G Q l u Γ =
      sInf {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧ v = mmrBendersMasterObj u T θ} := by
  unfold mmrBendersMasterLB; rfl

private lemma mmrBendersMaster_values_eq_regretMaster [DecidableEq V] (G : SimpleGraph V)
    (Q : Finset V) (l u : Sym2 V → ℝ) (Γ : Set G.Subgraph) :
    {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧ v = mmrBendersMasterObj u T θ} =
      {v | ∃ x θ,
        Optimization.regretMasterFeasible l u (steinerEdgeSets G Q)
          (Subgraph.edgeFinset' '' Γ) x θ ∧
        v = Optimization.regretMasterObj u x θ} := by
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨T, θ, hFeas, rfl⟩
    exact ⟨T.edgeFinset', θ,
      (mmrBendersMasterFeasible_iff_regretMasterFeasible hFeas.1).mp hFeas,
      mmrBendersMasterObj_eq_regretMasterObj u T θ⟩
  · rintro ⟨x, θ, hFeas, rfl⟩
    obtain ⟨hMem, hCuts⟩ := Optimization.regretMasterFeasible_iff.mp hFeas
    obtain ⟨T, hT, rfl⟩ := mem_steinerEdgeSets_iff.mp hMem
    exact ⟨T, θ,
      (mmrBendersMasterFeasible_iff_regretMasterFeasible hT).mpr
        (Optimization.regretMasterFeasible_iff.mpr ⟨edgeFinset'_mem_steinerEdgeSets hT, hCuts⟩),
      (mmrBendersMasterObj_eq_regretMasterObj u T θ).symm⟩

/-- Exact bridge between `Papers.arxiv_2101_03347.mmrBendersMasterLB` and
`Optimization.regretMasterLowerBound` on `steinerEdgeSets G Q`. -/
theorem mmrBendersMasterLB_eq_regretMasterLowerBound [DecidableEq V] (G : SimpleGraph V)
    (Q : Finset V) (l u : Sym2 V → ℝ) (Γ : Set G.Subgraph) :
    mmrBendersMasterLB G Q l u Γ =
      Optimization.regretMasterLowerBound l u (steinerEdgeSets G Q)
        (Subgraph.edgeFinset' '' Γ) := by
  rw [mmrBendersMasterLB_apply, Optimization.regretMasterLowerBound_apply,
    mmrBendersMaster_values_eq_regretMaster]

/-- Objective `(∑ e : Sym2 V, u e * x e) - θ` of the multi-commodity flow MMR-STP Benders relaxed
master problem. -/
def mmrFlowMasterObj (u x : Sym2 V → ℝ) (θ : ℝ) : ℝ :=
  (∑ e : Sym2 V, u e * x e) - θ

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrFlowMasterObj`. -/
lemma mmrFlowMasterObj_def (u x : Sym2 V → ℝ) (θ : ℝ) :
    mmrFlowMasterObj u x θ = (∑ e : Sym2 V, u e * x e) - θ := by
  unfold mmrFlowMasterObj; rfl

@[simp, grind =]
lemma mmrFlowMasterObj_apply (u x : Sym2 V → ℝ) (θ : ℝ) :
    mmrFlowMasterObj u x θ = (∑ e : Sym2 V, u e * x e) - θ := by
  unfold mmrFlowMasterObj; rfl

private lemma steinerEdgeCost_worstCase_eq_linear_of_ind {G : SimpleGraph V} {l u x : Sym2 V → ℝ}
    {T : G.Subgraph} (hx : ∀ e : Sym2 V, x e = 1 ↔ e ∈ T.edgeSet)
    (hxBin : ∀ e ∈ G.edgeSet, Optimization.IsBinary (x e)) (Z : G.Subgraph) :
    steinerEdgeCost (worstCaseSteinerScenario l u T) Z =
      ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e) := by
  rw [steinerEdgeCost_apply]
  refine Finset.sum_congr rfl fun e heZ ↦ ?_
  have heG : e ∈ G.edgeSet := Z.edgeSet_subset (Subgraph.mem_edgeFinset'.mp heZ)
  by_cases heT : e ∈ T.edgeSet
  · rw [worstCaseSteinerScenario_of_mem_edgeSet heT, (hx e).mpr heT]; ring
  · have hne1 : x e ≠ 1 := mt (hx e).mp heT
    rw [worstCaseSteinerScenario_of_notMem_edgeSet heT, (hxBin e heG).eq_zero_of_ne_one hne1]; ring

section FlowMaster

variable [DecidableEq V]

/-- Feasibility of `(x, y, θ)` in the undirected multi-commodity flow MMR-STP Benders relaxed
master problem anchored at root `r`: `(x, y)` is a valid `SimpleGraph.IsUndirectedSteinerFlow` and
`θ` underestimates `∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)` for every cut `Z ∈ Γ`. -/
def mmrFlowMasterFeasible (G : SimpleGraph V) (Q : Finset V) (r : V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) (x : Sym2 V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) : Prop :=
  G.IsUndirectedSteinerFlow Q r x y ∧
    ∀ Z ∈ Γ, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)

/-- Definitional equality for `Papers.arxiv_2101_03347.mmrFlowMasterFeasible`. -/
lemma mmrFlowMasterFeasible_def (G : SimpleGraph V) (Q : Finset V) (r : V) (l u : Sym2 V → ℝ)
    (Γ : Set G.Subgraph) (x : Sym2 V → ℝ) (y : V → V → V → ℝ) (θ : ℝ) :
    mmrFlowMasterFeasible G Q r l u Γ x y θ =
      (G.IsUndirectedSteinerFlow Q r x y ∧
        ∀ Z ∈ Γ, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)) := by
  unfold mmrFlowMasterFeasible; rfl

@[simp, grind =]
lemma mmrFlowMasterFeasible_iff {G : SimpleGraph V} {Q : Finset V} {r : V} {l u : Sym2 V → ℝ}
    {Γ : Set G.Subgraph} {x : Sym2 V → ℝ} {y : V → V → V → ℝ} {θ : ℝ} :
    mmrFlowMasterFeasible G Q r l u Γ x y θ ↔
      G.IsUndirectedSteinerFlow Q r x y ∧
        ∀ Z ∈ Γ, θ ≤ ∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e) := Iff.rfl

/-- **Exact Flow-to-Tree Master Equivalence**: on a connected finite graph `G` with root `r ∈ Q`,
nonempty cut pool `Γ ⊆ steinerTrees G Q`, and nonnegative edge-cost intervals
`0 ≤ l e ≤ u e` on `G.edgeSet`, the infimum of the multi-commodity flow relaxed master problem
equals `mmrBendersMasterLB G Q l u Γ`. -/
theorem sInf_mmrFlowMaster_eq_mmrBendersMasterLB {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph}
    (hΓSub : Γ ⊆ steinerTrees G Q) (hΓne : Γ.Nonempty)
    (hbounds : ∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e) :
    sInf {v | ∃ x y θ, mmrFlowMasterFeasible G Q r l u Γ x y θ ∧ v = mmrFlowMasterObj u x θ} =
      mmrBendersMasterLB G Q l u Γ := by
  classical
  let S_F : Set ℝ :=
    {v | ∃ x y θ, mmrFlowMasterFeasible G Q r l u Γ x y θ ∧ v = mmrFlowMasterObj u x θ}
  let S_T : Set ℝ :=
    {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧ v = mmrBendersMasterObj u T θ}
  obtain ⟨Z₀, hZ₀⟩ := hΓne
  have hT_sub_F : S_T ⊆ S_F := by
    rintro v ⟨T, θ, hFeas, rfl⟩
    obtain ⟨hT, hCuts⟩ := mmrBendersMasterFeasible_iff.mp hFeas
    obtain ⟨x, y, hflow, hxInd, hxCost⟩ :=
      (mem_steinerTrees_iff.mp hT).exists_isUndirectedSteinerFlow hr
    refine ⟨x, y, θ, mmrFlowMasterFeasible_iff.mpr ⟨hflow, fun Z hZ ↦ ?_⟩, ?_⟩
    · rw [← steinerEdgeCost_worstCase_eq_linear_of_ind hxInd
        (fun e he ↦ hflow.x_isBinary he) Z]
      exact hCuts Z hZ
    · rw [mmrBendersMasterObj_apply, mmrFlowMasterObj_apply, hxCost u]
  have hT_ne : S_T.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty hG Q
    have hFeasR := Optimization.regretMasterFeasible_self_optDetValue (l := l) (u := u)
      (steinerEdgeSets_finite G Q) (steinerEdgeSets_def G Q ▸ Set.image_mono hΓSub)
      (edgeFinset'_mem_steinerEdgeSets hT₀)
    exact ⟨_, T₀, _,
      (mmrBendersMasterFeasible_iff_regretMasterFeasible hT₀).mpr hFeasR, rfl⟩
  have hF_bdd : BddBelow S_F := by
    refine ⟨-(∑ e ∈ Z₀.edgeFinset', u e), ?_⟩
    rintro v ⟨x, y, θ, hFeas, rfl⟩
    obtain ⟨hflow, hCuts⟩ := mmrFlowMasterFeasible_iff.mp hFeas
    have hUx : 0 ≤ ∑ e : Sym2 V, u e * x e := Finset.sum_nonneg fun e _ ↦ by
      by_cases heG : e ∈ G.edgeSet
      · exact mul_nonneg ((hbounds e heG).1.trans (hbounds e heG).2) (hflow.x_nonneg e)
      · rw [hflow.x_eq_zero heG, mul_zero]
    have hθLe : θ ≤ ∑ e ∈ Z₀.edgeFinset', u e := (hCuts Z₀ hZ₀).trans <|
      Finset.sum_le_sum fun e heZ ↦ by
        have heG : e ∈ G.edgeSet := Z₀.edgeSet_subset (Subgraph.mem_edgeFinset'.mp heZ)
        have hlu : 0 ≤ u e - l e := sub_nonneg.mpr (hbounds e heG).2
        have hx1 : x e ≤ 1 := hflow.x_le_one e
        nlinarith
    rw [mmrFlowMasterObj_apply]
    linarith
  rw [mmrBendersMasterLB_apply]
  refine le_antisymm (le_csInf hT_ne fun v hv ↦ csInf_le hF_bdd (hT_sub_F hv))
    (le_csInf (hT_ne.mono hT_sub_F) ?_)
  rintro v ⟨x, y, θ, hFeas, rfl⟩
  obtain ⟨hflow, hCuts⟩ := mmrFlowMasterFeasible_iff.mp hFeas
  obtain ⟨T, hT, hSubE⟩ := hflow.exists_isSteinerTree_subset hr
  let Δ : ℝ := (∑ e : Sym2 V, u e * x e) - steinerEdgeCost u T
  have hFeasT : mmrBendersMasterFeasible G Q l u Γ T (θ - Δ) := by
    refine mmrBendersMasterFeasible_iff.mpr ⟨mem_steinerTrees_iff.mpr hT, fun Z hZ ↦ ?_⟩
    have hZθ := hCuts Z hZ
    let E_x : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ e ∈ G.edgeSet ∧ x e = 1)
    have hMemEx : ∀ {e : Sym2 V}, e ∈ E_x ↔ e ∈ G.edgeSet ∧ x e = 1 := fun {e} ↦ by
      simp only [E_x, Finset.mem_filter, Finset.mem_univ, true_and]
    have hT_sub_Ex : T.edgeFinset' ⊆ E_x := fun e he ↦
      hMemEx.mpr (hSubE (Subgraph.mem_edgeFinset'.mp he))
    have hUx_eq : (∑ e : Sym2 V, u e * x e) = ∑ e ∈ E_x, u e := by
      rw [← Finset.sum_subset (Finset.subset_univ E_x)]
      · exact Finset.sum_congr rfl fun e he ↦ by rw [(hMemEx.mp he).2, mul_one]
      · intro e _ heNot
        by_cases heG : e ∈ G.edgeSet
        · have hxne1 : x e ≠ 1 := fun hx1 ↦ heNot (hMemEx.mpr ⟨heG, hx1⟩)
          rw [(hflow.x_isBinary heG).eq_zero_of_ne_one hxne1, mul_zero]
        · rw [hflow.x_eq_zero heG, mul_zero]
    have hΔ_eq : Δ = ∑ e ∈ E_x \ T.edgeFinset', u e := by
      change (∑ e : Sym2 V, u e * x e) - steinerEdgeCost u T = ∑ e ∈ E_x \ T.edgeFinset', u e
      rw [hUx_eq, steinerEdgeCost_apply, ← Finset.sum_sdiff hT_sub_Ex]
      ring
    have hCutDiff :
        (∑ e ∈ Z.edgeFinset', (l e + (u e - l e) * x e)) -
          steinerEdgeCost (worstCaseSteinerScenario l u T) Z ≤
          ∑ e ∈ E_x \ T.edgeFinset', (u e - l e) := by
      rw [steinerEdgeCost_apply, ← Finset.sum_sub_distrib]
      have hPoint : ∀ e ∈ Z.edgeFinset',
          (l e + (u e - l e) * x e) - worstCaseSteinerScenario l u T e ≤
            if e ∈ E_x \ T.edgeFinset' then u e - l e else 0 := fun e heZ ↦ by
        have heG : e ∈ G.edgeSet := Z.edgeSet_subset (Subgraph.mem_edgeFinset'.mp heZ)
        by_cases heT : e ∈ T.edgeSet
        · have heTf : e ∈ T.edgeFinset' := Subgraph.mem_edgeFinset'.mpr heT
          have hx1 : x e = 1 := (hMemEx.mp (hT_sub_Ex heTf)).2
          have hNotDiff : e ∉ E_x \ T.edgeFinset' := fun h ↦ (Finset.mem_sdiff.mp h).2 heTf
          simp only [worstCaseSteinerScenario_of_mem_edgeSet heT, hx1, hNotDiff, ↓reduceIte]
          linarith
        · have heTf : e ∉ T.edgeFinset' := mt Subgraph.mem_edgeFinset'.mp heT
          rw [worstCaseSteinerScenario_of_notMem_edgeSet heT]
          rcases hflow.x_isBinary heG with hx0 | hx1
          · have hNotEx : e ∉ E_x \ T.edgeFinset' := fun h ↦ by
              have h1 := (hMemEx.mp (Finset.mem_sdiff.mp h).1).2
              linarith
            simp only [hx0, hNotEx, ↓reduceIte]
            linarith
          · have hInDiff : e ∈ E_x \ T.edgeFinset' :=
              Finset.mem_sdiff.mpr ⟨hMemEx.mpr ⟨heG, hx1⟩, heTf⟩
            simp only [hx1, hInDiff, ↓reduceIte]
            linarith
      refine (Finset.sum_le_sum hPoint).trans ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ (Finset.mem_filter.mp he).2)
        fun e he _ ↦ sub_nonneg.mpr
          (hbounds e (hMemEx.mp (Finset.mem_sdiff.mp he).1).1).2
    have hUL_le_U : ∑ e ∈ E_x \ T.edgeFinset', (u e - l e) ≤ ∑ e ∈ E_x \ T.edgeFinset', u e :=
      Finset.sum_le_sum fun e he ↦ by
        have heG : e ∈ G.edgeSet := (hMemEx.mp (Finset.mem_sdiff.mp he).1).1
        linarith [(hbounds e heG).1]
    linarith [hZθ, hCutDiff, hUL_le_U, hΔ_eq]
  have hObjEq : mmrFlowMasterObj u x θ = mmrBendersMasterObj u T (θ - Δ) := by
    rw [mmrFlowMasterObj_apply, mmrBendersMasterObj_apply]; dsimp [Δ]; ring
  rw [hObjEq]
  exact csInf_le (hF_bdd.mono hT_sub_F) ⟨T, θ - Δ, hFeasT, rfl⟩

end FlowMaster

end MasterFormulations

/-! ### 2. Unboundedness, boundedness, and lower-bound monotonicity -/

section BoundednessAndMonotonicity

variable {V : Type*} [Fintype V]

private lemma isMinOn_mmrBendersMaster_to_regret [DecidableEq V] {G : SimpleGraph V}
    {Q : Finset V} {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} {TStar : G.Subgraph} {θStar : ℝ}
    (hMin : IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u Γ p.1 p.2} (TStar, θStar)) :
    IsMinOn (fun p : Finset (Sym2 V) × ℝ ↦ Optimization.regretMasterObj u p.1 p.2)
      {p | Optimization.regretMasterFeasible l u (steinerEdgeSets G Q)
        (Subgraph.edgeFinset' '' Γ) p.1 p.2} (TStar.edgeFinset', θStar) := by
  refine isMinOn_iff.mpr ?_
  rintro ⟨x, θ⟩ hx
  obtain ⟨hMem, hCuts⟩ := Optimization.regretMasterFeasible_iff.mp hx
  obtain ⟨T', hT', rfl⟩ := mem_steinerEdgeSets_iff.mp hMem
  have hFeasT' : mmrBendersMasterFeasible G Q l u Γ T' θ :=
    (mmrBendersMasterFeasible_iff_regretMasterFeasible hT').mpr
      (Optimization.regretMasterFeasible_iff.mpr ⟨edgeFinset'_mem_steinerEdgeSets hT', hCuts⟩)
  have hLe := isMinOn_iff.mp hMin (T', θ) hFeasT'
  simpa only [mmrBendersMasterObj_eq_regretMasterObj] using hLe

/-- When `G` is connected and the cut pool is empty (`Γ = ∅`), the MMR-STP Benders relaxed master
problem is not bounded below, explaining why `Γ¹` must be initialized to a nonempty subset. -/
theorem not_bddBelow_mmrBendersMaster_empty {G : SimpleGraph V} (hG : G.Connected)
    (Q : Finset V) (l u : Sym2 V → ℝ) :
    ¬ BddBelow {v | ∃ T θ, mmrBendersMasterFeasible G Q l u ∅ T θ ∧
      v = mmrBendersMasterObj u T θ} := by
  classical
  rw [mmrBendersMaster_values_eq_regretMaster, Set.image_empty]
  exact Optimization.not_bddBelow_regretMaster_empty l u (steinerEdgeSets_nonempty hG Q)

/-- Whenever the cut pool `Γ` is nonempty, the MMR-STP Benders relaxed master objective values are
bounded below. -/
theorem bddBelow_mmrBendersMaster_of_nonempty {G : SimpleGraph V} (Q : Finset V)
    (l u : Sym2 V → ℝ) {Γ : Set G.Subgraph} (hΓne : Γ.Nonempty) :
    BddBelow {v | ∃ T θ, mmrBendersMasterFeasible G Q l u Γ T θ ∧
      v = mmrBendersMasterObj u T θ} := by
  classical
  rw [mmrBendersMaster_values_eq_regretMaster]
  exact Optimization.bddBelow_regretMaster l u (steinerEdgeSets_finite G Q) (hΓne.image _)

/-- Any minimizer `(TStar, θStar)` of the MMR-STP Benders relaxed master problem with
`Γ ⊆ steinerTrees G Q` provides a valid lower bound on `steinerRobustCost G Q l u T` for every
`T ∈ steinerTrees G Q`. -/
theorem isMinOn_mmrBendersMaster_le_robustCost {G : SimpleGraph V} {Q : Finset V}
    {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} (hΓSub : Γ ⊆ steinerTrees G Q)
    {TStar : G.Subgraph} {θStar : ℝ}
    (hMin : IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u Γ p.1 p.2} (TStar, θStar))
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) :
    mmrBendersMasterObj u TStar θStar ≤ steinerRobustCost G Q l u T := by
  classical
  rw [mmrBendersMasterObj_eq_regretMasterObj, steinerRobustCost_eq_robustCost]
  exact Optimization.isMinOn_regretMaster_le_robustCost (steinerEdgeSets_finite G Q)
    (steinerEdgeSets_def G Q ▸ Set.image_mono hΓSub) (isMinOn_mmrBendersMaster_to_regret hMin)
    (edgeFinset'_mem_steinerEdgeSets hT)

/-- On a connected graph `G`, any minimizer `(TStar, θStar)` of the MMR-STP Benders relaxed master
problem with `Γ ⊆ steinerTrees G Q` satisfies `mmrBendersMasterObj u TStar θStar ≤
mmrStpOptVal G Q l u`. -/
theorem isMinOn_mmrBendersMaster_le_optVal {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} (hΓSub : Γ ⊆ steinerTrees G Q)
    {TStar : G.Subgraph} {θStar : ℝ}
    (hMin : IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u Γ p.1 p.2} (TStar, θStar)) :
    mmrBendersMasterObj u TStar θStar ≤ mmrStpOptVal G Q l u :=
  le_mmrStpOptVal hG fun _ hT ↦ isMinOn_mmrBendersMaster_le_robustCost hΓSub hMin hT

/-- For a nonempty cut pool `Γ ⊆ steinerTrees G Q`, `mmrBendersMasterLB G Q l u Γ` underestimates
`steinerRobustCost G Q l u T` for every `T ∈ steinerTrees G Q`. -/
theorem mmrBendersMasterLB_le_robustCost {G : SimpleGraph V} {Q : Finset V}
    {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} (hΓSub : Γ ⊆ steinerTrees G Q) (hΓne : Γ.Nonempty)
    {T : G.Subgraph} (hT : T ∈ steinerTrees G Q) :
    mmrBendersMasterLB G Q l u Γ ≤ steinerRobustCost G Q l u T := by
  classical
  rw [mmrBendersMasterLB_eq_regretMasterLowerBound, steinerRobustCost_eq_robustCost]
  exact Optimization.regretMasterLowerBound_le_robustCost (steinerEdgeSets_finite G Q)
    (steinerEdgeSets_def G Q ▸ Set.image_mono hΓSub) (hΓne.image _)
    (edgeFinset'_mem_steinerEdgeSets hT)

/-- On a connected graph `G`, for any nonempty cut pool `Γ ⊆ steinerTrees G Q`,
`mmrBendersMasterLB G Q l u Γ ≤ mmrStpOptVal G Q l u`. -/
theorem mmrBendersMasterLB_le_optVal {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    {l u : Sym2 V → ℝ} {Γ : Set G.Subgraph} (hΓSub : Γ ⊆ steinerTrees G Q) (hΓne : Γ.Nonempty) :
    mmrBendersMasterLB G Q l u Γ ≤ mmrStpOptVal G Q l u :=
  le_mmrStpOptVal hG fun _ hT ↦ mmrBendersMasterLB_le_robustCost hΓSub hΓne hT

/-- Enlarging the cut pool `Γ₁ ⊆ Γ₂` on a connected graph `G` with `Γ₁` nonempty monotonically
raises `mmrBendersMasterLB G`. -/
theorem mmrBendersMasterLB_mono {G : SimpleGraph V} (hG : G.Connected) (Q : Finset V)
    (l u : Sym2 V → ℝ) {Γ₁ Γ₂ : Set G.Subgraph} (hΓ₁ne : Γ₁.Nonempty) (hSub : Γ₁ ⊆ Γ₂) :
    mmrBendersMasterLB G Q l u Γ₁ ≤ mmrBendersMasterLB G Q l u Γ₂ := by
  classical
  rw [mmrBendersMasterLB_eq_regretMasterLowerBound, mmrBendersMasterLB_eq_regretMasterLowerBound]
  exact Optimization.regretMasterLowerBound_mono l u (steinerEdgeSets_nonempty hG Q)
    (steinerEdgeSets_finite G Q) (hΓ₁ne.image _) ((Set.toFinite Γ₂).image _) (Set.image_mono hSub)

/-- Tight-cut exactness for MMR-STP: if `(TStar, θStar)` is feasible and optimal for the relaxed
master problem with `Γ ⊆ steinerTrees G Q` and some `ZStar ∈ Γ` attains
`optDetSteinerCost G Q (worstCaseSteinerScenario l u TStar)`, then `θStar` equals that optimal STP
value, the master objective equals `steinerRobustCost G Q l u TStar`, and `TStar` is MMR-STP
optimal. -/
theorem mmrBenders_exact_of_tight_cut {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {Γ : Set G.Subgraph} (hΓSub : Γ ⊆ steinerTrees G Q) {TStar : G.Subgraph} {θStar : ℝ}
    (hFeas : mmrBendersMasterFeasible G Q l u Γ TStar θStar)
    (hMin : IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u Γ p.1 p.2} (TStar, θStar))
    (hTight : ∃ ZStar ∈ Γ,
      steinerEdgeCost (worstCaseSteinerScenario l u TStar) ZStar =
        optDetSteinerCost G Q (worstCaseSteinerScenario l u TStar)) :
    θStar = optDetSteinerCost G Q (worstCaseSteinerScenario l u TStar) ∧
      mmrBendersMasterObj u TStar θStar = steinerRobustCost G Q l u TStar ∧
      IsMMRSTPOptimal G Q l u TStar := by
  classical
  have hTStar : TStar ∈ steinerTrees G Q := hFeas.1
  have hFeasR := (mmrBendersMasterFeasible_iff_regretMasterFeasible hTStar).mp
    hFeas
  obtain ⟨ZStar, hZStar, hEqZ⟩ := hTight
  obtain ⟨hθEq, hObjEq, hMinRob⟩ := Optimization.regretBenders_exact_of_tight_cut
    (steinerEdgeSets_finite G Q) (steinerEdgeSets_def G Q ▸ Set.image_mono hΓSub) hFeasR
    (isMinOn_mmrBendersMaster_to_regret hMin)
    ⟨ZStar.edgeFinset', ⟨ZStar, hZStar, rfl⟩, by
      rw [← worstCaseSteinerScenario_def, detSolutionCost_edgeFinset', hEqZ, optDetSteinerCost_def]⟩
  rw [← worstCaseSteinerScenario_def, ← optDetSteinerCost_def] at hθEq
  rw [← mmrBendersMasterObj_eq_regretMasterObj, ← steinerRobustCost_eq_robustCost] at hObjEq
  refine ⟨hθEq, hObjEq, isMMRSTPOptimal_iff.mpr ⟨hTStar, fun T hT ↦ ?_⟩⟩
  change steinerRobustCost G Q l u TStar ≤ steinerRobustCost G Q l u T
  rw [steinerRobustCost_eq_robustCost, steinerRobustCost_eq_robustCost]
  exact hMinRob (edgeFinset'_mem_steinerEdgeSets hT)

/-- Full master exactness: on a connected graph `G`, when `Γ = steinerTrees G Q`, the master lower
bound `mmrBendersMasterLB G Q l u (steinerTrees G Q)` equals `mmrStpOptVal G Q l u`. -/
theorem mmrBendersMasterLB_full_eq_optVal {G : SimpleGraph V} (hG : G.Connected)
    (Q : Finset V) (l u : Sym2 V → ℝ) :
    mmrBendersMasterLB G Q l u (steinerTrees G Q) = mmrStpOptVal G Q l u := by
  classical
  rw [mmrBendersMasterLB_eq_regretMasterLowerBound, ← steinerEdgeSets_def,
    Optimization.regretMasterLowerBound_apply, mmrStpOptVal_eq_optRobustCost]
  exact Optimization.sInf_regretMaster_full_eq_optRobustCost l u
    (steinerEdgeSets_nonempty hG Q) (steinerEdgeSets_finite G Q)

end BoundednessAndMonotonicity

/-! ### 3. Subproblem separation and incumbent upper-bound sequence -/

section IncumbentUpperBound

variable {V : Type*} [Fintype V]

/-- Incumbent upper-bound sequence `ub h = min_{0 ≤ k ≤ h} Z(X k)` across Benders iterations,
defined recursively via `Optimization.bendersUpperBoundUpdate`. -/
noncomputable def mmrBendersUBSequence (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) : ℕ → ℝ
  | 0 => steinerRobustCost G Q l u (X 0)
  | h + 1 =>
      PaperLib.Optimization.bendersUpperBoundUpdate (mmrBendersUBSequence G Q l u X h)
        (steinerRobustCost G Q l u (X (h + 1)))

@[simp, grind =]
lemma mmrBendersUBSequence_zero (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) :
    mmrBendersUBSequence G Q l u X 0 = steinerRobustCost G Q l u (X 0) := by
  unfold mmrBendersUBSequence; rfl

@[simp, grind =]
lemma mmrBendersUBSequence_succ (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) (h : ℕ) :
    mmrBendersUBSequence G Q l u X (h + 1) =
      PaperLib.Optimization.bendersUpperBoundUpdate (mmrBendersUBSequence G Q l u X h)
        (steinerRobustCost G Q l u (X (h + 1))) := by
  rfl

/-- Closed-form minimum representation of `Papers.arxiv_2101_03347.mmrBendersUBSequence`:
`mmrBendersUBSequence G Q l u X h = (Finset.range (h + 1)).inf' ... (fun k ↦ Z(X k))`. -/
theorem mmrBendersUBSequence_eq_min (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) (h : ℕ) :
    mmrBendersUBSequence G Q l u X h =
      (Finset.range (h + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ steinerRobustCost G Q l u (X k)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [mmrBendersUBSequence_succ, PaperLib.Optimization.bendersUpperBoundUpdate_apply, ih]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun k hk ↦ ?_
      rcases Nat.lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hk) with hkh | rfl
      · exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hkh))
      · exact min_le_right _ _
    · refine le_min ?_ (Finset.inf'_le _ (Finset.self_mem_range_succ (h + 1)))
      exact Finset.le_inf' _ _ fun k hk ↦
        Finset.inf'_le _
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))

/-- For every `k ≤ h`, `mmrBendersUBSequence G Q l u X h ≤ steinerRobustCost G Q l u (X k)`. -/
theorem mmrBendersUBSequence_le (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) {k h : ℕ} (hkh : k ≤ h) :
    mmrBendersUBSequence G Q l u X h ≤ steinerRobustCost G Q l u (X k) := by
  rw [mmrBendersUBSequence_eq_min]
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkh))

/-- The incumbent upper-bound sequence `mmrBendersUBSequence G Q l u X` is antitone in the
iteration index. -/
theorem mmrBendersUBSequence_antitone (G : SimpleGraph V) (Q : Finset V) (l u : Sym2 V → ℝ)
    (X : ℕ → G.Subgraph) : Antitone (mmrBendersUBSequence G Q l u X) :=
  antitone_nat_of_succ_le fun h ↦ by
    rw [mmrBendersUBSequence_succ, PaperLib.Optimization.bendersUpperBoundUpdate_apply]
    exact min_le_left _ _

/-- At every iteration `h`, some iterate `X k` with `k ≤ h` attains
`mmrBendersUBSequence G Q l u X h`. -/
theorem exists_index_le_eq_mmrBendersUBSequence (G : SimpleGraph V) (Q : Finset V)
    (l u : Sym2 V → ℝ) (X : ℕ → G.Subgraph) (h : ℕ) :
    ∃ k ≤ h, steinerRobustCost G Q l u (X k) = mmrBendersUBSequence G Q l u X h := by
  induction h with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ h ih =>
    rw [mmrBendersUBSequence_succ, PaperLib.Optimization.bendersUpperBoundUpdate_apply]
    rcases min_cases (mmrBendersUBSequence G Q l u X h)
        (steinerRobustCost G Q l u (X (h + 1))) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · obtain ⟨k, hkh, hkEq⟩ := ih
      exact ⟨k, Nat.le_succ_of_le hkh, hkEq.trans hEq.symm⟩
    · exact ⟨h + 1, le_rfl, hEq.symm⟩

/-- Whenever all iterates up to step `h` are Steiner trees (`∀ k ≤ h, X k ∈ steinerTrees G Q`),
`mmrStpOptVal G Q l u ≤ mmrBendersUBSequence G Q l u X h`. -/
theorem optVal_le_mmrBendersUBSequence {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {X : ℕ → G.Subgraph} {h : ℕ} (hX : ∀ k ≤ h, X k ∈ steinerTrees G Q) :
    mmrStpOptVal G Q l u ≤ mmrBendersUBSequence G Q l u X h := by
  obtain ⟨k, hkh, hkEq⟩ := exists_index_le_eq_mmrBendersUBSequence G Q l u X h
  rw [← hkEq]
  exact mmrStpOptVal_le (hX k hkh)

end IncumbentUpperBound

/-! ### 4. Finite termination, exact optimality, and warm-start guarantee -/

section FiniteTermination

variable {V : Type*} [Fintype V]

private lemma isMinOn_detSolutionCost_of_steiner {G : SimpleGraph V} [DecidableEq V]
    {Q : Finset V} {l u : Sym2 V → ℝ} {T Y : G.Subgraph}
    (hOpt : IsMinOn (steinerEdgeCost (worstCaseSteinerScenario l u T)) (steinerTrees G Q) Y) :
    IsMinOn (Optimization.detSolutionCost (Optimization.worstCaseScenario l u T.edgeFinset'))
      (steinerEdgeSets G Q) Y.edgeFinset' := by
  refine isMinOn_iff.mpr fun _ hx ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := mem_steinerEdgeSets_iff.mp hx
  rw [← worstCaseSteinerScenario_def, detSolutionCost_edgeFinset', detSolutionCost_edgeFinset']
  exact isMinOn_iff.mp hOpt Z hZ

private lemma mmrBenders_edgeCut_convergence {G : SimpleGraph V}
    (hG : G.Connected) {Q : Finset V} {l u : Sym2 V → ℝ}
    {Γ : ℕ → Set G.Subgraph} {X : ℕ → G.Subgraph} {θ : ℕ → ℝ} {Y : ℕ → G.Subgraph}
    (hΓSub : ∀ h, Γ h ⊆ steinerTrees G Q) (hΓne : ∀ h, (Γ h).Nonempty)
    (hΓMonoLe : ∀ {s t}, s ≤ t → Γ s ⊆ Γ t)
    (hMasterFeas : ∀ h, mmrBendersMasterFeasible G Q l u (Γ h) (X h) (θ h))
    (hMasterMin : ∀ h, IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u (Γ h) p.1 p.2} (X h, θ h))
    (hYMem : ∀ h, Y h ∈ steinerTrees G Q)
    (hYOpt : ∀ h, IsMinOn (steinerEdgeCost (worstCaseSteinerScenario l u (X h)))
      (steinerTrees G Q) (Y h))
    (hSep : ∀ h,
      mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h →
      Y h ∈ Γ (h + 1))
    (hLB : ∀ h, mmrBendersMasterLB G Q l u (Γ h) = mmrBendersMasterObj u (X h) (θ h))
    (hOptAtStop : ∀ T, mmrBendersUBSequence G Q l u X T ≤ mmrBendersMasterObj u (X T) (θ T) →
      ∃ k ≤ T, IsMMRSTPOptimal G Q l u (X k)) :
    let active : Set ℕ :=
      {h | mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h}
    Set.InjOn (fun h ↦ (Y h).edgeFinset') active ∧ active.Finite ∧
      active.ncard ≤ (steinerEdgeSets G Q).ncard ∧
      ∃ T ≤ (steinerEdgeSets G Q).ncard,
        mmrBendersUBSequence G Q l u X T ≤ mmrBendersMasterObj u (X T) (θ T) := by
  classical
  intro active
  have hXMem : ∀ h, X h ∈ steinerTrees G Q := fun h ↦ (hMasterFeas h).1
  have hActiveGap : ∀ h ∈ active,
      Optimization.optDetValue (steinerEdgeSets G Q)
        (Optimization.worstCaseScenario l u (X h).edgeFinset') < θ h := by
    intro h hh
    have hLt := lt_of_lt_of_le hh (mmrBendersUBSequence_le G Q l u X le_rfl)
    rw [mmrBendersMasterObj_apply, steinerRobustCost_eq_sub, optDetSteinerCost_def,
      worstCaseSteinerScenario_def] at hLt
    change Optimization.optDetValue (steinerEdgeSets G Q)
      (Optimization.worstCaseScenario l u (X h).edgeFinset') < θ h
    linarith
  by_cases hHasStop : ∃ t, mmrBendersUBSequence G Q l u X t ≤ mmrBendersMasterObj u (X t) (θ t)
  · classical
    let t₀ : ℕ := Nat.find hHasStop
    have ht₀Stop := Nat.find_spec hHasStop
    have hBefore : ∀ s < t₀, s ∈ active := fun s hst₀ ↦
      lt_of_not_ge (Nat.find_min hHasStop hst₀)
    obtain ⟨k₀, _, hk₀Opt⟩ := hOptAtStop t₀ ht₀Stop
    obtain ⟨Z₀, hZ₀Mem, hZ₀Opt⟩ :=
      exists_isMinOn_steinerTrees hG Q (worstCaseSteinerScenario l u (X k₀))
    let θStop : ℝ := optDetSteinerCost G Q (worstCaseSteinerScenario l u (X k₀))
    let Γ' : ℕ → Set (Finset (Sym2 V)) := fun h ↦
      if h < t₀ then Subgraph.edgeFinset' '' Γ h else steinerEdgeSets G Q
    let x' : ℕ → Finset (Sym2 V) := fun h ↦
      if h < t₀ then (X h).edgeFinset' else (X k₀).edgeFinset'
    let θ' : ℕ → ℝ := fun h ↦ if h < t₀ then θ h else θStop
    let z' : ℕ → Finset (Sym2 V) := fun h ↦
      if h < t₀ then (Y h).edgeFinset' else Z₀.edgeFinset'
    have hΓ'Sub : ∀ h, Γ' h ⊆ steinerEdgeSets G Q := fun h ↦ by
      dsimp only [Γ']
      split_ifs
      · exact steinerEdgeSets_def G Q ▸ Set.image_mono (hΓSub h)
      · exact Set.Subset.rfl
    have hFeas' : ∀ h, Optimization.regretMasterFeasible l u (steinerEdgeSets G Q)
        (Γ' h) (x' h) (θ' h) := fun h ↦ by
      dsimp only [Γ', x', θ']
      split_ifs with hh
      · exact (mmrBendersMasterFeasible_iff_regretMasterFeasible
          (hXMem h)).mp (hMasterFeas h)
      · have hθEq : θStop = Optimization.optDetValue (steinerEdgeSets G Q)
            (Optimization.worstCaseScenario l u (X k₀).edgeFinset') := by
          dsimp only [θStop]; rw [optDetSteinerCost_def, worstCaseSteinerScenario_def]
        rw [hθEq]
        exact Optimization.regretMasterFeasible_self_optDetValue (l := l) (u := u)
          (steinerEdgeSets_finite G Q) Set.Subset.rfl (edgeFinset'_mem_steinerEdgeSets (hXMem k₀))
    have hMin' : ∀ h, IsMinOn
        (fun p : Finset (Sym2 V) × ℝ ↦ Optimization.regretMasterObj u p.1 p.2)
        {p | Optimization.regretMasterFeasible l u (steinerEdgeSets G Q) (Γ' h) p.1 p.2}
        (x' h, θ' h) := fun h ↦ by
      dsimp only [Γ', x', θ']
      split_ifs with hh
      · exact isMinOn_mmrBendersMaster_to_regret (hMasterMin h)
      · refine isMinOn_iff.mpr ?_
        rintro ⟨x, θ''⟩ hx
        obtain ⟨hMem, hxCuts⟩ := Optimization.regretMasterFeasible_iff.mp hx
        obtain ⟨T', hT', rfl⟩ := mem_steinerEdgeSets_iff.mp hMem
        have hθ''Le := Optimization.le_optDetValue (steinerEdgeSets_nonempty hG Q) hxCuts
        have hObjK₀ : Optimization.regretMasterObj u (X k₀).edgeFinset' θStop =
            steinerRobustCost G Q l u (X k₀) := by
          dsimp only [θStop]
          rw [← mmrBendersMasterObj_eq_regretMasterObj, mmrBendersMasterObj_apply,
            steinerRobustCost_eq_sub]
        have hK₀LeT' : steinerRobustCost G Q l u (X k₀) ≤
            Optimization.robustCost l u (steinerEdgeSets G Q) T'.edgeFinset' := by
          rw [← steinerRobustCost_eq_robustCost]; exact hk₀Opt.isMinOn hT'
        have hRobLeObj : Optimization.robustCost l u (steinerEdgeSets G Q) T'.edgeFinset' ≤
            Optimization.regretMasterObj u T'.edgeFinset' θ'' := by
          rw [Optimization.robustCost_eq_detSolutionCost_sub, Optimization.regretMasterObj_apply]
          linarith
        exact (hObjK₀.trans_le hK₀LeT').trans hRobLeObj
    have hz'Mem : ∀ h, z' h ∈ steinerEdgeSets G Q := fun h ↦ by
      dsimp only [z']
      split_ifs <;>
        [exact edgeFinset'_mem_steinerEdgeSets (hYMem h);
         exact edgeFinset'_mem_steinerEdgeSets hZ₀Mem]
    have hz'Opt : ∀ h, IsMinOn
        (Optimization.detSolutionCost (Optimization.worstCaseScenario l u (x' h)))
        (steinerEdgeSets G Q) (z' h) := fun h ↦ by
      dsimp only [x', z']
      split_ifs <;>
        [exact isMinOn_detSolutionCost_of_steiner (hYOpt h);
         exact isMinOn_detSolutionCost_of_steiner hZ₀Opt]
    have hAddCut' : ∀ s t, s < t →
        Optimization.optDetValue (steinerEdgeSets G Q)
          (Optimization.worstCaseScenario l u (x' s)) < θ' s → z' s ∈ Γ' t := by
      intro s t hst hsGap
      have hst₀ : s < t₀ := by
        by_contra hsGe
        dsimp only [x', θ', θStop] at hsGap
        simp only [hsGe, ↓reduceIte, optDetSteinerCost_def, worstCaseSteinerScenario_def] at hsGap
        exact lt_irrefl _ hsGap
      dsimp only [z', Γ']; simp only [hst₀, ↓reduceIte]
      split_ifs
      · exact ⟨Y s, hΓMonoLe (Nat.succ_le_of_lt hst) (hSep s (hBefore s hst₀)), rfl⟩
      · exact edgeFinset'_mem_steinerEdgeSets (hYMem s)
    obtain ⟨hInj', hFin', hCard', ⟨T₁, hT₁Le, _, hT₁Done, _, _⟩, _⟩ :=
      Optimization.regretBenders_finite_termination_of_master
        (steinerEdgeSets_finite G Q) hΓ'Sub hFeas' hMin' hz'Mem hz'Opt hAddCut'
    have hActiveEqIio : active = {h | h < t₀} := by
      ext h; refine ⟨fun hh ↦ ?_, fun hh ↦ hBefore h hh⟩
      by_contra hhGe
      have ht₀Le : t₀ ≤ h := le_of_not_gt hhGe
      have hLbMono : mmrBendersMasterObj u (X t₀) (θ t₀) ≤ mmrBendersMasterObj u (X h) (θ h) := by
        rw [← hLB t₀, ← hLB h]; exact mmrBendersMasterLB_mono hG Q l u (hΓne t₀) (hΓMonoLe ht₀Le)
      exact not_le_of_gt hh
        ((mmrBendersUBSequence_antitone G Q l u X ht₀Le).trans (ht₀Stop.trans hLbMono))
    have hSubNonterm : active ⊆ {t | Optimization.optDetValue (steinerEdgeSets G Q)
        (Optimization.worstCaseScenario l u (x' t)) < θ' t} := fun h hh ↦ by
      have hht₀ : h < t₀ := by rwa [hActiveEqIio] at hh
      change Optimization.optDetValue (steinerEdgeSets G Q)
        (Optimization.worstCaseScenario l u (x' h)) < θ' h
      dsimp only [x', θ']; simp only [hht₀, ↓reduceIte]; exact hActiveGap h hh
    have hInjActive : Set.InjOn (fun h ↦ (Y h).edgeFinset') active := fun s hs t ht hEq ↦ by
      have hst₀ : s < t₀ := by rwa [hActiveEqIio] at hs
      have htt₀ : t < t₀ := by rwa [hActiveEqIio] at ht
      exact hInj' (hSubNonterm hs) (hSubNonterm ht) (by dsimp [z']; simp [hst₀, htt₀, hEq])
    have ht₀LeCard : t₀ ≤ (steinerEdgeSets G Q).ncard := by
      by_cases hT₁Lt : T₁ < t₀
      · exfalso
        have hGapT₁ := hActiveGap T₁ (hBefore T₁ hT₁Lt)
        dsimp only [x', θ'] at hT₁Done; simp only [hT₁Lt, ↓reduceIte] at hT₁Done; linarith
      · exact (le_of_not_gt hT₁Lt).trans hT₁Le
    exact ⟨hInjActive, hFin'.subset hSubNonterm,
      (Set.ncard_le_ncard hSubNonterm hFin').trans hCard', t₀, ht₀LeCard, ht₀Stop⟩
  · push Not at hHasStop
    obtain ⟨_, _, _, ⟨T₁, _, _, hT₁Done, _, _⟩, _⟩ :=
      Optimization.regretBenders_finite_termination_of_master (steinerEdgeSets_finite G Q)
        (fun h ↦ steinerEdgeSets_def G Q ▸ Set.image_mono (hΓSub h))
        (fun h ↦ (mmrBendersMasterFeasible_iff_regretMasterFeasible
          (hXMem h)).mp (hMasterFeas h))
        (fun h ↦ isMinOn_mmrBendersMaster_to_regret (hMasterMin h))
        (fun h ↦ edgeFinset'_mem_steinerEdgeSets (hYMem h))
        (fun h ↦ isMinOn_detSolutionCost_of_steiner (hYOpt h))
        (fun s t hst _ ↦ ⟨Y s, hΓMonoLe (Nat.succ_le_of_lt hst) (hSep s (hHasStop s)), rfl⟩)
    exfalso; linarith [hActiveGap T₁ (hHasStop T₁)]

/-- **Finite Termination and Exact Optimality of MMR-STP Benders Decomposition**:
bridged directly to `Optimization.regretBenders_finite_termination_of_master` via edge-set
injectivity (`Papers.arxiv_2101_03347.injOn_edgeFinset'_steinerTrees hQ`). Given a connected
finite graph `G`, nonempty terminal set `Q`, nonempty initial cut pool `Γ₀ ⊆ steinerTrees G Q`,
monotone cut pools `Γ : ℕ → Set G.Subgraph` with `Γ 0 = Γ₀` and `∀ h, Γ (h + 1) ⊆ steinerTrees G Q`,
master minimizers `(X h, θ h)`, and subproblem STP minimizers `Y h ∈ steinerTrees G Q` of
`worstCaseSteinerScenario l u (X h)` such that `Y h ∈ Γ (h + 1)` whenever
`mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h`:
1. At every iteration `h`, `mmrBendersMasterLB G Q l u (Γ h) = lb h` and
   `lb h ≤ mmrStpOptVal G Q l u ≤ ub h`;
2. No separated subproblem Steiner tree `Y h` repeats across iterations with `lb h < ub h`;
3. `{h | lb h < ub h}` is finite of cardinality at most `(steinerTrees G Q).ncard`, and
   termination `ub T ≤ lb T` (hence `lb T = mmrStpOptVal G Q l u = ub T`) occurs at some
   `T ≤ (steinerTrees G Q).ncard`;
4. At any step `T` with `ub T ≤ lb T`, there exists an incumbent `k ≤ T` achieving `ub T` that
   satisfies `IsMMRSTPOptimal G Q l u (X k)`. -/
theorem mmrBenders_finite_termination {G : SimpleGraph V} (hG : G.Connected) {Q : Finset V}
    (hQ : Q.Nonempty) {l u : Sym2 V → ℝ} {Γ₀ : Set G.Subgraph}
    (hΓ₀Sub : Γ₀ ⊆ steinerTrees G Q) (hΓ₀ne : Γ₀.Nonempty)
    {Γ : ℕ → Set G.Subgraph} {X : ℕ → G.Subgraph} {θ : ℕ → ℝ} {Y : ℕ → G.Subgraph}
    (hΓ₀ : Γ 0 = Γ₀) (hΓSuccSub : ∀ h, Γ (h + 1) ⊆ steinerTrees G Q)
    (hΓMono : ∀ h, Γ h ⊆ Γ (h + 1))
    (hMasterFeas : ∀ h, mmrBendersMasterFeasible G Q l u (Γ h) (X h) (θ h))
    (hMasterMin : ∀ h, IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u (Γ h) p.1 p.2} (X h, θ h))
    (hYMem : ∀ h, Y h ∈ steinerTrees G Q)
    (hYOpt : ∀ h, IsMinOn (steinerEdgeCost (worstCaseSteinerScenario l u (X h)))
      (steinerTrees G Q) (Y h))
    (hSep : ∀ h,
      mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h →
      Y h ∈ Γ (h + 1)) :
    let lb : ℕ → ℝ := fun h ↦ mmrBendersMasterObj u (X h) (θ h)
    let ub : ℕ → ℝ := mmrBendersUBSequence G Q l u X
    let active : Set ℕ := {h | lb h < ub h}
    (∀ h, mmrBendersMasterLB G Q l u (Γ h) = lb h ∧
      lb h ≤ mmrStpOptVal G Q l u ∧ mmrStpOptVal G Q l u ≤ ub h) ∧
    Set.InjOn Y active ∧
    active.Finite ∧
    active.ncard ≤ (steinerTrees G Q).ncard ∧
    (∃ T ≤ (steinerTrees G Q).ncard, ub T ≤ lb T ∧
      lb T = mmrStpOptVal G Q l u ∧ ub T = mmrStpOptVal G Q l u ∧
      ∃ k ≤ T, steinerRobustCost G Q l u (X k) = ub T ∧ IsMMRSTPOptimal G Q l u (X k)) ∧
    (∀ T, ub T ≤ lb T →
      lb T = mmrStpOptVal G Q l u ∧ ub T = mmrStpOptVal G Q l u ∧
      ∃ k ≤ T, steinerRobustCost G Q l u (X k) = ub T ∧ IsMMRSTPOptimal G Q l u (X k)) := by
  classical
  intro lb ub active
  have hΓSub : ∀ h, Γ h ⊆ steinerTrees G Q := fun h ↦ by
    cases h with
    | zero => rw [hΓ₀]; exact hΓ₀Sub
    | succ h => exact hΓSuccSub h
  have hXMem : ∀ h, X h ∈ steinerTrees G Q := fun h ↦ (hMasterFeas h).1
  have hΓMonoLe : ∀ {s t}, s ≤ t → Γ s ⊆ Γ t := by
    intro s t hst
    induction hst with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (hΓMono m)
  have hΓne : ∀ h, (Γ h).Nonempty := fun h ↦ by
    refine hΓ₀ne.mono ?_; rw [← hΓ₀]; exact hΓMonoLe (Nat.zero_le h)
  have hBracket : ∀ h, mmrBendersMasterLB G Q l u (Γ h) = lb h ∧
      lb h ≤ mmrStpOptVal G Q l u ∧ mmrStpOptVal G Q l u ≤ ub h := by
    intro h
    have hLBEq : mmrBendersMasterLB G Q l u (Γ h) = lb h := by
      rw [mmrBendersMasterLB_apply]
      refine le_antisymm
        (csInf_le (bddBelow_mmrBendersMaster_of_nonempty Q l u (hΓne h))
          ⟨X h, θ h, hMasterFeas h, rfl⟩)
        (le_csInf ⟨lb h, X h, θ h, hMasterFeas h, rfl⟩ ?_)
      rintro _ ⟨T', θ', hFeas', rfl⟩
      exact isMinOn_iff.mp (hMasterMin h) (T', θ') hFeas'
    exact ⟨hLBEq, isMinOn_mmrBendersMaster_le_optVal hG (hΓSub h) (hMasterMin h),
      optVal_le_mmrBendersUBSequence fun k _ ↦ hXMem k⟩
  have hAtStop : ∀ T, ub T ≤ lb T →
      lb T = mmrStpOptVal G Q l u ∧ ub T = mmrStpOptVal G Q l u ∧
      ∃ k ≤ T, steinerRobustCost G Q l u (X k) = ub T ∧ IsMMRSTPOptimal G Q l u (X k) := by
    intro T hStop
    obtain ⟨_, hLbLe, hUbGe⟩ := hBracket T
    have hLbEq : lb T = mmrStpOptVal G Q l u := le_antisymm hLbLe (hUbGe.trans hStop)
    have hUbEq : ub T = mmrStpOptVal G Q l u := le_antisymm (hStop.trans hLbLe) hUbGe
    obtain ⟨k, hkLe, hkCost⟩ := exists_index_le_eq_mmrBendersUBSequence G Q l u X T
    refine ⟨hLbEq, hUbEq, k, hkLe, hkCost, isMMRSTPOptimal_iff.mpr ⟨hXMem k, fun T' hT' ↦ ?_⟩⟩
    change steinerRobustCost G Q l u (X k) ≤ steinerRobustCost G Q l u T'
    have hEqOpt : steinerRobustCost G Q l u (X k) = mmrStpOptVal G Q l u := hkCost.trans hUbEq
    rw [hEqOpt]; exact mmrStpOptVal_le hT'
  obtain ⟨hInjEdge, hActiveFin, hActiveCardEdge, T₀, hT₀LeEdge, hStopT₀⟩ :=
    mmrBenders_edgeCut_convergence hG hΓSub hΓne hΓMonoLe hMasterFeas hMasterMin hYMem hYOpt
      hSep (fun h ↦ (hBracket h).1)
      (fun T hStop ↦ let ⟨_, _, k, hkLe, _, hkOpt⟩ := hAtStop T hStop; ⟨k, hkLe, hkOpt⟩)
  have hNcardEq : (steinerEdgeSets G Q).ncard = (steinerTrees G Q).ncard := by
    rw [steinerEdgeSets_def]; exact (injOn_edgeFinset'_steinerTrees hQ).ncard_image
  have hInjY : Set.InjOn Y active :=
    fun s hs t ht hEq ↦ hInjEdge hs ht (congrArg Subgraph.edgeFinset' hEq)
  obtain ⟨hLbT₀, hUbT₀, hkOpt⟩ := hAtStop T₀ hStopT₀
  exact ⟨hBracket, hInjY, hActiveFin, hNcardEq ▸ hActiveCardEdge,
    ⟨T₀, hNcardEq ▸ hT₀LeEdge, hStopT₀, hLbT₀, hUbT₀, hkOpt⟩, hAtStop⟩

/-- **Heuristic Warm-Start Upper-Bound Preservation**: if `X 0 ∈ steinerTrees G Q` has robust cost
at most `R` — either directly (`steinerRobustCost G Q l u (X 0) ≤ R`) or via a warm-start tree
`T₀ ∈ Γ 0` (such as the `AMU` heuristic solution) satisfying
`steinerRobustCost G Q l u (X 0) ≤ steinerRobustCost G Q l u T₀ ≤ R` — then
`mmrStpOptVal G Q l u ≤ R`, every incumbent upper bound satisfies
`mmrBendersUBSequence G Q l u X h ≤ R`, and every incumbent `X k` attaining
`mmrBendersUBSequence G Q l u X h` (and hence any optimal solution found by termination) has robust
cost at most `R`. -/
theorem mmrBenders_warmStart_le {G : SimpleGraph V} {Q : Finset V} {l u : Sym2 V → ℝ}
    {Γ : ℕ → Set G.Subgraph} {X : ℕ → G.Subgraph} {R : ℝ}
    (hX₀ : X 0 ∈ steinerTrees G Q)
    (hWarm : steinerRobustCost G Q l u (X 0) ≤ R ∨
      ∃ T₀ ∈ Γ 0, steinerRobustCost G Q l u (X 0) ≤ steinerRobustCost G Q l u T₀ ∧
        steinerRobustCost G Q l u T₀ ≤ R) :
    mmrStpOptVal G Q l u ≤ R ∧
      (∀ h, mmrBendersUBSequence G Q l u X h ≤ R) ∧
      ∀ h k, steinerRobustCost G Q l u (X k) = mmrBendersUBSequence G Q l u X h →
        steinerRobustCost G Q l u (X k) ≤ R := by
  have hX₀Le : steinerRobustCost G Q l u (X 0) ≤ R := by
    rcases hWarm with hLe | ⟨_, _, h1, h2⟩
    · exact hLe
    · exact h1.trans h2
  have hUBLe : ∀ h, mmrBendersUBSequence G Q l u X h ≤ R := fun h ↦
    (mmrBendersUBSequence_le G Q l u X (Nat.zero_le h)).trans hX₀Le
  exact ⟨(mmrStpOptVal_le hX₀).trans hX₀Le, hUBLe, fun h _ hkEq ↦ hkEq ▸ hUBLe h⟩

end FiniteTermination

end Papers.arxiv_2101_03347

end
