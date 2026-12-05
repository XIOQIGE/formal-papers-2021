# Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram

Lean 4 (`v4.36.0`) formalization of Yuya Sasaki, *Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, 2021).

All definitions, intermediate lemmas, algorithmic constructions, complexity bounds, and main theorems (Definitions 1–3, Problem definition, Theorem 1, Lemma 1, Lemma 2, Algorithm 1, bottom-up BDD reduction, Section 4.1 preprocessing, Top-`k` BFS traversal correctness, Theorem 2, and Theorem 3) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram*
- **Author(s)**: Yuya Sasaki
- **Copyright**: Copyright © 2021 Yuya Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06696 (`arXiv:2104.06696`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

The formalization builds on `Mathlib`, `Cslib`, and `CslibFrontier` carriers without duplicating upstream infrastructure:

- **Graphs & Steiner trees**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Walk.IsPath`, and `Sym2` from `Mathlib`, bridged to `CslibFrontier.Algorithms.Lean.SteinerTree.Graph` (`minSteinerCost_eq_graphSteinerOpt`).
- **Branching programs / BDDs**: `LayeredBDD` compiles directly into `Cslib.BranchingPrograms.BranchingProgram` (from `CslibFrontier.Computability.BranchingProgram.Basic`) with semantic preservation (`LayeredBDD.eval_toBranchingProgram`).
- **Counting complexity (`#P`-hardness)**: `SharpPHard`, `SharpPMetricHard`, `CountingTuringHard`, `ParsimoniousReducible`, `SharpThreeSAT`, and the `#3SAT` / `Positive1in3SAT-3` / Hamiltonian-path machinery from `CslibFrontier.Computability.Complexity.*` (`SharpP.Completeness`, `SharpP.Metric`, `Reduction.CountingTuring`, `Problems.OneInThreeSAT`, `Problems.Hamiltonian`, `Problems.Hamiltonian.Undirected`).
- **Exact time-monadic algorithms**: `Cslib.Algorithms.Lean.TimeM` and `Cslib.Algorithms.Lean.TimeM.mergeSort` for the Top-`k` BFS traversal (`topKTraversal`) and its explicit `O(k |N| log k)` step bound (`topKTraversal_time_bound`).

Sections 5–7 of the source (`main.tex:842-1137`) consist of empirical experiments, related work, and concluding remarks and contain no formal mathematical claims.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2104_06696.lean` | Public umbrella re-exporting all 10 submodules. |
| `Papers/arxiv_2104_06696/Defs.lean` | Definitions 1–3 (`IsSteinerTree`, `IsMinimalSteinerTree`, `minSteinerCost`, `IsOptimalSteinerTree`, `IsCostConstrainedMinimalSteinerTree`), frontier state definitions (`FrontierEquiv`, `LocallyValid`, `paperIsOneSink`, `isZeroSink`, `repairedIsOneSink`), and `LayeredBDD` with `Cslib.BranchingPrograms.BranchingProgram` compilation. |
| `Papers/arxiv_2104_06696/SteinerTrees.lean` | Acyclicity and spanning-tree equivalences, `CslibFrontier` Steiner optimum bridge (`minSteinerCost_eq_graphSteinerOpt`), leaf-minimality characterization (`isMinimalSteinerTree_iff_leaves_subset_terminals`), and the 2-terminal bijection with simple `s`-`t` paths (`minimalSteinerTreePairEquivIsPath`). |
| `Papers/arxiv_2104_06696/Preprocessing.lean` | Section 4.1 preprocessing: seed-tree union monotonicity (`isMinimalSteinerTree_of_le`), self-loop deletion (`not_mem_isSteinerTree_diag`), and degree-2 non-terminal vertex contraction bijection (`contractDegreeTwoEquiv`). |
| `Papers/arxiv_2104_06696/SharpPHamPath.lean` | Parsimonious chain `#3SAT ≤_pars #Positive1in3SAT-3 ≤_pars #DirHamPath` (`sharpDirHamPath_sharpPHard`). |
| `Papers/arxiv_2104_06696/ValiantInflation.lean` | `#DirHamPath ≤_pars #UndirHamPath` (`sharpUndirHamPath_sharpPHard`) and Valiant's edge-inflation reduction (`inflateGraph`, `inflatePathInstance`, `recoverHamPathCount`) with polynomial-time computability proofs. |
| `Papers/arxiv_2104_06696/SharpPHardness.lean` | **Theorem 1**: `#P`-metric and counting-Turing hardness of `#SimpleSTPath`, `#MinimalSteinerTree`, and `#CostConstrainedMinimalSteinerTree` (`minimalSteinerTree_sharpPMetricHard`, `costConstrainedMinimalSteinerTree_sharpPMetricHard`, `minimalSteinerTree_countingTuringHard`, `costConstrainedMinimalSteinerTree_countingTuringHard`). |
| `Papers/arxiv_2104_06696/FrontierLemmas.lean` | **Lemma 1** (`mergeNode_equivalence`, `mergeNode_minCost_le`), **Lemma 2** (`isZeroSink_sound`, `not_isOneSink_false`), three compiling counterexamples to literal `paperIsOneSink`, and the sharp repaired characterization (`repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree`). |
| `Papers/arxiv_2104_06696/FrontierBDD.lean` | **Algorithm 1** (`constructFrontierBDD`) with exact soundness, completeness, and cost-constrained characterization (`constructFrontierBDD_exact_costConstrained`). |
| `Papers/arxiv_2104_06696/Traversal.lean` | Bottom-up BDD reduction (`reduceBDD`, `reduceBDD_eval_eq`, `reduceBDD_size_le`, `reduceBDD_no_dead_nodes`), Top-`k` sorted-cost algebra (`topK`), monadic Top-`k` BFS traversal (`topKTraversal`), **Theorem 2** (`topKTraversal_time_bound`), and **Theorem 3** (`topKTraversal_space_bound`). |
| `Papers/arxiv_2104_06696/TraversalCorrectness.lean` | Exact semantic correctness of Top-`k` BFS traversal (`topKTraversal_correct`), end-to-end pipeline correctness (`topKTraversal_constructFrontierBDD_correct`), and concrete 5-vertex joint non-vacuity witness (`pipeline_joint_nonvacuity_witness`). |

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2104_06696`.

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition 1: Steiner tree (`main.tex:374`) | `IsSteinerTree`, `steinerCost` | Connected acyclic edge subset covering all terminals `T`. |
| Definition 2: Minimal Steiner tree (`main.tex:382`) | `IsMinimalSteinerTree`, `isMinimalSteinerTree_iff_leaves_subset_terminals` | Steiner tree with no proper Steiner subtree; proved equivalent to every leaf lying in `T`. |
| Definition 3: Steiner tree problem (`main.tex:387`) | `minSteinerCost`, `IsOptimalSteinerTree`, `minSteinerCost_eq_graphSteinerOpt` | Minimum-cost Steiner tree; bridged to `CslibFrontier.Algorithms.Lean.SteinerTree.Graph.steinerOpt`. |
| Section 2.2: BDD (`main.tex:392-447`) | `BDDTarget`, `LayeredBDD`, `LayeredBDD.eval`, `LayeredBDD.toBranchingProgram`, `LayeredBDD.eval_toBranchingProgram` | Layered ordered BDD compiled into `Cslib.BranchingPrograms.BranchingProgram`. |
| Problem definition (`main.tex:449-461`) | `IsCostConstrainedMinimalSteinerTree` | Minimal Steiner trees with `steinerCost c F ≤ θ`. |
| **Theorem 1**: `#P`-hardness (`main.tex:462-471`) | `minimalSteinerTree_sharpPMetricHard`, `costConstrainedMinimalSteinerTree_sharpPMetricHard`, `minimalSteinerTree_countingTuringHard`, `costConstrainedMinimalSteinerTree_countingTuringHard` | Proved unconditionally from `#3SAT` via `minimalSteinerTreePairEquivIsPath` and Valiant's edge-inflation reduction (`SharpPHamPath`, `ValiantInflation`, `SharpPHardness`). |
| **Lemma 1**: Node merging (`main.tex:578-588`, `602-603`) | `FrontierEquiv`, `mergeNode_equivalence`, `mergeNode_minCost_le` | Matching frontier components, terminal presence, and present degrees preserve all valid future completions and track minimum prefix cost. |
| **Lemma 2**: Terminal sink checks (`main.tex:613-669`) | `isZeroSink`, `isZeroSink_sound`, `not_isOneSink_false`, `repairedIsOneSink`, `repairedIsOneSink_iff_isMinimalSteinerTree_and_cost`, `repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree` | `isZeroSink` is proved sound as written; `repairedIsOneSink` repairs the literal `paperIsOneSink` boundary conditions (see Formalization Notes below). |
| **Algorithm 1**: Frontier BDD construction (`main.tex:681-715`) | `constructFrontierBDD`, `constructFrontierBDD_sound`, `constructFrontierBDD_complete`, `constructFrontierBDD_exact_costConstrained` | Exact BDD representation of all cost-constrained minimal Steiner trees under `repairedIsOneSink`. |
| Section 3.3: Bottom-up BDD reduction (`main.tex:741-762`) | `canReachOne`, `reduceBDD`, `reduceBDD_eval_eq`, `reduceBDD_size_le`, `reduceBDD_no_dead_nodes` | Eliminates all nodes unable to reach the `1`-sink while preserving `eval` and bounding size. |
| Section 4.1: Preprocessing (`main.tex:771-790`) | `isMinimalSteinerTree_of_le`, `not_mem_isSteinerTree_diag`, `contractDegreeTwoGraph`, `contractDegreeTwoEquiv`, `contractDegreeTwo_cost_eq` | Seed-tree subgraph monotonicity, self-loop removal, and cost-preserving degree-2 non-terminal vertex contraction bijection. |
| Section 4.2: Top-`k` BFS traversal (`main.tex:791-801`) | `topK`, `topKTraversal`, `topKTraversal_correct`, `topKTraversal_constructFrontierBDD_correct` | Exact sorted `k`-smallest cost enumeration over `D` and over `reduceBDD (constructFrontierBDD ...)`. |
| **Theorem 2**: Time complexity `O(k |N| log k)` (`main.tex:802-808`) | `topKTraversal_time_bound` | Explicit bound `(topKTraversal D w θ k).time ≤ 14 * k * D.bddSize * (Nat.clog 2 k + 1)` for `1 ≤ k` in `TimeM`. |
| **Theorem 3**: Space complexity `O(k |N_m|)` (`main.tex:811-818`) | `topKPeakMemory`, `topKTraversal_space_bound` | Explicit bound `topKPeakMemory D w θ k ≤ 3 * k * D.maxLayerSize`. |
| Joint non-vacuity witness | `pipeline_joint_nonvacuity_witness` | Concrete 5-vertex, 6-edge weighted graph with 3 terminals jointly instantiating minimal Steiner trees, Algorithm 1, reduction, Top-`k` traversal, and Theorems 2–3. |

## Formalization Notes

### Literal `isOneSink` predicate vs. repaired characterization (`main.tex:613-619`, `arXiv:2104.06696`)

In `main.tex:613-619` (`arXiv:2104.06696`), the literal `isOneSink(n, e_i, x)` predicate (`paperIsOneSink` in `Defs.lean:411`) accepts when `x = true` and there exists a frontier vertex `f ∈ frontier edges (i + 1)` with `terminalCount T (insert e S) f = T.card`.

Formal verification under all standing hypotheses of the paper (`Function.Injective edges`, `∀ j, edges j ∈ G.edgeSet`, `2 ≤ T.card`, and `LocallyValid edges T i S`) shows that three edge cases separate the literal predicate from exact acceptance of cost-constrained minimal Steiner trees (all proved unconditionally under standard Lean axioms in `Papers/arxiv_2104_06696/FrontierLemmas.lean`):

1. **Non-minimal Steiner tree accepted (`paperIsOneSink_unsound_nonminimal_C4`)**: On the 4-cycle `0-1-2-3-0` (`Fin 4`) with terminals `{1, 2}` and edge order `01, 12, 03, 23`, after processing `{01}` (`S = {s(0, 1)}`, locally valid at `i = 1`) and selecting `edges 1 = s(1, 2)`, literal `paperIsOneSink` returns `true` (witnessed by frontier vertex `2 ∈ frontier edges 2`), yet `{s(0, 1), s(1, 2)}` has non-terminal leaf `0` and is not a minimal Steiner tree.
2. **Disconnected forest accepted (`paperIsOneSink_unsound_disconnected_C5`)**: On the 5-cycle `0-1-2-3-4-0` (`Fin 5`) with terminals `{0, 1, 2}` and edge order `34, 01, 12, 04, 23`, after processing `{34, 01}` (`S = {s(3, 4), s(0, 1)}`, locally valid at `i = 2`) and selecting `edges 2 = s(1, 2)`, literal `paperIsOneSink` returns `true` (witnessed by frontier vertex `2 ∈ frontier edges 3`), yet `{s(3, 4), s(0, 1), s(1, 2)}` is disconnected (component `{3, 4}` is disjoint from `{0, 1, 2}`) and is not a Steiner tree.
3. **Valid minimal Steiner tree rejected when the frontier is empty (`paperIsOneSink_incomplete_empty_frontier`)**: On `K_2` (`Fin 2`) with terminals `{0, 1}` and single edge `edges 0 = s(0, 1)`, the initial state `S = ∅` is locally valid at `i = 0` and `{s(0, 1)}` is a minimal Steiner tree, yet `frontier edges 1 = ∅` so the existential `∃ f ∈ frontier edges 1, ...` fails and literal `paperIsOneSink` returns `false`.

To make Lemma 2 and Algorithm 1 (`constructFrontierBDD`) exact, we formalize the sharp repaired predicate `repairedIsOneSink` (`Defs.lean:466`): when `x = true` and `e = s(u, v)` is added to a locally valid partial state `S` with cost lower bound `minCost`, it checks acyclicity (`¬ SameComp S u v`), full terminal connectivity at `u` (`terminalCount T (insert s(u, v) S) u = T.card`), absence of disconnected active frontier components (`∀ f ∈ frontier edges (i + 1), ¬ SameComp (insert s(u, v) S) f u → presentDeg (insert s(u, v) S) f = 0`), absence of non-terminal leaves on `frontier edges (i + 1) ∪ {u, v}`, and the cost bound `minCost + c s(u, v) ≤ θ`. In `FrontierLemmas.lean`, `repairedIsOneSink_iff_isMinimalSteinerTree_and_cost` and `repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree` prove exact equivalence with cost-constrained minimal Steiner trees, and `FrontierBDD.lean` proves `constructFrontierBDD_exact_costConstrained` using `repairedIsOneSink` while retaining the literal `isZeroSink` check (`isZeroSink_sound`).
