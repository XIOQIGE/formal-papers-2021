# The Traveling Firefighter Problem (`arXiv:2107.10454`)

Lean 4 (`v4.36.0`) formalization of Majid Farhadi, Alejandro Toriello, and Prasad Tetali,
*The Traveling Firefighter Problem* (`arXiv:2107.10454`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

## Source & Attribution

- **Title**: *The Traveling Firefighter Problem*
- **Author(s)**: Majid Farhadi, Alejandro Toriello, Prasad Tetali
- **Copyright**: Copyright © 2021 Majid Farhadi, Alejandro Toriello, Prasad Tetali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10454 (`arXiv:2107.10454`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- **`Mathlib`**: `PiLp`, `EuclideanSpace ℝ (Fin 2)`, `PseudoMetricSpace`, `MetricSpace`,
  `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `Seminorm`, `MeasureTheory` / interval
  integrals, and finite combinatorics.
- **`TauCeti`**: `Seminorm.IsSymmetricGauge` and `Seminorm.isSymmetricGauge_piLp` from
  `TauCeti.Analysis.Convex.Majorization` to define all-norm-TSP natively over all symmetric
  norms.
- **`CslibFrontier`**: `eulerCircuit`, `isEulerCircuit_eulerCircuit`,
  `mem_of_isEulerCircuit`, and `sum_map_consecutivePairs_eq` from
  `CslibFrontier.Algorithms.Lean.Euler.Circuit` for the Euler-tour / DFS tree traversal
  (`exists_tree_dfs_walk`).

## Result Mapping

All declarations live inside `namespace Papers.arxiv_2107_10454` and are exported via
`Papers/arxiv-2107.10454.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §1 Definition of $L_p$-TSP (`main.tex:256-262`) | `Route`, `stepTime`, `visitTime`, `lpNorm`, `lpCost`, `optLp`, `trpCost`, `tfpCost`, `pathTspCost` | `Defs.lean` |
| §1 Figure 1: 4-point $L_2$-vs-$L_1$ separation (`main.tex:322-338`) | `fourPointLine_l2_vs_l1_separation` | `Defs.lean` |
| §1 Circle $L_\infty$-vs-$L_2$ unbounded gap (`main.tex:347`) | `circle_linf_vs_l2_unbounded` | `EuclideanCircleExample.lean` |
| §1 Definition of all-norm-TSP (`main.tex:357-362`) | `IsAllNormApprox` (over `Seminorm.IsSymmetricGauge`) | `Defs.lean` |
| §1 Lemma `[AW03]` path concatenation (`main.tex:372-381`) | `IsShortestPathConcatenation`, `symmetricNorm_approx_by_shortest_paths`, `lemma_AW03_lpTSP_path_concat` | `PathConcat.lean` |
| §1 Definitions of segmented-TSP & $\alpha$-approx solver (`main.tex:388-396`) | `SegmentedTSPInstance`, `SatisfiesDeadlines`, `SegmentedTSPSolver` | `Defs.lean` |
| §1 / §2 Theorem 1 (§1, $L_p$-TSP $\Rightarrow$ segmented-TSP; `main.tex:401-405, 598-630`) | `reductionQueries`, `theorem_reduction_query_count`, `theorem_reduction_approx` | `Reduction.lean` |
| §2 Lemma 3 (`main.tex:540-595`) | `lossK`, `lemma_loss_expectation` | `ReductionLoss.lean` |
| §2 Lemma 2 on weighted trees (`main.tex:503-506`) | `TreePt`, `TreeDPState`, `card_treeDPState`, `treeSegmentedTSPSolver`, `treeSegmentedTSPSolver_exact` | `TreeMetric.lean`, `TreePTAS.lean` |
| §2 Lemma 2 on the Euclidean plane (`main.tex:503-510`) | `arora_structure_theorem`, `EuclidDPState`, `card_euclidDPState`, `euclidDPValid_sound`, `euclidDPValid_complete`, `euclideanClusterSolver`, `euclideanSegmentedTSPSolver` | `EuclideanGeometry.lean`–`EuclideanPTAS.lean` |
| §1 / §2 Corollary 1 on weighted trees (`main.tex:411-415, 501-510`) | `corollary_PTAS_weightedTrees`, `witness_PTAS_weightedTrees_pathFour` | `TreePTAS.lean`, `EuclideanPTAS.lean` |
| §1 / §2 Corollary 1 on the Euclidean plane (`main.tex:411-415, 501-510`) | `corollary_PTAS_euclideanPlane`, `witness_PTAS_euclideanPlane_fourPoints` | `EuclideanPTAS.lean` |
| §3.1 Lemma 4: Good $k$-tree & DFS traversal (`main.tex:643-649`) | `KPath`, `optKPath`, `GoodKTree`, `exists_goodKTree`, `exists_tree_dfs_walk` | `Defs.lean` |
| §1 / §3.1 Theorem 2 (§1, all-norm 8-approximation; `main.tex:423-425, 656-680`) | `geometricCoveringRoute`, `geometricCovering_stepTime_le_eight`, `geometricCovering_isAllNormApprox_eight`, `theorem_allNorm_eight_approx`, `geometricCovering_trp_three_gap` | `AllNorm.lean` |
| §1 / §3.2 & Appendix Theorem 3 (§1, $1.78$ inapproximability; `main.tex:455-457, 683-707, 854-868`) | `theorem_allNorm_inapprox_appendix`, `theorem_allNorm_inapprox_metricSpace`, `expLine_linf_ratio` | `AllNormLowerBound.lean` |
| §1 / §4 Theorem 4 (§1) & Theorem 1 (§4) (`main.tex:460-462, 723-778`) | `tfpRoute`, `tfpDerandomizedRoute`, `tfp_randomized_of_goodKTrees`, `tfp_derandomized_of_goodKTrees`, `theorem_TFP_randomized`, `theorem_TFP_derandomized` | `FirefighterAnalytic.lean`, `Firefighter.lean` |
| §5 Multi-vehicle loss lemma & reduction (`main.tex:781-795`) | `MultiVehicleRoute`, `MultiVehicleSegmentedTSPInstance`, `MultiVehicleSegmentedTSPSolver`, `multiVehicle_lemma_loss`, `multiVehicle_reduction_query_count`, `multiVehicle_reduction_approx` | `MultiVehicleLoss.lean`, `MultiVehicle.lean` |

## Module Structure

- `Papers/arxiv-2107.10454.lean`: public umbrella exporting all 25 submodules.
- `Defs.lean`: core optimization definitions, $L_p$/symmetric-norm objectives, segmented-TSP
  interfaces, Euler-tour DFS walks, good $k$-trees, and Figure 1 separation.
- `PathConcat.lean`: $O(\varepsilon^{-1} \log n)$ shortest-path concatenation approximation.
- `ReductionLoss.lean` & `Reduction.lean`: random-shift loss lemma and strongly polynomial
  $L_p$-TSP to segmented-TSP reduction.
- `TreeMetric.lean` & `TreePTAS.lean`: shortest-path metric on weighted trees, bottom-up tree
  DP, quantized and exact integer-weight segmented-TSP solvers, and weighted-tree PTAS.
- `EuclideanCircleExample.lean`: planar circle construction showing unbounded $L_\infty$-vs-$L_2$
  ratio.
- `EuclideanGeometry.lean`, `EuclideanPatching.lean`, `EuclideanSubdiv.lean`,
  `EuclideanGridWalk.lean`, `EuclideanVertPatch.lean`, `EuclideanVertSnap.lean`,
  `EuclideanPhases.lean`, `EuclideanPhases2.lean`, `EuclideanCellRuns.lean`,
  `EuclideanStructure.lean`: full proof of
  the multi-segment simultaneous Arora structure theorem via shifted quadtrees and bottom-up
  portal patching.
- `EuclideanDP.lean` & `EuclideanPTAS.lean`: quadtree dynamic program with explicit polynomial
  state-space cardinality (`card_euclidDPState`), soundness and completeness, planar
  segmented-TSP solver, Euclidean PTAS, and 4-point / 4-vertex non-vacuity witnesses.
- `AllNorm.lean` & `AllNormLowerBound.lean`: all-norm-TSP 8-approximation, TRP $3\times$
  example, exponential line-metric ratio, and verified 150-point $1.78$ lower bound (both on
  the exact Appendix coordinates and on a strictly distinct finite `MetricSpace`).
- `FirefighterAnalytic.lean` & `Firefighter.lean`: per-vertex reversal quadratic bound,
  continuous and 4-grid shift averages, and randomized/deterministic TFP approximations.
- `MultiVehicleLoss.lean` & `MultiVehicle.lean`: multi-vehicle loss lemma, strongly polynomial
  query-count bound, and multi-vehicle reduction theorem.

## Scope & Implementation Notes

- **Good $k$-trees (`Defs.lean`, `AllNorm.lean`, `Firefighter.lean`)**: Both the constructive
  parametric bounds (`geometricCovering_isAllNormApprox_eight`, `tfp_randomized_of_goodKTrees`,
  `tfp_derandomized_of_goodKTrees`, parameterized by any `GoodKTreeFamily V s` such as the
  one produced by Garg's 2005 primal-dual $k$-MST algorithm cited in `main.tex:647`) and the
  unconditional existence theorems (`theorem_allNorm_eight_approx`, `theorem_TFP_randomized`,
  `theorem_TFP_derandomized`, instantiated via `exists_goodKTree` from optimal $k$-paths) are
  proved under standard Lean axioms.
- **Weighted-tree segmented TSP (`TreePTAS.lean`, `main.tex:505`)**: On trees with arbitrary
  nonnegative real edge weights, exact segmented TSP generalizes Partition/Knapsack (weakly
  NP-hard). We formalize both a pseudo-polynomial exact (`1`-approximate) DP solver
  `treeSegmentedTSPSolver_exact` for integer-weighted trees and a strongly polynomial quantized
  `(1 + ε)`-approximate DP solver `treeSegmentedTSPSolver` for arbitrary nonnegative real edge
  weights (with explicit state-space size `card_treeDPState`), which combines with
  `theorem_reduction_approx` to prove `corollary_PTAS_weightedTrees`.
- **Stage-relative DP deadlines (`Reduction.lean`, `MultiVehicle.lean`, `main.tex:625`)**: In
  `main.tex:625`, the DP transition prints cumulative timestamps
  $3\lambda_{i-1} + \lambda_i (1 + \varepsilon)^{r - k}$ as deadlines for stage $i$. Because
  the prefix $3\lambda_{i-1}$ is spent in stages $< i$ while the stage-$i$ sub-tour itself has
  length budget $\lambda_i$, `reductionStageQuery` and `mvReductionStageQuery` pass the
  stage-relative deadlines $\lambda_i (1 + \varepsilon)^{r - k}$ (having constant aspect ratio
  $(1 + \varepsilon)^k$, as stated in Theorem 1 (§1)), while accumulating the
  full delay $3\lambda_{i-1} + \lambda_i (1 + \varepsilon)^{r - k}$ into the DP objective.
- **Polynomial-time complexity certificates**: The DP solvers (`treeSegmentedTSPSolver`,
  `euclideanSegmentedTSPSolver`) and reductions (`reductionQueries`, `mvReductionQueries`) are
  paired with explicit polynomial state-space cardinality and query-count theorems
  (`card_treeDPState`, `card_euclidDPState`, `theorem_reduction_query_count`,
  `multiVehicle_reduction_query_count`), while concrete Turing-machine runtime bounds are not
  encoded separately.

## Formalization Notes

- **Order-statistic reversal step and integral constant in Theorem 1 (§4, `main.tex:750-766`,
  `arXiv:2107.10454`)**:
  1. In `main.tex:750-752`, random subtour reversal is applied to the $k$-th order statistic
     $T_k^{\mathrm{Alg}}$ individually, claiming
     $\mathbb{E}[(T_k^{\mathrm{Alg}})^2] \le \frac{1}{2} S^2 + \frac{1}{2}(S + L)^2$ where $S$
     is the cumulative prefix length before the subtour and $L$ is the subtour length. On the
     3-point star metric $\{0, -1, 1\}$ with origin $0$, prefix $S = 0$, and closed subtour
     $[0, -1, 0, 1, 0]$ of length $L = 4$, both the forward and reversed routes have
     $T_3 = 3$, giving $\frac{1}{2}(3^2 + 3^2) = 9 > 8 = \frac{1}{2}(0^2 + 4^2)$. This
     counterexample is formally verified in
     `Papers.arxiv_2107_10454.star3_order_statistic_counterexample` (`FirefighterAnalytic.lean`).
     The proof is repaired without changing the algorithm by applying the reversal inequality
     per vertex (since each vertex $v$ first visited in a subtour of length $L$ after prefix
     $S$ satisfies $\ell_v^{\mathrm{fwd}} + \ell_v^{\mathrm{rev}} \le 2S + L$, so
     $(\ell_v^{\mathrm{fwd}})^2 + (\ell_v^{\mathrm{rev}})^2 \le S^2 + (S + L)^2$;
     `sq_reversal_bound`, `firstVisit_reverse_sum_le`) and then sorting vertices by first
     appearance in the subtour sequence (`tfp_perShift_sq_bounds`).
  2. In `main.tex:754-755`, the first squared term in
     $\frac{1}{2}((2b \frac{c^{i + \mathbbm{1}[a \ge b]} - 1}{c - 1})^2 +
     (2b \frac{c^{i + 1 + \mathbbm{1}[a \ge b]} - 1}{c - 1})^2)$ is dropped (replacing
     $1 + c^2$ by $c^2$), while in `main.tex:762-763`, $\int c^{2U}\,dU$ is evaluated as
     $\frac{c^{2U}}{\ln c}$ without the factor of $2$ in the denominator. Carrying both terms
     exactly yields the shift integral $\frac{c^2 - 1}{2 \ln c}$ (`tfp_shift_integral` at
     $c = e$) and the sharper multiplicative constant
     $\frac{(1 + c^2)(c + 1)}{(c - 1) \ln c}$, which at $c = e$ gives expected squared $L_2$
     factor $< 18.16$ (`tfp_continuous_const_lt`), expected $L_2$ factor $< 4.262$
     (`theorem_TFP_randomized`), and a 4-grid deterministic factor $< 4.81$
     (`tfp_grid4_const_lt`, `theorem_TFP_derandomized`), all strictly strengthening the
     paper's headline bounds $5.641$ and $5.65$ (which are also proved directly as conjuncts
     in `theorem_TFP_randomized` and `theorem_TFP_derandomized`).
