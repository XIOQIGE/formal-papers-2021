# Improved Sample Complexity Bounds for Branch-and-Cut (`arXiv:2111.11207v1`)

Lean 4 formalization of *Improved Sample Complexity Bounds for Branch-and-Cut* by Maria-Florina
Balcan, Siddharth Prasad, Tuomas Sandholm, and Ellen Vitercik (`arXiv:2111.11207v1`).

## Formalization Notes

Source: Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, and Ellen Vitercik, *Improved Sample Complexity Bounds for Branch-and-Cut*, `arXiv:2111.11207v1` (2021).

### 1. Section 4.1.1, Theorem 4.1 (`arxiv.tex`, lines 205–211, `arXiv:2111.11207v1`)

- **Compiled statement**: Theorem 4.1 states:
  > *"For any $n$, there is an IP with two constraints and $n$ variables such that with only single variable branches, B&C builds a tree of size $2^{(n-1)/2}$, while with a suitable multivariable branch, B&C builds a tree of size three."*
  The accompanying proof (`arxiv.tex`, lines 209–211) restricts to odd positive $n$, considers Jeroslow's binary integer program $\max\{\sum_{i=1}^n x_i : 2\sum_{i=1}^n x_i = n,\ x \in \{0, 1\}^n\}$, and cites R. G. Jeroslow (1974), *Trivial integer programs unsolvable by branch-and-bound*, Math. Program. 6, 105–109.
- **Note**:
  1. *Parity hypothesis (`Odd n`)*: When $n$ is even, $(n - 1) / 2$ is non-integral (and on $\max\{\sum_{i=1}^n x_i : 2\sum_{i=1}^n x_i = n,\ x \in \{0, 1\}^n\}$ with $n = 2k$, any binary vector with $k$ ones is an integral optimal solution of the root LP relaxation, so the root fathoms in $1$ node). The theorem statement requires the oddness assumption (`Odd n`) stated at the start of its proof.
  2. *Lower bound vs. exact tree size*: Jeroslow (1974) establishes an exponential *lower bound* ($\ge 2^{(n-1)/2}$) on the size of single-variable branch-and-bound trees for odd $n = 2k + 1$, whereas Theorem 4.1 writes exact equality $2^{(n-1)/2}$. Because every internal single-variable branch adds two children, every valid single-variable branch-and-bound tree has odd total node count, whereas $2^{(n-1)/2} = 2^k$ is even for all odd $n \ge 3$. Specifically, on Jeroslow's odd-$n$ binary IP (`n = 2k + 1`), a node with disjoint fixed sets `(fixed0, fixed1)` is LP-infeasible if and only if $\max(|fixed_0|, |fixed_1|) \ge k + 1$ (and never admits an integral solution when LP-feasible), so every valid single-variable branch-and-bound tree has exact node count
     $$2 \binom{n + 1}{(n + 1) / 2} - 1 = 2 \binom{2k + 2}{k + 1} - 1 \ge 2^{(n + 1) / 2} - 1 > 2^{(n - 1) / 2}$$
     (for instance, $3 \ne 1$ at $n = 1$ and $11 \ne 2$ at $n = 3$).
- **Lean counterexample and amended theorems**:
  - `Papers.arxiv_2111_11207.jeroslow_theorem41_counterexample` and `Papers.arxiv_2111_11207.jeroslow_singleVar_nodeCount_eq` in `Papers/arxiv_2111_11207/JeroslowBranching.lean` prove the exact node-count formula $2\binom{2k + 2}{k + 1} - 1$ and refute the literal equality $2^{(n - 1) / 2}$ (including concrete disproofs $3 \ne 1$ at $n = 1$ and $11 \ne 2$ at $n = 3$).
  - `Papers.arxiv_2111_11207.jeroslow_theorem41_repaired` (`Papers/arxiv_2111_11207/JeroslowBranching.lean`) and `Papers.arxiv_2111_11207.jeroslow_multivarEngine_three_nodes` (`Papers/arxiv_2111_11207/BranchCut.lean`) establish the sharp amended statement for all odd $n$: Jeroslow's binary IP is integer-infeasible, every valid single-variable branch-and-bound tree explores strictly more than $2^{(n - 1) / 2}$ nodes (at least $2^{(n + 1) / 2} - 1$), and branching on the full variable set at the root produces two LP-infeasible child subproblems and a terminated search tree of exact size $3$ under `runTreeSearch`.

## Source & Attribution

- **Title**: *Improved Sample Complexity Bounds for Branch-and-Cut*
- **Author(s)**: Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik
- **Copyright**: Copyright © 2021 Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11207 (`arXiv:2111.11207v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `arXiv:2111.11207v1` are formalized inside
`namespace Papers.arxiv_2111_11207` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture
hypotheses:

- **General path-wise tree search and multi-action tree search (Section 2, Section 3, Appendices A–B)**:
  Algorithm 1 (`runTreeSearch`), Definition 2.1 (path-wise leaf and action functions),
  Algorithm 2 (`runMultiTreeSearch`), the fathom-suppressed auxiliary search $\mathcal{A}'$
  (`suppressFathom`, `suppressMultiFathom`), Lemma 3.1 (`pathSubtree_eq_suppressFathom`),
  Lemma 3.2 (`exists_suppressFathom_interval_partition`), Lemma 3.3
  (`exists_singleAction_rect_partition`), Lemma B.1 (`exists_suppressMultiFathom_box_partition`),
  Theorem 3.4 (`pseudoDim_treeCostClass_le`), Theorem 3.5
  (`pseudoDim_multiTreeCostClass_le_const_d`), Theorem B.2
  (`pseudoDim_multiTreeCostClass_le_linear_d`), and distribution-free uniform sample complexity
  guarantees (`IsUniformSampleComplexity`, `isUniformSampleComplexity_treeCostClass`,
  `isUniformSampleComplexity_multiTreeCostClass`).
- **Branch-and-cut for integer programming (Section 4)**:
  Integer-programming polyhedral node geometry and LP-relaxation fathoming (`BCNode`,
  `bcLPRelaxationFathom`, `bcPostCutFathom`), multivariable branching and Jeroslow's odd-$n$
  binary IP separation (`multivarBranchEngine`, `jeroslow_theorem41_repaired`,
  `jeroslow_multivarEngine_three_nodes`), bounded general split disjunctions and Gomory
  mixed-integer (GMI) simplex-tableau disjunctions (`disjunctionBranchEngine`, `gmiBranchEngine`),
  Chvátal–Gomory cutting-plane waves from simplex tableaux and from continuum multipliers via
  hyperplane arrangement faces (`tableauCGCutEngine`, `cgCutArrangement`, `realizableCGWaves`,
  `arbCGCutEngine`, `boundedArbCGCutEngine`, `rootBranchedArbCGCutEngine`), and Theorem 4.2 on
  simultaneous node-selection, branching, and cutting-plane tuning (`bcMultiEngine`,
  `bcWaveDisjunctionMultiEngine`, `pseudoDim_bcMultiEngine_le`,
  `isUniformSampleComplexity_bcMultiEngine`).
- **Multiple knapsack cover cuts and scoring rules (Section 2.1 & Section 4.2.1)**:
  The mathematical formulation in Section 4.2.1 — the multiple knapsack binary IP, knapsack covers
  and minimal covers, cover-cut validity, contiguous minimal covers under nonincreasing weights,
  extended cover cuts and dominance, Chvátal and reverse Chvátal instance constructions, efficacy,
  objective parallelism, and directed cutoff distance scoring rules, convexity of maximum affine
  cut scores, and finite convex-interval step-function structure on $[0, 1]$ — is formalized in
  `MultipleKnapsack.lean`. Empirical CPLEX 12.10 solver average tree-size curves over 1,000
  sampled instances (`Figures 1–4`) are experimental evaluations rather than mathematical
  theorems.

Shared reusable results on one-dimensional convex partition refinement, affine argmax fibers,
piecewise-constant function classes on Euclidean boxes, dual boundary VC dimension, and finite
sample uniform deviation rates are formalized in
`PaperLib.Probability.EmpiricalProcess.ConvexPartition` and
`PaperLib.Probability.EmpiricalProcess.PiecewisePseudoDim`, building on
`PaperLib.Probability.EmpiricalProcess.{PseudoDimension,Generalization}`,
`PaperLib.Optimization.IntegerProgramming.{Basic,ChvatalGomory,BranchCut}`, and
`PaperLib.Geometry.HyperplaneArrangement.{Face,Regions}`.

## Section-to-Module Mapping

| Source section (`arxiv.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Alg. 1, Def. 2.1; App. B, Alg. 2 | `Papers/arxiv_2111_11207/TreeSearch.lean` | `TreePath`, `PartialTree`, `TreeSearchEngine`, `MultiActionSearchEngine`, `IsPathWiseLeafFn`, `IsPathWiseActionFn`, `IsPathWiseEngine`, `runTreeSearch`, `runMultiTreeSearch` |
| Sec. 3, Lemmas 3.1 & 3.2; App. A; App. B, Lemma B.1 | `Papers/arxiv_2111_11207/TreePartition.lean` | `pathSubtree_eq_suppressFathom`, `exists_suppressFathom_interval_partition`, `exists_suppressMultiFathom_box_partition` |
| Sec. 3, Lemma 3.3; App. B | `Papers/arxiv_2111_11207/FullTreePartition.lean` | `exists_singleAction_rect_partition`, `exists_multiAction_box_partition`, `exists_multiInstance_multiAction_partition` |
| Sec. 2.2; Sec. 3, Thms. 3.4 & 3.5; App. B, Thm. B.2 | `Papers/arxiv_2111_11207/SampleComplexityBounds.lean` | `treeCostClass`, `multiTreeCostClass`, `IsUniformSampleComplexity`, `sampleComplexity`, `pseudoDim_treeCostClass_le`, `pseudoDim_multiTreeCostClass_le_const_d`, `pseudoDim_multiTreeCostClass_le_linear_d` |
| Sec. 4.1.1, Thm. 4.1 | `Papers/arxiv_2111_11207/JeroslowBranching.lean` | `jeroslow_theorem41_counterexample`, `jeroslow_singleVar_nodeCount_eq`, `jeroslow_theorem41_repaired` |
| Sec. 2.1; Sec. 4.2.1 | `Papers/arxiv_2111_11207/MultipleKnapsack.lean` | `MultipleKnapsack`, `contiguousCover_isMinimalCover`, `extendedCoverCut_valid`, `extendedCoverCut_dominates_coverCut`, `cutEfficacy`, `cutParallelism`, `cutDirectedCutoff`, `cutSearchTree_stepFunction_on_unitInterval` |
| Sec. 4.0, Sec. 4.1.1, Sec. 4.1.2 | `Papers/arxiv_2111_11207/BranchCut.lean` | `IPConstraint`, `BCNode`, `bcLPRelaxationFathom`, `multivarBranchEngine`, `jeroslow_multivarEngine_three_nodes`, `IPDisjunction`, `disjunctionBranchEngine`, `gmiSplitDisjunction`, `gmiBranchEngine` |
| Sec. 4.2, Sec. 4.3 | `Papers/arxiv_2111_11207/CuttingPlanes.lean` | `cgRoundCut`, `tableauCGWaves`, `tableauCGCutEngine`, `cgCutArrangement`, `realizableCGWaves`, `card_realizableCGWaves_le`, `arbCGCutEngine`, `bcMultiEngine`, `bcWaveDisjunctionMultiEngine` |
| Sec. 4.1.1, Sec. 4.1.2, Sec. 4.2 | `Papers/arxiv_2111_11207/BranchCutBounds.lean` | `pseudoDim_multivarBranchEngine_le`, `pseudoDim_disjunctionBranchEngine_le`, `pseudoDim_gmiBranchEngine_le`, `pseudoDim_tableauCGCutEngine_le`, `pseudoDim_boundedArbCGCutEngine_le`, `pseudoDim_rootBranchedArbCGCutEngine_le` |
| Sec. 4.3, Thm. 4.2 | `Papers/arxiv_2111_11207/SimultaneousBounds.lean` | `pseudoDim_bcMultiEngine_le`, `pseudoDim_bcWaveDisjunctionMultiEngine_le`, `isUniformSampleComplexity_bcMultiEngine`, `bcPostCutFathom`, `exists_nontrivial_branchAndCutBounds_witness` |
