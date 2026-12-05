# On Dasgupta's Hierarchical Clustering Objective and Its Relation to Other Graph Parameters (`arXiv:2105.12093`)

Complete Lean 4 (`v4.36.0`) formalization of every compiled definition, claim, lemma, theorem, and corollary in `arXiv:2105.12093` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.

## Source & Attribution

- **Title**: *On Dasgupta's hierarchical clustering objective and its relation to other graph parameters*
- **Author(s)**: Svein Høgemo, Benjamin Bergougnoux, Ulrik Brandes, Christophe Paul, Jan Arne Telle
- **Copyright**: Copyright © 2021 Svein Høgemo, Benjamin Bergougnoux, Ulrik Brandes, Christophe Paul, Jan Arne Telle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12093 (`arXiv:2105.12093`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph` (`Connected`, `IsTree`, `IsAcyclic`, `induce`, `deleteEdges`, `pathGraph`, `starGraph`, `Iso`), `Sym2`, `Finset`, `Fintype`, `Real.sqrt`.
- **CSLib & CslibFrontier**:
  - `Cslib.Complexity.Graph`, `Cslib.Complexity.NP`, `Cslib.Complexity.PolyTime`, `Cslib.Complexity.Clique`, `Cslib.Computability.Automata.Turing.MultiTape` (used in `CobipartiteTPC.lean`, `NPHardness.lean`, `BoundedSpineTreeDP.lean`, `BoundedSpineTreePolyTime.lean`, and `BoundedSpineTree.lean` to prove NP-hardness of Trivially Perfect Completion and `VPT-sum`, and to formalize polynomial-time / XP computability on multi-tape Turing machines).
  - `CslibFrontier.Algorithms.Lean.OptimalBST.Basic`, `CslibFrontier.Algorithms.WordRAM.OptimalBST`, and `Cslib.WordRAM` (`plainBST`, `plainBSTProgram`, `OptimalBSTInstance`, `Executes`; used in `Caterpillar.lean` for the exact $O(n^3)$ Word-RAM algorithms on caterpillars).

## Paper-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2105_12093` and are re-exported by `Papers/arxiv_2105_12093.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. Edge-partition tree, Vertex-partition tree (`main.tex:220-237`) | `EdgePartitionTree`, `VertexPartitionTree` | `PartitionTreeDefs.lean` |
| Def. Clustering tree (`main.tex:258-267`) | `BinTree`, `BinTree.IsClusteringTree` | `Defs.lean` |
| Def. $\mathrm{DC}$ cost & optimum (`main.tex:269-275`) | `dcCost`, `dcValue`, `IsOptimalClusteringTree` | `Defs.lean` |
| Rotation Lemma (`lemma:rotate`, `main.tex:277-305`) | `rotation_lemma`, `rotation_lemma_nat`, `rotation_lemma_local_nat` | `Rotation.lean` |
| Theorem (`thm:conn`, `main.tex:307-319`) | `optimal_subtree_connected` | `Rotation.lean` |
| Claim (`claim:disconn`, `main.tex:312-316`) | `optimal_root_cut_empty_of_not_connected` | `Rotation.lean` |
| Corollary (`cor:cut`, `main.tex:322-327`) & Def. Viable clustering tree (`main.tex:328-334`) | `optimal_isViable`, `IsViableClusteringTree` | `Rotation.lean`, `Defs.lean` |
| Def. $\mathrm{VPT\text{-}max}$ (`main.tex:345-353`) & recursive formula | `vptMax`, `vptMaxForest`, `vptMax_eq_rec` | `PartitionTreeDefs.lean`, `PartitionTrees.lean` |
| Def. $\mathrm{EPT\text{-}max}$ (`main.tex:357-360`) & Theorem (`thm:EPTmax`, `main.tex:364-386`) | `eptMax`, `eptMax_eq_rec` | `PartitionTreeDefs.lean`, `PartitionTrees.lean` |
| Def. $\mathrm{EPT\text{-}sum}$ (`def:EPTsum`, `main.tex:388-390`) & Theorem (`thm:eptsum`, `main.tex:394-454`) | `eptSum`, `eptSum_eq_dcValue`, `eptSum_eq_rec` | `PartitionTreeDefs.lean`, `PartitionTrees.lean` |
| Def. $\mathrm{VPT\text{-}sum}$ (`def:vptsum`, `main.tex:458-461`) & Theorem (`thm:VPTsum`, `main.tex:463-484`) | `vptSum`, `vptSumForest`, `vptSum_eq_rec` | `PartitionTreeDefs.lean`, `PartitionTrees.lean` |
| Theorem (`thm:VPTeqTPC`, `main.tex:491-497`) | `IsTriviallyPerfect`, `IsTriviallyPerfectCompletion`, `exists_triviallyPerfectCompletion_iff_vptSumForest_le` | `PartitionTreeDefs.lean`, `TriviallyPerfect.lean` |
| Corollary (`cor:nphard`, `main.tex:510-512`) & Yannakakis TPC NP-hardness (`main.tex:508`) | `triviallyPerfectCompletion_npHard`, `vptSumDecision_npHard`, `vptSumConnectedDecision_npHard` | `CobipartiteTPC.lean`, `NPHardness.lean` |
| Lemma (`lem:leaveslast`, `main.tex:529-550`) & VPT analogue (`main.tex:551-553`) | `optimal_internal_children_not_leaf_of_not_isStar`, `optimal_cut_isInternalEdge_of_not_isStar`, `dcValue_eq_inf_internalEdges`, `exists_optimal_vpt_leaves_are_leaves`, `vptSum_eq_inf_spine` | `TreeStructure.lean`, `TreeVPT.lean` |
| Theorem (`thm:caterpillar`, `main.tex:555-573`) | `dcValue_caterpillar_recurrence`, `vptSum_caterpillar_recurrence`, `dcValue_caterpillar_wordRAM_cubic`, `vptSum_caterpillar_wordRAM_cubic` | `CaterpillarDecomp.lean`, `Caterpillar.lean` |
| Theorem (`thm:boundedspinetree`, `main.tex:576-595`) | `card_connectedSubtrees_spineTree_le`, `dcValue_boundedSpineTree_time`, `vptSum_boundedSpineTree_time`, `dcValue_vptSum_boundedSpineTree` | `TreeHull.lean`, `SpineSubtrees.lean`, `BoundedSpineTreeDP.lean`, `BoundedSpineTreeCorrect.lean`, `BoundedSpineTreePolyTime.lean`, `BoundedSpineTree.lean` |
| Lemma (`lemma:minless`, `main.tex:607-626`) | `dcValue_edgeSide_add_min_le` | `TreeEdgeSides.lean` |
| Lemma (`lemma:halfnless`, `main.tex:628-678`) | `dcValue_edgeSide_add_max_le_of_balanced`, `two_mul_dcValue_edgeSide_add_card_le_of_balanced` | `BalancedCut.lean` |
| Theorem (`thm:upperbound`, `main.tex:682-690`) | `dcCost_balanced_le_two_mul_dcValue`, `exists_isBalancedClusteringTree_of_isTree` | `BalancedCut.lean` |
| Theorem (`thm:ApproxLowBound`, `main.tex:694-710`) | `broomGraph`, `broomstick`, `broomstick_isCaterpillar`, `dcValue_broomstick_le`, `dcValue_broomstick_ge`, `dcCost_balanced_broomstick`, `broomstick_approx_lower_bound`, `balanced_approx_lower_bound` | `Broomstick.lean` |
| Joint non-vacuity witnesses | `witness_star4`, `witness_path4`, `witness_broomstick3`, `witness_decision_languages` | `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2105_12093.lean`: top-level umbrella re-exporting all 21 submodules.
- `Defs.lean`, `PartitionTreeDefs.lean`: core definitions (`BinTree`, `dcCost`, `dcValue`, `IsViableClusteringTree`, `EdgePartitionTree`, `VertexPartitionTree`, `eptMax`, `eptSum`, `vptMax`, `vptSum`, `vptSumForest`, `IsTriviallyPerfect`, `IsTriviallyPerfectCompletion`, `IsStar`, `IsCaterpillar`, `IsBalancedEdge`, `IsBalancedClusteringTree`) and semantic API lemmas.
- `Rotation.lean`: Rotation Lemma, disconnected root cut, optimal subtree connectedness, and viability of optimal clustering trees.
- `PartitionTrees.lean`: recursive formulas for `VPT-max`, `EPT-max`, `EPT-sum`, and `VPT-sum`, and the identity `EPT-sum(G) = DC-value(G)` on connected finite graphs.
- `TriviallyPerfect.lean`: equivalence between `VPT-sum` and Trivially Perfect Completion.
- `CobipartiteTPC.lean`, `NPHardness.lean`: self-contained polynomial-time reduction from `Clique` to cobipartite Trivially Perfect Completion and to `VPT-sum` (`VPTsumDecision` and `VPTsumConnectedDecision`), proving NP-hardness under `Cslib.Complexity.NP.NPHard` with zero external axioms.
- `TreeStructure.lean`, `TreeVPT.lean`: leaf-last properties for `DC-value` and `VPT-sum` on trees, star formulas (`n(n+1)/2 - 1` and `2n - 1`), and internal-edge / spine-vertex infimum characterizations.
- `CaterpillarDecomp.lean`, `Caterpillar.lean`: caterpillar spine decompositions, interval dynamic programming recurrences, and explicit $O(n^3)$ Word-RAM programs computing `DC-value` and `VPT-sum` on caterpillars.
- `TreeHull.lean`, `SpineSubtrees.lean`, `BoundedSpineTreeDP.lean`, `BoundedSpineTreeCorrect.lean`, `BoundedSpineTreePolyTime.lean`, `BoundedSpineTree.lean`: upper bound $O(n^{d_G})$ on connected subtrees of the spine-tree, augmented spine DP recurrences, executable DP algorithms, correctness proofs, and multi-tape Turing machine polynomial-time / XP complexity bounds parameterized by `d_G = spineLeafCount G`.
- `TreeEdgeSides.lean`, `BalancedCut.lean`: edge-side decomposition, subgraph monotonicity of `DC-value` on trees, balanced-cut inequalities, existence of balanced clustering trees on every finite tree, and the 2-approximation guarantee `DC-cost(G, T̂) ≤ 2 · DC-value(G)`.
- `Broomstick.lean`: broomstick caterpillar family `B_k` (`k ≥ 3`), exact `W^*` upper bound, star-subgraph lower bound, exact balanced clustering cost `W' = W^* + (3/8)·2^k`, and the lower bound `DC-cost(B_k, T̂) / DC-value(B_k) ≥ 1 + (3/16) / √DC-value(B_k)` (establishing the `1 + Ω(1 / √DC-value(B_k))` claim of `thm:ApproxLowBound` with explicit constant `c = 3 / 16`; note that `main.tex:709` drops the `3 / 8` factor when combining `main.tex:705` and `main.tex:707`, while the theorem statement itself holds with `c = 3 / 16`).
- `Witnesses.lean`: concrete non-degenerate finite-graph witnesses (`starGraph (0 : Fin 4)`, `pathGraph 4`, `broomstick 3`, and `star4ComplexGraph`) confirming joint satisfiability of the core definitions and theorem hypotheses.
