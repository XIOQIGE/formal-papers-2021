# Fully-dynamic Weighted Matching Approximation in Practice (`arXiv:2104.13098`)

Lean 4 formalization of the mathematical results in *Fully-dynamic Weighted Matching Approximation in Practice* by Eugenio Angriman, Henning Meyerhenke, Christian Schulz, and Bora Uçar (`arXiv:2104.13098`).

## Source & Attribution

- **Title**: *Fully-dynamic Weighted Matching Approximation in Practice*
- **Author(s)**: Eugenio Angriman, Henning Meyerhenke, Christian Schulz, Bora Uçar
- **Copyright**: Copyright © 2021 Eugenio Angriman, Henning Meyerhenke, Christian Schulz, Bora Uçar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13098 (`arXiv:2104.13098`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All formalizable compiled mathematical definitions, algorithms, claims, lemmas, propositions, theorems, and corollaries of `main.tex` are formalized in `namespace Papers.arxiv_2104_13098` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms:

- **Proved faithfully**: Algorithm 1 (`algo:dynprog`), Appendix B.1 Claim, Stubbs–Williams Theorem (Parts 1 and 2: `2α(1 + ε)` approximation and constructive downward-sweep update work `O(t(m, n) (log_{1+ε}(N/L))²)`), Henzinger et al. Lemma `lemma:rw`, and Corollaries 1 (`\dynlevelR`) and 2 (`\dynlevelB`), along with the sound probabilistic hit/amplification core of `\dynrand`.
- **Repaired with compiling counterexamples**: Proposition `thm:kappx` / `th:kappx` (`main.tex:564-569`, `1020-1025`) is false as stated for all `k ≥ 3` on graphs containing short weight-augmenting even cycles (`exists_counterexample_prop_kappx`, `prop_kappx_counterexample_k3`). We prove the sharp repaired theorem excluding weight-augmenting `j`-cycles (`prop_kappx_repaired`), the exact path-only regimes (`k ≤ 2` and forests), and the unweighted Hopcroft–Karp specialization.
- **Refuted key result**: Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`) is false for every `ε ∈ (0, 1)` and `N ≥ 1` because `\dynrand` restricts search to cycle-free isolated paths, which cannot improve a trapped matching on disjoint weighted 4-cycles (`thm_dyn_approx_ratio_refuted`). See `## Refuted Key Results` and `## Formalization Notes` below.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2104_13098/Defs.lean) | Edge-set and matching weights, `IsMaximumWeightMatching`, `IsApproxMWM`, `IsApproxMCM`, support-tight and symmetric-difference subgraphs, weight-augmenting `k`-paths/cycles, and `maxDegree`. |
| [PathDP.lean](Papers/arxiv_2104_13098/PathDP.lean) | Algorithm 1 (`algo:dynprog`) exact dynamic program on simple paths (`pathDPState`, `pathDPSubgraph_optimal`), path isolation (`IsPathIsolatedFromMatching`), replacement (`replaceOnPath`), and non-vacuity witness (`pathDP_nonvacuity_witness`). |
| [SymmDiffDecomp.lean](Papers/arxiv_2104_13098/SymmDiffDecomp.lean) | Sliding-window (`sliding_window_ineq`) and cyclic-shift (`cyclic_shift_ineq`) inequalities, degree-`≤ 2` component classification of `M ∆ M*` (`symmDiff_component_classify`), and Appendix B.1 Claim (`appendix_claim_artificial_edge`). |
| [ComponentBounds.lean](Papers/arxiv_2104_13098/ComponentBounds.lean) | Even-length alternating cycles (`alternating_cycle_even_length`) and component-level `(k - 1) / k` bounds for path and cycle components (`path_component_weight_bound`, `cycle_component_weight_bound`). |
| [WeightAugmenting.lean](Papers/arxiv_2104_13098/WeightAugmenting.lean) | Repaired Proposition `thm:kappx` (`prop_kappx_repaired`), path-only cases (`prop_kappx_of_le_two`, `prop_kappx_acyclic`), Hopcroft–Karp (`hopcroft_karp_approx`, `hopcroft_karp_approx_eps`, `hopcroft_karp_approx_inv_nat`), and witness (`prop_kappx_repaired_nonvacuity`). |
| [KAppxCounterexample.lean](Papers/arxiv_2104_13098/KAppxCounterexample.lean) | Explicit counterexample family `C_4 ⊔ P_{2k-1}` disproving the literal path-only Proposition `thm:kappx` for every `k ≥ 3` (`exists_counterexample_prop_kappx`, `prop_kappx_counterexample_k3`). |
| [DynRandom.lean](Papers/arxiv_2104_13098/DynRandom.lean) | Cycle-free alternating random walk `PMF` (`alternatingWalkPMF`), path-isolation guarantee (`alternatingWalkPMF_support_isolated_path`), hit-probability and trial-amplification bounds (`alternatingWalkPMF_augPath_prob_ge`, `repeatTrialsPMF_miss_prob_le_inv_n`), refutation of Theorem `thm:dyn-approx-ratio` (`thm_dyn_approx_ratio_refuted`), and witness (`dynRand_nonvacuity`). |
| [DynLevel.lean](Papers/arxiv_2104_13098/DynLevel.lean) | Level hierarchy (`levelGraph`, `levelCount_le`), descending greedy merge (`greedyStep`, `greedyMerge`), Stubbs–Williams Parts 1 & 2 (`stubbs_williams_approx`, `greedyStep_symmDiff_verts_ncard_le`, `greedyMerge_single_level_change_bound`, `stubbs_williams_update_time`), Henzinger et al. Lemma `lemma:rw` (`lemma_rw_henzinger`), Corollaries 1 & 2 (`corollary_dynLevelR`, `bfs_tree_work_bound`, `corollary_dynLevelB`), and witness (`dynLevel_nonvacuity`). |

## Mapping from Source Paper to Lean 4

| Source item (`main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2104_13098` | Status |
| :--- | :--- | :--- |
| Section 3.1 path isolation (`main.tex:513-525`) | `alternatingWalkPMF`, `alternatingWalkPMF_support_isolated_path`, `IsPathIsolatedFromMatching` | Faithful |
| Algorithm 1 `algo:dynprog` (`main.tex:975-990`) | `pathDPState`, `pathDPState_optimal`, `pathDPSubgraph`, `pathDPSubgraph_optimal`, `replaceOnPath`, `replaceOnPath_isMatching`, `replaceOnPath_weight_ge`, `replaceOnPath_weight_gt_iff` | Faithful |
| Proposition `thm:kappx` / `th:kappx` (`main.tex:564-569`, `1020-1025`) | `exists_counterexample_prop_kappx`, `prop_kappx_counterexample_k3`, `prop_kappx_repaired`, `prop_kappx_of_le_two`, `prop_kappx_acyclic` | Repaired (with counterexample) |
| Appendix B.1 Claim (`main.tex:1139-1144`) | `addArtificialEdgeGraph`, `addArtificialMatching`, `addArtificialWeight`, `appendix_claim_artificial_edge` | Faithful |
| Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`, proof `1162-1170`) | `thm_dyn_approx_ratio_refuted`, `dynRandCounter_no_improving_isolated_path`; probabilistic core: `alternatingWalkPMF_augPath_prob_ge`, `repeatTrialsPMF_miss_prob_le_inv_n` | Refuted (see below) |
| Stubbs–Williams Theorem (`main.tex:583-586`) | `stubbs_williams_approx`, `greedyStep_symmDiff_verts_ncard_le`, `greedyStep_symmDiff_added_edges_ncard_le`, `greedyMerge_single_level_change_bound`, `stubbs_williams_update_time` | Faithful |
| Lemma `lemma:rw` (`main.tex:656-659`) | `lemma_rw_henzinger`, `hopcroft_karp_approx_eps`, `hopcroft_karp_approx_inv_nat` | Faithful |
| Corollary 1 `\dynlevelR` (`main.tex:661-662`) | `corollary_dynLevelR` | Faithful |
| Depth-bounded blossom BFS & Corollary 2 `\dynlevelB` (`main.tex:665-674`) | `bfs_tree_work_bound`, `corollary_dynLevelB` | Faithful |

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.IsAcyclic`, `SimpleGraph.pathGraph`, `PMF`, `Real.logb`, `Real.exp`, `Real.exp_one_lt_d9`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFinset_apply`, `Cslib.Probability.PMF.mem_support_uniformOfFinset_iff`.
- **`CslibFrontier`**: `SimpleGraph.Subgraph.IsAugmentingPath`, `SimpleGraph.Subgraph.IsMatching.ncard_verts_eq_two_mul`, `SimpleGraph.Subgraph.IsMatching.isAlternating_symmDiff`, `SimpleGraph.Subgraph.IsMatching.xor_of_odd_ncard_neighborSet_symmDiff`, `Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal`, `Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal`, `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl`, `Cslib.Probability.PMF.toOuterMeasure_ne_top`, `Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator`.

## Refuted Key Results

- **Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`, `arXiv:2104.13098`)**: Refuted by `Papers.arxiv_2104_13098.thm_dyn_approx_ratio_refuted` (with supporting lemma `Papers.arxiv_2104_13098.dynRandCounter_no_improving_isolated_path` and standing-hypothesis non-vacuity witness `Papers.arxiv_2104_13098.dynRand_nonvacuity`). For every `ε ∈ (0, 1)` and `N ≥ 1`, on the graph `dynRandCounterGraph N` of `N` disjoint 4-cycles (`n = 4N` vertices, constant maximum degree `Δ = 2`, strictly positive integer edge weights `{a, 2a - 1}` with `a = ⌈1 / (1 - ε)⌉₊ + 1`), every cycle-free path satisfying `\dynrand`'s path-isolation invariant (`main.tex:524`) gives zero weight improvement under Algorithm 1 (`algo:dynprog`), while `(1 + ε) * w(M) < w(M*)` with probability `1 > 1/n`.
  - Downstream results not formalized (depend on refuted Theorem `thm:dyn-approx-ratio`): none. (Section 4's Stubbs–Williams reduction, `lemma:rw`, and Corollaries 1–2 rely only on unweighted augmenting paths and Hopcroft–Karp, and are proved unconditionally.)

## Formalization Notes

1. **Proposition `thm:kappx` / `th:kappx` (`main.tex:564-569`, `1020-1025`, `arXiv:2104.13098`)**: The literal path-only hypothesis (requiring only the absence of weight-augmenting `j`-paths for `1 ≤ j < k`, with a weight-augmenting `k`-path existing) does not rule out short weight-augmenting even cycles `C` of `M ∆ M*` with fewer than `k` edges in `M*`. In Appendix B.1 (`main.tex:1058-1071`), the cyclic-shift summation assumes `ℓ ≥ k`, leaving cycles with `2 ≤ ℓ < k` uncovered.
   - **Counterexample**: `Papers.arxiv_2104_13098.exists_counterexample_prop_kappx` (and concrete `k = 3` instance `Papers.arxiv_2104_13098.prop_kappx_counterexample_k3`) constructs `C_4 ⊔ P_{2k-1}` for every `k ≥ 3` with strictly positive integer weights where `k` is the smallest integer with a weight-augmenting `k`-path, yet `w(M) = 21k - 1 < 39(k - 1) = ((k - 1)/k) * w(M*)`.
   - **Sharp repair**: `Papers.arxiv_2104_13098.prop_kappx_repaired` proves `w(M) ≥ ((k - 1)/k) * w(M*)` under the additional hypothesis that no weight-augmenting `j`-cycle exists for `2 ≤ j < k` (non-vacuity witness: `Papers.arxiv_2104_13098.prop_kappx_repaired_nonvacuity`). The original path-only statement holds verbatim whenever `k ≤ 2` (`Papers.arxiv_2104_13098.prop_kappx_of_le_two`) or `G` is acyclic (`Papers.arxiv_2104_13098.prop_kappx_acyclic`), as well as in the unweighted setting (`Papers.arxiv_2104_13098.hopcroft_karp_approx`, where every alternating cycle has equal numbers of `M`- and `M*`-edges and therefore cannot be weight-augmenting).

2. **Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`, proof `1162-1170`, `arXiv:2104.13098`)**: The proof in Appendix B.2 invokes Proposition `thm:kappx` to conclude a `(1 + ε)`-approximation once no short weight-augmenting path remains. Because `\dynrand` (`main.tex:513-525`) only generates cycle-free simple paths (`alternatingWalkPMF_support_isolated_path`) and optimizes over each path via Algorithm 1 (`algo:dynprog`), short weight-augmenting cycles are never augmented by any walk length or repetition budget. As proved in `Papers.arxiv_2104_13098.thm_dyn_approx_ratio_refuted`, this prevents `(1 + ε)`-approximation with probability `1` on `N` disjoint weighted 4-cycles for every `ε ∈ (0, 1)` and `N ≥ 1`. The probabilistic hit-probability and trial-amplification argument in `main.tex:1168-1170` itself is sound and is formalized in `Papers.arxiv_2104_13098.alternatingWalkPMF_augPath_prob_ge` and `Papers.arxiv_2104_13098.repeatTrialsPMF_miss_prob_le_inv_n`.

3. **Integer path-length rounding in `lemma:rw` and Corollaries 1–2 (`main.tex:656-674`, `arXiv:2104.13098`)**: The source states the walk length and BFS depth bound as `2/ε - 1`, which is an integer when `1/ε ∈ ℕ₊` (`Papers.arxiv_2104_13098.hopcroft_karp_approx_inv_nat`). For arbitrary real `ε > 0`, the integer path-length threshold `2 * ⌈1/ε⌉₊ - 1` guarantees `(1 + ε)`-approximation (`Papers.arxiv_2104_13098.hopcroft_karp_approx_eps`, `lemma_rw_henzinger`, `corollary_dynLevelR`, `corollary_dynLevelB`) and preserves the exact asymptotic update-time bounds (`≤ 4/ε` for `ε ∈ (0, 1]`).
