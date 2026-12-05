# Detecting Viruses in Contact Networks with Unreliable Detectors

Lean 4 formalization of Sudesh K. Agrawal and John J. Hasenbein, *Detecting Viruses in Contact Networks with Unreliable Detectors* ([arXiv:2106.07788](https://arxiv.org/abs/2106.07788), 2021-06-14).

## Formalization Notes

### 1. Empty-set boundary in MET and MET-FN supermodularity (`falsenegative.tex` §3.2)

- **Source location (`arXiv:2106.07788`, 2021-06-14)**: `falsenegative.tex`, Theorem 2 (lines 106–108) and Theorem 4 (lines 181–183), together with Definition 2 (lines 37–39) and Equation (7) (lines 202–205).
- **Note**: Theorem 2 and Theorem 4 are stated for subsets $S \subset V$ with $g(S) = \mathbb{E}[T_S] < \infty$ (respectively $g(S) = \mathbb{E}[T_S^d] < \infty$) and conclude that $g$ is supermodular on $2^V$. When $S = \emptyset$ (no detectors are placed), no visit or detection event can occur, so $T_\emptyset = T_\emptyset^d = \infty$ everywhere on any probability space, giving $g(\emptyset) = \infty$. Consequently the finiteness hypothesis $g(S) < \infty$ does not hold at $S = \emptyset$, the real difference $g(S_1 \cup \{j\}) - g(S_1)$ is undefined at $S_1 = \emptyset$ (with `F(∅, t) = 0` giving $g(\emptyset) = \int_0^\infty 1\,\mathrm{d}t = \infty$ in the integral representation), and real-valued supermodularity does not hold at $S = \emptyset$ if $\infty$ is mapped to $0$.
- **Compiling Lean counterexample**: `Papers.arxiv_2106_07788.wheelGraphFour_tn11c_metFn_empty_counterexample` (`Papers/arxiv_2106_07788/SpreadModels.lean`) verifies on the connected 5-vertex wheel graph `SimpleGraph.wheelGraph 4` (`w = 1/5`, `r = 1/5`) that every nonempty detector subset $T \subseteq V$ has finite extended expectation (`metFnExtObj ... T ≠ ⊤`), whereas at $S = \emptyset$ both `metFnExtObj ... ∅ = ⊤` and the reliable extended objective equal `⊤`, and under `⊤ ↦ 0` real-valued totalization both `metFnObj` and `metObj` fail supermodularity at $S_1 = \emptyset \subseteq \{ \mathrm{none} \}$ with $j = \mathrm{some}\;0$.
- **Amended statements**:
  1. Restricting real-valued diminishing returns to nonempty detector sets $S_1 \subseteq S_2$ (`S₁.Nonempty`) and pairs with nonempty intersection (`(S₁ ∩ S₂).Nonempty`) restores the exact real-valued inequalities under finite expectations on nonempty subsets: `metFnObj_diminishing_returns`, `metFnObj_lattice_supermodular_of_inter_nonempty`, and `metObj_diminishing_returns` (`Papers/arxiv_2106_07788/SpreadModels.lean`).
  2. Working in the extended codomain $\mathbb{R}_{\ge 0} \cup \{\infty\}$ (`metFnExtObj`) yields the unconditional lattice supermodularity inequality across all subsets $S_1, S_2 \subseteq V$ without excluding $S = \emptyset$: `isSupermodular_metFnExtObj` (`Papers/arxiv_2106_07788/SpreadModels.lean`).

### 2. Discrete-time carrier for Theorems 1–4 (`falsenegative.tex` §3.1–3.2, Table 1, Remark 2)

- **Scope note**: Theorems 1–4 (`isSubmodular_mptObj`, `metObj_diminishing_returns`, `isSubmodular_mptFnObj`, `metFnObj_diminishing_returns`) are formalized for arbitrary discrete-time $\mathbb{N}$-valued spread processes (`infected : Ω → ℕ → Finset V`), covering the constant-latency models `TN11C`, `RA1PC`, and `RAEPC` studied in the paper. Continuous-time exponential (`M`) and general (`G`) latency distributions mentioned in Table 1 and Remark 2 are outside the discrete-time `ℕ` carrier.

### 3. Wheel-network domain and `v = 5, r = 0` boundary clarifications (`falsenegative.tex` §6, `appendix.tex` App. C.1)

- **Threshold monotonicity domain**: In `appendix.tex` (Appendix C.1), $v_{\min}(r) = 2/r + 2\sqrt{1 - 1/r + 1/r^2}$ is stated to be decreasing for $r \in [0, 1)$, whereas the expression divides by $r$. In `Papers/arxiv_2106_07788/WheelNetwork.lean`, strict antitonicity (`vMin_strictAntiOn`) is formalized on the open interval $(0, 1)$ (`Set.Ioo 0 1`).
- **Center-edge optimality at `r = 0`**: Section 6 remarks that center-edge placement is optimal at $r = 0$ without explicitly stating $v \ge 6$. In `Papers/arxiv_2106_07788/WheelNetwork.lean`, `wheelTwoDetProb_center_edge_global_optimal_of_r_zero` establishes global optimality of center-edge placement at $r = 0$ for all $v \ge 6$, while `wheelTwoDetProb_five_r_zero_center_edge_lt_nonadj` verifies that at $v = 5, r = 0$ center-edge placement ($22/30$) is strictly outperformed by non-adjacent rim placement ($23/30$).

## Source & Attribution

- **Title**: *Detecting Viruses in Contact Networks with Unreliable Detectors*
- **Author(s)**: Sudesh K. Agrawal, John J. Hasenbein
- **Copyright**: Copyright © 2021 Sudesh K. Agrawal, John J. Hasenbein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07788 (`arXiv:2106.07788`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Spread models and detection objectives** (Section 3): Stochastic path laws and virtual-detection coin measures for `TN11C` (simple random walk with per-visit coins), `RA1PC` (one-neighbor transmission with per-node coins), and `RAEPC` (independent directed-edge transmission with per-node coins); first-passage times $T_S$ and first-detection times $T_S^d$; `MPT`/`MPT-FN` and `MET`/`MET-FN` objectives; layer-cake integral formula; binary IP/MIP equivalence (`binaryIP_eq_mip`); SAA strong-law convergence, upward bias, and sample-size monotonicity (`tendsto_ae_saaMptFn`, `mptFnOptVal_le_integral_saaMptFn`, `integral_saaMptFn_succ_le`); submodularity of `MPT` and `MPT-FN` (`isSubmodular_mptFnObj`, `isSubmodular_tn11c_mptFn`, `isSubmodular_ra1pc_mptFn`, `isSubmodular_raepc_mptFn`); and supermodularity of `MET` and `MET-FN` (`isSupermodular_metFnExtObj`, `metFnObj_diminishing_returns`, `metObj_diminishing_returns`) plus a 5-vertex wheel witness (`wheelGraphFour_tn11c_witness`) and empty-set boundary counterexample (`wheelGraphFour_tn11c_metFn_empty_counterexample`). See `## Formalization Notes` for the `S = ∅` domain restriction on MET/MET-FN supermodularity.
- **Simulation matrices, greedy heuristic, $c$-core, McNemar test, and semi-Hamming distance** (Sections 3.2, 4, 5.1, 5.4, Appendices A–B): `VSM`, `VDM`, `SDM` Hadamard filtering, `|P_l| ≤ t_0 + 1` bound for `TN11C`, `(1 - 1/e)` greedy approximation guarantee on `SDM` coverage, unique maximum $c$-core decomposition and peeling convergence, McNemar variance identity and confidence interval properties, and semi-Hamming metric / minimum-swap characterization.
- **Wheel-network analytical placement study** (Section 6, Appendix C): One-step (`t_0 = 1`) closed-form detection probabilities on `v ≥ 5` wheel graphs for adjacent-edge, diametrically-opposite edge, center-edge, and center-center placements; asymptotic limits and optimality as `v → ∞`; finite-`v` dominance comparisons; and exact `v_min(r)` threshold analysis (`vMin_sixteen_div_twentyone`, `natCeil_vMin_one_div_hundred`, `natCeil_vMin_one_div_twenty`, `natCeil_vMin_one_div_ten`, `vMin_strictAntiOn`).
- **Computational experiments** (Section 5 and Appendix B numerical simulations on the EU email dataset): The empirical MIP-vs-greedy runtime/gap benchmarks, empirical MRP evaluations, and false-negative sensitivity plots are experimental simulation studies rather than formal mathematical theorems and are not executed in Lean; the analytical statistical and set-distance constructions defined in Section 5 (`mcNemarCI`, `semiHamming`) are formalized.

## Module Map

| Source Location | Description | Lean Module | Key Declarations |
|---|---|---|---|
| `falsenegative.tex` §3.1 | Incremental submodularity & supermodularity | `Papers.arxiv_2106_07788.SpreadDynamics` | `IsSupermodular`, `isSubmodular_iff_insert_sub_le`, `isSupermodular_iff_insert_sub_le` |
| `falsenegative.tex` §3, §4 | `TN11C`, `RA1PC`, `RAEPC` spread & coin laws | `Papers.arxiv_2106_07788.SpreadDynamics` | `tn11cJointLaw`, `ra1pcJointLaw`, `raepcJointLaw` |
| `falsenegative.tex` §3.2 | Hitting/first-detection times, `MPT-FN`, `MET-FN` | `Papers.arxiv_2106_07788.SpreadDynamics` | `hittingTime`, `firstDetectionTime`, `mptFnObj`, `metFnObj`, `metFnObj_eq_integral_Ioi` |
| `falsenegative.tex` §3.2 | IP/MIP equivalence & SAA bias/convergence | `Papers.arxiv_2106_07788.SpreadModels` | `binaryIP_eq_mip`, `tendsto_ae_saaMptFn`, `mptFnOptVal_le_integral_saaMptFn`, `integral_saaMptFn_succ_le` |
| `falsenegative.tex` §3.2 (Theorems 1–4) | Submodularity (`MPT`/`MPT-FN`) & supermodularity (`MET`/`MET-FN`) | `Papers.arxiv_2106_07788.SpreadModels` | `isSubmodular_mptFnObj`, `isSubmodular_mptObj`, `isSubmodular_tn11c_mptFn`, `isSubmodular_ra1pc_mptFn`, `isSubmodular_raepc_mptFn`, `isSupermodular_metFnExtObj`, `metFnObj_diminishing_returns`, `wheelGraphFour_tn11c_witness`, `wheelGraphFour_tn11c_metFn_empty_counterexample` |
| `falsenegative.tex` §3.2, §4, App. B | `VSM`/`VDM`/`SDM`, `TN11C` support bound, greedy `(1 - 1/e)` | `Papers.arxiv_2106_07788.GreedyHeuristic` | `sdmRowNodes`, `sdmRows`, `Walk.card_toFinset_support_le`, `sdmCoverageObj`, `sdmGreedy_approx`, `isSDMGreedyRun_approx` |
| `appendix.tex` App. A (Definition 5) | `$c$-core` decomposition & peeling | `Papers.arxiv_2106_07788.GreedyHeuristic` | `IsCoreSubset`, `cCore`, `eq_cCore_iff_isMaximumCore`, `peelSeq_card_univ_eq_cCore` |
| `falsenegative.tex` §5.1, §5.4 | McNemar variance/CI & semi-Hamming metric | `Papers.arxiv_2106_07788.GreedyHeuristic` | `mcNemarDiff`, `mcNemarVar_mul_cube`, `mcNemarCI_symm_mem`, `semiHamming`, `isLeast_isSwapChain_semiHamming` |
| `falsenegative.tex` §6, `appendix.tex` App. C | One-step wheel network detection & optimality | `Papers.arxiv_2106_07788.WheelNetwork` | `wheelTwoDetProb`, `wheelTwoDetProb_adj`, `wheelTwoDetProb_nonadj`, `wheelTwoDetProb_center_edge`, `wheelTwoDetProb_center_center`, `tendsto_wheelTwoDetProb_center_center`, `eventually_center_center_strict_optimal`, `wheelTwoDetProb_global_optimal_center_center`, `vMin_strictAntiOn`, `vMin_sixteen_div_twentyone` |
