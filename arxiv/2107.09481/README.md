# FPT Approximation for Fair Minimum-Load Clustering (`arXiv:2107.09481`)

Lean 4 (`v4.36.0`) formalization of the definitions, assignment algorithms, randomized center-selection
algorithms, and FPT approximation guarantees in *FPT Approximation for Fair Minimum-Load Clustering*
(`arXiv:2107.09481`).

All definitions and theorems live in `namespace Papers.arxiv_2107_09481` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero megatheorem axioms. Every mathematical claim across Sections 2–4 — including
distance rounding, `Fair-LP` feasibility, Edmonds–Karp flow-network rounding, the $(1 + \epsilon)$
fair-assignment scheme, adaptive metric and Euclidean center-list sampling (with a self-contained
Maurey empirical-average Euclidean 1-median engine), and the full $(3 + \epsilon)$ general-metric
and $(1 + \epsilon)$ Euclidean FMLkC approximation algorithms with probability amplification — is
verified directly in Lean. Asymptotic Turing-machine runtime bounds (including Lenstra–Kannan–Frank–Tardos
MILP solving in Proposition 1) are represented via explicit variable counts,
MILP-call bounds, and candidate-list size bounds rather than a Turing-machine execution model.

## Source & Attribution

- **Title**: *FPT Approximation for Fair Minimum-Load Clustering*
- **Author(s)**: Sayan Bandyapadhyay, Fedor V. Fomin, Petr A. Golovach, Nidhi Purohit, Kirill Simonov
- **Copyright**: Copyright © 2021 Sayan Bandyapadhyay, Fedor V. Fomin, Petr A. Golovach, Nidhi Purohit, Kirill Simonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09481 (`arXiv:2107.09481v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2107_09481.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2107_09481/Defs.lean` | Fair assignments, FMLkC feasibility, cluster/assignment costs, geometric medians, and $k$-median bounds |
| `Papers/arxiv_2107_09481/DistanceRounding.lean` | Geometric distance rounding (`DistClass := Option ℤ`), cheap/costly classes, and costly-profile cardinality (Observations 1–4) |
| `Papers/arxiv_2107_09481/FairLP.lean` | `Fair-LP` relaxation (`FairLPSol`), feasibility from bounded assignments, and integral/continuous variable counts |
| `Papers/arxiv_2107_09481/FlowRounding.lean` | Flow network $G_N$ via `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`, saturation, and single-/multi-group load bounds (Observations 5–6, Lemmas 2–3) |
| `Papers/arxiv_2107_09481/FairAssignment.lean` | Budgeted and unbudgeted $(1 + \epsilon)$-approximate $(\alpha, \beta)$-fair assignment algorithms and MILP-call bounds (Lemmas 1 and 4, Theorem 2) |
| `Papers/arxiv_2107_09481/MetricCenters.lean` | Adaptive metric sampling engine, `kNearestFacilities`, candidate center lists, and distinct-center analysis (Theorem 4) |
| `Papers/arxiv_2107_09481/EuclideanMedian.lean` | Self-contained Maurey empirical-average engine for Euclidean 1-median approximation |
| `Papers/arxiv_2107_09481/EuclideanCenters.lean` | Euclidean center-list sampling and constructive distinct-center perturbation (Theorem 3) |
| `Papers/arxiv_2107_09481/FPTApprox.lean` | Full general-metric $(3 + \epsilon)$ and Euclidean $(1 + \epsilon)$ randomized FMLkC approximation algorithms (Theorem 5) |
| `Papers/arxiv_2107_09481/AmplificationWitnesses.lean` | Independent-repetition probability amplification to $1 - 2^{-r}$ and concrete non-degenerate joint-hypothesis witnesses |

## Upstream Dependencies Reused

- **`Mathlib`**: `PseudoMetricSpace`, `EuclideanSpace` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `PMF` (`Mathlib.Probability.ProbabilityMassFunction.{Basic,Constructions}`), `Finset`, `Real.rpow`, `Real.log`, and compactness/continuity on finite-dimensional normed spaces.
- **`Cslib`**: `Cslib.Algorithms.Lean.MaxFlow.{Network,edmondsKarpDense,edmondsKarpDense_correct}` for constructive integral max-flow rounding on $G_N$; `Cslib.Probability.PMF.{uniformOfFinset,uniformOfFinset_apply}`.
- **`CslibFrontier`**: `CslibFrontier.Probability.IID.iid` and `CslibFrontier.Probability.PMF.{Event,Bind,EventBind,Uniform}` for finite-sample probability bounds and independent-trial amplification.

## Statement Mapping (`main.tex`)

All Lean identifiers below are in `namespace Papers.arxiv_2107_09481`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (Informal, `L481–484`) | Overview of Theorem 5 (see Formalization Notes) | `FPTApprox` |
| Definition 1 (`L521–530`) | `IsFairAssignment`, `IsFeasibleFMLkC`, `assignCost`, `optFMLkCCost` | `Defs` |
| Lemma 1 (`L544–546`) | `fairAssignReduction`, `fairAssignReduction_spec`, `numBudgetProbes_le`, `numBudgetProbes_le_inv_eps` | `FairAssignment` |
| Theorem 2 (`L556–558`) | `fairAssignApprox`, `fairAssignApprox_spec`, `fairAssignApprox_milp_calls_bound` | `FairAssignment` |
| Observation 1 (`L562–564`) | `roundedDist`, `dist_le_roundedDist_and_le_mul` | `DistanceRounding` |
| Observation 2 (`L568–570`) | `roundedAssignCost_le_of_assignCost_le`, `assignCost_le_of_roundedAssignCost_le` | `DistanceRounding` |
| Observation 3 (`L576–578`) | `IsCheap`, `IsCostly`, `isCheap_classDist_iff`, `isCostly_classDist_iff` | `DistanceRounding` |
| Observation 4 (`L582–584`) | `CostlyProfile`, `card_costlyProfile_le_rpow` | `DistanceRounding` |
| Proposition 1 (`L604–607`) | `FairLPSol`, `exists_fairLPSol_of_assignCost_le`, `fairLPIntegralVarCount`, `fairLPContinuousVarCount` | `FairLP` |
| Observation 5 (`L615–617`) | `groupFlowNetwork`, `groupRealFlow`, `groupRealFlow_value` | `FlowRounding` |
| Observation 6 (`L630–632`) | `groupIntegralFlow`, `groupAssignOfFlow`, `card_groupAssign_eq_y` | `FlowRounding` |
| Lemma 2 (`L640–642`) | `sum_classDist_neg_le`, `single_group_roundedLoad_le` | `FlowRounding` |
| Lemma 3 (`L665–667`) | `combinedAssignOfFairLP`, `combinedAssignOfFairLP_isFair`, `combinedAssignOfFairLP_roundedLoad_le`, `combinedAssignOfFairLP_assignCost_le` | `FlowRounding` |
| Lemma 4 (`L685–687`) | `budgetedFairAssign`, `budgetedFairAssign_spec`, `card_scaled_costlyProfile_le` | `FairAssignment` |
| Theorem 3 (`L699–703`) | `euclideanCenterListPMF`, `euclideanCenterListPMF_length_le`, `euclideanCenterListPMF_length_asymptotic`, `euclideanCenterListPMF_spec`, `perturbTupleDistinct`, `permClusteringCost_perturbTupleDistinct_le` | `EuclideanCenters`, `EuclideanMedian` |
| Theorem 4 (`L716–720`) | `metricCenterListPMF`, `metricCenterListPMF_length_le`, `metricCenterListPMF_length_asymptotic`, `metricCenterListPMF_spec`, `metricCenterListPMF_distinct_spec` | `MetricCenters` |
| Theorem 5 (`L732–738`) | `fptApproxMetric`, `fptApproxMetric_spec`, `metricCandidateSetsPMF_length_asymptotic`, `fptApproxEuclidean`, `fptApproxEuclidean_spec`, `euclideanCandidateSetsPMF_length_asymptotic`, `amplifyBestFairSolution`, `amplifyBestFairSolution_spec` | `FPTApprox`, `AmplificationWitnesses` |

## Non-Vacuity Witnesses

Two concrete non-degenerate joint-hypothesis witnesses in `AmplificationWitnesses.lean` certify
that the main FMLkC approximation theorems apply to non-trivial instances with strictly positive
optimal cost:

- `Papers.arxiv_2107_09481.witness_fptApproxMetric_nonvacuous`: general metric instance on
  $\mathbb{R}$ with $k = 2$, $\ell = 2$, $P = \{0, 1, 10, 11\}$, $F = \{0, 5, 10\}$, balanced
  fairness bounds $\alpha = \beta = 1/2$, feasible solution, and $\mathrm{OPT} \ge 1 > 0$.
- `Papers.arxiv_2107_09481.witness_fptApproxEuclidean_nonvacuous`: Euclidean instance in
  $\mathbb{R}^2$ ($d = 2$, $k = 2$, $\ell = 2$, $|P| = 4$, $\alpha = \beta = 1/2$) with feasible
  solution and $\mathrm{OPT} \ge 1 > 0$.

## Formalization Notes

1. **Parameter choice $\epsilon' = \epsilon / 3$ in Lemma 1 for $\epsilon > 3$ (`main.tex:544–552`, `arXiv:2107.09481`)**:
   The proof of Lemma 1 (`main.tex:551`) sets $\epsilon' = \epsilon / 3$ and invokes
   $(1 + \epsilon')^2 \le 1 + \epsilon$. This inequality holds for $0 < \epsilon \le 3$
   (`Papers.arxiv_2107_09481.one_add_div_three_sq_le`), but reverses for $\epsilon > 3$, as
   witnessed at $\epsilon = 6$ by `Papers.arxiv_2107_09481.one_add_div_three_sq_gt_at_six`
   ($(1 + 6/3)^2 = 9 > 7 = 1 + 6$). Replacing $\epsilon / 3$ with $\epsilon' = \min(\epsilon / 3, 1)$
   (`Papers.arxiv_2107_09481.one_add_min_div_three_sq_le`) preserves the bound
   $(1 + \epsilon')^2 \le 1 + \epsilon$ and the $O_\epsilon(\log k)$ probe count across all
   $\epsilon > 0$, so both Lemma 1 (`fairAssignReduction_spec`) and Theorem 2
   (`fairAssignApprox_spec`) hold unconditionally for every $\epsilon > 0$.

2. **Distinct $k$-sets vs. $k$-tuples in Theorem 4 (`main.tex:716–720`, `arXiv:2107.09481`)**:
   For an arbitrary partition $\mathbb{P}^* = \{P_1^*, \ldots, P_k^*\}$ of $P$ in a finite facility
   set $F$, multiple clusters may share the same unique optimal facility in $F$ while every other
   facility in $F$ is arbitrarily far away. In that configuration no $k$-element subset of
   pairwise distinct facilities in $F$ achieves cost at most $(3 + \epsilon) \max_i \mathrm{cost}(P_i^*)$,
   as witnessed by `Papers.arxiv_2107_09481.not_metric_centers_distinct_of_repeated_opt`.
   Accordingly, `Papers.arxiv_2107_09481.metricCenterListPMF_spec` establishes Theorem 4
   for $k$-tuples of facilities in $F$ (matching Algorithm 1 of
   Goyal–Jaiswal–Kumar), and `Papers.arxiv_2107_09481.metricCenterListPMF_distinct_spec` proves
   the stronger distinct $k$-element subset statement whenever $\mathbb{P}^*$ admits pairwise
   distinct optimal facilities in $F$ (which holds automatically for optimal FMLkC partitions in
   `fptApproxMetric_spec`).

3. **Exponent base at $\ell = 1$ in Theorem 2 and Lemma 4 (`main.tex:557, 683–686`, `arXiv:2107.09481`)**:
   Line 683 gives $(\ell / \epsilon)^{O((k\ell^2/\epsilon)\log(\ell/\epsilon))}$ costly-profile
   choices, while lines 557 and 686 abbreviate the base to $\ell$, which equals $1$ in the
   unconstrained case $\ell = 1$. The formal bounds `card_scaled_costlyProfile_le` and
   `fairAssignApprox_milp_calls_bound` use explicit bases $(2\ell/\epsilon)$ and $(6\ell/\epsilon)$
   valid for all $\ell \ge 1$.

4. **Informal introduction Theorem 1 vs. formal Theorem 5 (`main.tex:481–484` vs. `main.tex:732–738`, `arXiv:2107.09481`)**:
   The informal theorem in Section 1 (Theorem 1) states a $3$-approximation in general metric spaces and omits
   the dimension factor $d$ in the Euclidean runtime bound. The formal statement,
   Theorem 5 (`main.tex:732–738`), establishes a $(3 + \epsilon)$-approximation in general
   metric spaces and includes the linear factor $d$ in $\mathbb{R}^d$; our formalization matches
   Theorem 5 via `fptApproxMetric_spec` and `fptApproxEuclidean_spec`.

5. **Complexity model and Proposition 1 (`main.tex:604–607`, `arXiv:2107.09481`)**:
   Proposition 1 cites the classical Lenstra–Kannan–Frank–Tardos MILP running-time
   theorem. Our formalization proves all mathematical correctness, approximation, probability,
   integral-variable count (`fairLPIntegralVarCount`), flow-rounding (`edmondsKarpDense`),
   MILP-call (`fairAssignApprox_milp_calls_bound`), and candidate-list size bounds
   (`metricCandidateSetsPMF_length_asymptotic`, `euclideanCandidateSetsPMF_length_asymptotic`)
   unconditionally under standard Lean axioms, without formalizing a Turing-machine time-complexity
   model.
