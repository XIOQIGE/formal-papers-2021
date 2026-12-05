# On-Line Policy Iteration for Infinite Horizon Dynamic Programming (`arXiv:2106.00746v1`)

## Source & Attribution

- **Title**: *On-Line Policy Iteration for Infinite Horizon Dynamic Programming*
- **Author(s)**: Dimitri Bertsekas
- **Copyright**: Copyright © 2021 Dimitri Bertsekas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00746 (`arXiv:2106.00746v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, intermediate propositions, counterexample verifications, and probabilistic convergence theorems from `Simplified_Rollout_and_Pi.tex` (`arXiv:2106.00746v1`, Sections 1 and 2, Subsections 2.1–2.3) are formalized in Lean 4 inside `namespace Papers.arxiv_2106_00746` and verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 3 ("Concluding Remarks") contains informal outlook discussion on multi-step lookahead, value/policy approximations, adaptive control, and stochastic shortest path extensions with no numbered theorems or proofs.

The formalization builds directly on canonical finite-state discounted MDP operators (`PaperLib.Probability.Control.BellmanDuality`) and canonical discrete-time Markov chain trajectory measures (`TauCeti.Probability.Process.MarkovChain`).

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_00746/BellmanOperators.lean` | Section 1 (Eqs. 1.1–1.8) | `policyBellmanOp`, `optBellmanOp`, `policyCost`, `nonstationaryCost`, `optCost`, `policyBellmanOp_policyCost`, `optBellmanOp_optCost`, `optBellmanOp_optCost_iff`, `optBellmanOp_policyCost_iff`, `IsClassicalPI`, `IsClassicalPI.finite_convergence_optimal` |
| `Papers/arxiv_2106_00746/OnlinePolicyIteration.lean` | Section 2 & Subsection 2.1 (Eqs. 2.1–2.5, Props. 2.1–2.2) | `qFactor`, `IsOnlinePIUpdate`, `IsOnlinePISequence`, `IsOnlinePISequence.policyCost_succ_le`, `IsOnlinePISequence.policyCost_succ_lt`, `IsLocallyOptimalOver`, `isLocallyOptimalOver_iff_bellman`, `IsInvariantSet`, `infVisited`, `IsOnlinePISequence.finite_convergence_and_local_optimality`, `onlinePILaw`, `ae_locally_optimal_and_invariant`, `ae_isOptimalPolicy_of_no_proper_invariant` |
| `Papers/arxiv_2106_00746/CounterexampleAndExploration.lean` | Subsections 2.2–2.3 | `counterexampleTrans`, `counterexampleCost`, `counterexampleOptPolicy`, `counterexampleSuboptPolicy`, `counterexample_optCost_eq_zero`, `counterexample_subopt_cost`, `counterexample_strictly_suboptimal`, `counterexample_locally_optimal_and_invariant`, `counterexample_onlinePI_oscillates`, `IsExplorationPIUpdate`, `IsExplorationPISequence`, `IsExplorationPISequence.finite_convergence_optimal_of_infVisited_univ`, `explorationPILaw`, `ae_exploration_finite_convergence_optimal` |
| `Papers/arxiv_2106_00746.lean` | Umbrella export | Re-exports all three submodules |
| `## Formalization Notes` | Formalization notes | `None.` |

## Verification

Verified on Lean `v4.36.0` (`Papers.arxiv_2106_00746`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_00746'
lake exe axioms --module 'Papers.arxiv_2106_00746'
```
