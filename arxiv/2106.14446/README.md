# Approximately Envy-Free Budget-Feasible Allocation (`arXiv:2106.14446`)

Lean 4 formalization of Jiarui Gan, Bo Li, and Xiaowei Wu, *"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`).

## Source & Attribution

- **Title**: *Approximately Envy-Free Budget-Feasible Allocation*
- **Author(s)**: Jiarui Gan, Bo Li, Xiaowei Wu
- **Copyright**: Copyright © 2021 Jiarui Gan, Bo Li, Xiaowei Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14446 (`arXiv:2106.14446v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) for explicit polynomial-time operation-count bounds on Algorithms 1–4.
- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic` (`BundleAllocation`, `AdditiveValuation`, `MonotoneValuation.IsEF1`, `BundleAllocation.giveGood`, `BundleAllocation.relabel`, `BundleAllocation.allAssignments`).
- `CslibFrontier.GameTheory.FairDivision.Indivisible.NashWelfare` (`AdditiveValuation.posAgents`, `AdditiveValuation.nashProduct`).

## Modules & Formalized Results

Entrypoint module: `Papers/arxiv_2106_14446.lean` (re-exporting all six submodules under `namespace Papers.arxiv_2106_14446`).

| Paper item (`main.tex`) | Module | Lean declaration |
|---|---|---|
| Section 2: Problem instance, budget feasibility, tightness, charity | `Defs.lean` | `BudgetInstance`, `charity`, `bundlePlus`, `BudgetInstance.IsBudgetFeasible`, `BudgetInstance.IsTight` |
| Definition 2.1 ($\alpha$-EF) (`L222–229`) | `Defs.lean` | `BudgetInstance.IsAlphaEF`, `BudgetInstance.IsEF` |
| Definition 2.2 ($\alpha$-EF1) (`L235–241`) | `Defs.lean` | `BudgetInstance.IsAlphaEF1`, `BudgetInstance.IsEF1`, `BudgetInstance.IsEF1.toCslibEF1` |
| Section 3: Table 1 (`L256–268`) | `Examples.lean` | `warmUpInstance1`, `warmUpInstance1_stop_not_ef1`, `warmUpInstance1_continue_not_ef1` |
| Section 3: Density-greedy algorithm & Table 2 (`L272–304`) | `Examples.lean` | `BudgetInstance.densityGreedyAlg`, `warmUpInstance2`, `densityGreedyAlg_warmUpInstance2`, `densityGreedyAlg_not_alphaEF1` |
| Algorithm 1 (`L316–360`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1Timed`, `.computeHalfEF1`, `.computeHalfEF1GeneralTimed`, `.computeHalfEF1General` |
| Algorithm 2 (`L363–389`) | `TryFit.lean` | `BudgetInstance.tryFitLoop`, `.tryFitTimed`, `.tryFit`, `.tryFitTimed_time_le` |
| Invariant 4.1 (Level invariant, `L400–402`) | `TryFit.lean` | `LevelInvariant`, `largestAtLevel` |
| Invariant 4.2 (Size invariant, `L404–406`) | `TryFit.lean` | `BudgetInstance.SizeInvariantAt`, `BudgetInstance.SizeInvariant` |
| Definition 4.1 (Feasible configuration, `L418–422`) | `Defs.lean` | `BudgetInstance.IsFeasibleConfig` |
| Lemma 4.2 (`L424–438`) | `TryFit.lean` | `BudgetInstance.tryFit_maintains_invariants` |
| Lemma 4.3 (`L440–458`) | `TryFit.lean` | `BudgetInstance.tryFit_isSome_iff_isFeasibleConfig` |
| Theorem 4.4 (`L465–467`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1_isHalfEF1`, `BudgetInstance.computeHalfEF1General_isHalfEF1` |
| Lemma 4.5 (`L478–486`) | `HalfEF1.lean` | `BudgetInstance.alg1_active_finalize_bound` |
| Lemma 4.6 (`L489–578`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1_agents_halfEF1` |
| Claim 4.1 (`L497–527`) | `HalfEF1.lean` | `BudgetInstance.alg1_active_ef1` |
| Lemma 4.7 (`L583–605`) | `Defs.lean` | `BudgetInstance.exists_erase_val_le_of_dense_prefix_gt` |
| Lemma 4.8 (`L608–626`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1_charity_ef1` |
| Section 4.3: Table 3 tightness (`L629–650`) | `Examples.lean` | `tightApproxInstance`, `computeHalfEF1_tightApprox`, `computeHalfEF1_approx_tight` |
| Algorithm 3 (`L663–691`) | `SpecialSettings.lean` | `BudgetInstance.uniformBudgetTimed`, `.uniformBudgetAlg`, `.uniformBudgetTimed_time_le` |
| Theorem 5.1 (`L694–717`) | `SpecialSettings.lean` | `BudgetInstance.uniformBudgetAlg_isEF1` |
| Algorithm 4 (`L731–749`) | `SpecialSettings.lean` | `BudgetInstance.twoAgentsTimed`, `.twoAgentsAlg`, `.twoAgentsLiteralAlg` |
| Theorem 5.2 (`L752–807`) | `SpecialSettings.lean` | `BudgetInstance.twoAgentsAlg_isEF1` (and disproof `twoAgentsLiteralAlg_not_ef1`) |
| Theorem 6.1 (`L826–848`) | `HalfEF1.lean` | `BudgetInstance.computeHalfEF1_isAlmostEF1`, `.computeHalfEF1_isAlmostEF1_minBudgetRatio`, `.computeHalfEF1General_isAlmostEF1` |
| Section 6.2: Existence of budget-feasible MNW | `NashWelfare.lean` | `BudgetInstance.IsBudgetMaxNashWelfare`, `.exists_isBudgetMaxNashWelfare` |
| Theorem 6.2 (`L863–1003`) | `NashWelfare.lean` | `BudgetInstance.isBudgetMaxNashWelfare_isAlmostEF1`, `.isBudgetMaxNashWelfare_isAlmostEF1_minBudgetRatio`, `.fullNashProduct_max_isAlmostEF1` |
| Claim 6.1 (`L890–903`) | `NashWelfare.lean` | `BudgetInstance.minValRemoval_single_val_ge` |
| Claim 6.2 (`L944–965`) | `NashWelfare.lean` | `BudgetInstance.exists_minimal_subset_threshold` |
| Non-degenerate joint-hypothesis witnesses | `Examples.lean` | `witness_thm44_thm61`, `witness_thm51`, `witness_thm52`, `witness_thm62` |

## Formalization Notes

1. **Algorithm 4 Line 741 (`argmin` vs `argmax`) (`main.tex:741`, `arXiv:2106.14446`)**:
   In Algorithm 4, Line 741 prints $X_1 \leftarrow \arg\min_{X \in \{X'_1, X'_2\}} v(X)$ (breaking ties by smaller size), whereas the accompanying proof of Theorem 5.2 (`main.tex:768, 783, 791`) uses $v(X_1) = v(X'_1) \ge v(X'_2)$, corresponding to $\arg\max$ with the same smaller-size tie-breaker (so the remaining bundle $X'_2$ has larger size and remains tight for charity items). Under literal `argmin`, Algorithm 4 can fail to return an EF1 allocation: we formalize the literal variant as `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsLiteralAlg` and prove `Papers.arxiv_2106_14446.twoAgentsLiteralAlg_not_ef1` on the explicit 2-agent, 4-item instance `twoAgentsCounterexample` ($B = (9, 12)$, $s = (1, 3, 1, 7)$, $v = (26, 30, 9, 26)$, with strictly distinct densities and Phase-1 values), where literal Algorithm 4 outputs $X_1 = \{1\}$ ($v = 30$) and $X_2 = \{0, 2, 3\}$ ($s = 9 \le B_1$) and removing any single item from $X_2$ leaves value at least $35 > 30$. Replacing `argmin` with `argmax` (retaining smaller-size tie-breaking) yields `Papers.arxiv_2106_14446.BudgetInstance.twoAgentsAlg`, for which Theorem 5.2 (`Papers.arxiv_2106_14446.BudgetInstance.twoAgentsAlg_isEF1`) holds in full generality (and succeeds on `twoAgentsCounterexample`, verified by `witness_thm52`).

2. **Proof-level refinements (statements unchanged)**:
   - *Section 4 (`main.tex:549, 552`)*: In Lemma 4.6, rather than relying on the intermediate assertions that items added later to $\overline{X}_j \setminus X_{j'}$ are no denser than every item in $X_i$ or that $l(j') > l(i)$ implies $s(X_{j'}) > B_i$ when $\overline{X}_j = X_{j'}$, the Lean proof directly applies Lemma 4.7 (`exists_erase_val_le_of_dense_prefix_gt`) to the suffix $T \setminus P$ via the maintained density-blocking invariant together with the multiset-replacement feasibility lemma `isFeasibleSizes_update_of_le`.
   - *Section 6.2 (`main.tex:858–860, 869, 983`)*: Theorem 6.2 (`isBudgetMaxNashWelfare_isAlmostEF1`) is proved unconditionally under standard Lean axioms for all $\kappa > 0$ without invoking an external bound for $k < 6$: `case2_product_gt_one` verifies the strict product increase for all $k > 4$, while $1 - 4/k \le 0$ for $k \le 4$. To ensure $s(\Delta(Y)) \le s(Y) + B_j / k^4$ even in the presence of zero-value items, `minValRemoval` selects a removal subset minimizing $(v(\Delta), |\Delta|)$ lexicographically. Following `CslibFrontier`, `IsBudgetMaxNashWelfare` uses standard two-stage lexicographic maximization of `(posAgents.card, nashProduct)` to handle zero-product degenerate instances cleanly, with `fullNashProduct_max_isAlmostEF1` as an immediate corollary whenever the literal full Nash product is strictly positive.
   - *Runtime accounting*: Explicit polynomial operation-count bounds are formalized via `Cslib.Algorithms.Lean.TimeM ℕ` across Algorithms 1–4.
