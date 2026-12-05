# Two Metrics on Rooted Unordered Trees with Labels (`arXiv:2103.11553`)

## Formalization Notes

Source: Yue Wang, *Two Metrics on Rooted Unordered Trees with Labels*, `arXiv:2103.11553`
(`Two_metrics_on_trees.tex`).

None.

## Source & Attribution

- **Title**: *Two Metrics on Rooted Unordered Trees with Labels*
- **Author(s)**: Yue Wang
- **Copyright**: Copyright © 2021 Yue Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11553 (`arXiv:2103.11553`); DOI: https://doi.org/10.1186/s13015-022-00220-0; Algorithms Mol Biol 17, 13 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical constructions, metric proofs, complexity step counts,
partially ordered semimetric generalization, and worked tree examples of Yue Wang's paper
*Two Metrics on Rooted Unordered Trees with Labels* (`arXiv:2103.11553`, compiled from
`Two_metrics_on_trees.tex`).

All declarations live strictly in `namespace Papers.arxiv_2103_11553`, and every theorem is
proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
additional axioms or conjectures.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2103_11553/TreeCompletion.lean` | Sections 1, 3.1–3.2 | `CompleteBinaryTree`, `completeTree`, `orderedDist`, `orderedMetricSpace`, `dOT`, `dOT_eq_of_ge`, `TreeEquiv`, `UnorderedCompleteTree`, `orderedTreeEquiv_iff_treeEquiv_complete` |
| `Papers/arxiv_2103_11553/BestMatchMetric.lean` | Sections 4.1–4.3 | `equivTrees`, `bmDP`, `dBM`, `dBM_eq_bmDP`, `bmDP_nonneg`, `bmDP_comm`, `bmDP_eq_zero_iff`, `bmDP_triangle`, `UnorderedCompleteTree.bestMatchMetricSpace`, `bmDP_complete_eq_of_ge`, `binaryBmSteps_closed_form`, `karyBmSteps_closed_form` |
| `Papers/arxiv_2103_11553/LeftRegularMetric.lean` | Sections 5.1–5.2 | `levelLabels`, `labelString`, `labelString_injective`, `lexLtBool`, `leftRegularize`, `IsLeftRegular`, `treeEquiv_iff_leftRegularize_eq`, `dLR`, `UnorderedCompleteTree.leftRegularMetricSpace`, `bmDP_le_dLR`, `leftRegTotalWorstCaseSteps_eq`, `leftRegWorstCaseSteps_le` |
| `Papers/arxiv_2103_11553/PartiallyOrderedSemimetric.lean` | Section 6 | `LockedCompleteTree`, `LockedEquiv`, `PartiallyOrderedCompleteTree`, `ReducesTo`, `SemiEquiv`, `semiEquiv_not_transitive`, `no_metric_for_semiEquiv`, `bsmDP`, `dBMStar`, `dBMStar_eq_bsmDP`, `bsmDP_eq_zero_iff_semiEquiv`, `bsmDP_ofUnordered_eq_bmDP`, `bsmDP_ofOrdered_eq_orderedDist` |
| `Papers/arxiv_2103_11553/Examples.lean` | Figs. 2, 4–13; Table 1; Appendix | `figEqui_equivClass`, `table1_T1_T2`–`table1_T10_T11` (all 16 pairs), `dOT_T12_T13_level2`, `dOT_T12_T13_level3`, `dBM_T12_T13`, `dLR_T12_T13`, `dLR_depends_on_linearOrder`, `dBMStar_triangle_counterexample`, `appendix_step2_1`–`appendix_step2_4`, `dBM_treeTA_treeTS`, `dLR_treeTA_treeTS` |
| `Papers/arxiv_2103_11553.lean` | All | Public umbrella re-exporting the five modules above |

## Scope & Notes

- **Verified scope**: Every mathematical definition, metric axiom proof, equivalence-class
  characterization, completion-level invariance proof, step-count recurrence and closed form
  (including the `k`-ary best-match recurrence and the left-regular worst-case count), partially
  ordered semimetric theorem, concrete figure example, all 16 Table 1 entries for `\mathrm{D_{BM}}`
  and `\mathrm{D_{LR}}`, and the Appendix developmental-tree calculations are formalized and
  checked under the standard Lean axioms.
- **Comparative prior-work columns**: Table 1 of the paper also lists comparative numbers for two
  previously published external distances (`\mathrm{D_{BU}}` and `\mathrm{D_{ST}}`) from cited
  literature (Sections 1–2) alongside the paper's proposed metrics `\mathrm{D_{BM}}` and
  `\mathrm{D_{LR}}`; those external baseline algorithms are not separately implemented here.
- **Formalization notes**: See `## Formalization Notes` (`None.`).
