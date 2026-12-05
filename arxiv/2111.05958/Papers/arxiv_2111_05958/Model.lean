module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_05958.Model.Absorbing
public import Papers.arxiv_2111_05958.Model.Basic

/-!
# Dynamic Model Umbrella: States, Lazy Random Walks, and Absorbing Chains

Re-exports the Section 2 dynamic model modules of Steve Alpern and Li Zeng, *Social Distancing,
Gathering, Search Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`):

- `Papers.arxiv_2111_05958.Model.Basic`: single-agent and multi-agent lazy random walks on finite
  simple graphs, populations, social distancing, gathering, and coalescing sticky walks.
- `Papers.arxiv_2111_05958.Model.Absorbing`: fundamental-matrix absorption times, symmetry
  lumpability reductions, closed traps, and expected terminal absorption payoffs.

## Main declarations

- `Papers.arxiv_2111_05958.lazyRandomWalkKernel`,
  `Papers.arxiv_2111_05958.lrwStepProb`,
  `Papers.arxiv_2111_05958.IsSociallyDistanced`,
  `Papers.arxiv_2111_05958.IsGathered`,
  `Papers.arxiv_2111_05958.multiAgentKernel`,
  `Papers.arxiv_2111_05958.commonLRWKernel`,
  `Papers.arxiv_2111_05958.popDependentKernel`,
  `Papers.arxiv_2111_05958.stickyLRWKernel` (`Model.Basic`).
- `Papers.arxiv_2111_05958.fundamentalMatrix_mulVec_ones`,
  `Papers.arxiv_2111_05958.meanSetHittingTime_eq_of_submatrix`,
  `Papers.arxiv_2111_05958.meanSetHittingTime_eq_of_lumped`,
  `Papers.arxiv_2111_05958.meanSetHittingTime_eq_top_of_closed`,
  `Papers.arxiv_2111_05958.expectedAbsorptionPayoff`,
  `Papers.arxiv_2111_05958.expectedAbsorptionPayoff_eq_of_lumped` (`Model.Absorbing`).

## Source correspondence

- Section 2 (`name.tex` lines 238–365): `Model.Basic`, `Model.Absorbing`.

## Formalization Notes

See `Model.Absorbing` and `README.md#formalization-notes`.
-/

@[expose] public section
