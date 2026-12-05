# Weighted Random Sampling on GPUs (`arXiv:2106.12270`)

## Source & Attribution

- **Title**: *Weighted Random Sampling on GPUs*
- **Author(s)**: Hans-Peter Lehmann, Lorenz Hübschle-Schneider, Peter Sanders
- **Copyright**: Copyright © 2021 Hans-Peter Lehmann, Lorenz Hübschle-Schneider, Peter Sanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12270v1 (`arXiv:2106.12270v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the data structures, algorithms, and mathematical correctness theorems from
Lehmann, Hübschle-Schneider, and Sanders, *Weighted Random Sampling on GPUs* (`arXiv:2106.12270`),
checked unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The formalization covers all algorithmic and mathematical results in Sections 1–5 of the report:

- **Alias Tables, Walker Sampling, and Vose's Construction** (§1, §2.2, `main.tex:96–125`):
  discrete and continuous `(0, 1]` Lebesgue-measure exactness of Walker's `O(1)` alias-table
  sampling, plus Vose's linear-time `O(N)` worklist construction proving existence of a valid alias
  table for every discrete distribution on `Fin N` (`N ≥ 1`).
- **Partial `p`-ary Search** (§4.1, Algorithm 1, `main.tex:132–164`): Phase-1 synchronous range
  narrowing against extreme batch keys, exact interval-width contraction (including plain `p`-ary
  `1 / (p - 1)` reduction), exact agreement with full-range binary search for every thread, and
  Phase-2 query complexity via `CslibFrontier.Algorithms.Lean.Query.BinarySearch`.
- **Parallel PSA Prefix-Sum Splitting and Packing** (§2.2, §4.2, `main.tex:124, 167–178, 213`):
  strict monotonicity of the prefix-sum balance function via `TauCeti.prefixSum`, uniqueness of
  balanced splits, exact equivalence between binary-search splitting and sequential PSA state,
  independent parallel section packing validity, and a constructive proof of Footnote 1
  (`main.tex:213`) showing adjacent split sections can write overlapping output index ranges.
- **Chunked Shared-Memory Packing and PSA+** (§2.2, §4.2–§4.3, Algorithm 2, `main.tex:124,
  179–210, 215–216`): Algorithm 2 (`copyChunks` with the `2/3` refill rule, `packUntilChunkEnd`,
  and `chunkedPack`) proved to terminate and produce the exact same state and valid alias table as
  unchunked PSA packing, together with PSA+ greedy local pre-packing average-weight preservation
  and two-stage merge validity.
- **Sectioned Batched Alias-Table Sampling** (§5, `main.tex:218–229`): recursive binary partition
  trees (`SectionTree`) splitting `M` samples via `Binomial(M, |S_L| / (|S_L| + |S_R|))` deviates
  (Algorithm R), proved via `CslibFrontier.Probability.IID` and
  `Mathlib.Probability.Distributions.Binomial` to reproduce the exact multiset law of `M` i.i.d.
  draws from the weighted distribution `w_i / W`.

**Scope note:** Section 6 (`main.tex:230–361`) consists of empirical GPU/CPU throughput, latency,
and power consumption measurements (RTX 2080, GTX 1650S, Tesla V100, AMD/Intel CPUs), and
Section 5 (`main.tex:222`) includes a heuristic implementation remark on approximating binomial
deviates by normal deviates for `N ≫ 30`; those hardware benchmarks and heuristic approximations
are outside the formal proof scope.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2106_12270` and are re-exported by
`Papers/arxiv_2106_12270.lean`.

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_12270/AliasTable.lean` | §1, §2.2 (`main.tex:96–125`) | `AliasTable`, `AliasTable.IsValidFor`, `weightedPMF`, `AliasTable.walkerSamplePMF_eq_weightedPMF`, `AliasTable.volume_walkerSampleOfUnit_eq`, `voseConstruct`, `voseConstruct_valid`, `voseConstruct_steps_le`, `exists_aliasTable`, `aliasTable_nonvacuity_witness` |
| `Papers/arxiv_2106_12270/PartialParySearch.lean` | §4.1, Algorithm 1 (`main.tex:132–164`) | `PivotState`, `rangeBinarySearch`, `partialParyStep`, `partialParyPhase`, `partialParySearch`, `partialParyStep_preserves_target`, `partialParyStep_width_le`, `partialParyStep_plain_pary_width_le`, `partialParySearch_eq_rangeBinarySearch`, `partialParySearch_spec`, `partialParySearch_phase2_queries_le`, `literal_alg1_binarySearch_loop_vacuous`, `partialParySearch_nonvacuity_witness` |
| `Papers/arxiv_2106_12270/ParallelPack.lean` | §2.2, §4.2 (`main.tex:124, 167–178, 213`) | `LightHeavyPartition`, `PackState`, `IsValidSplit`, `LightHeavyPartition.splitWeightSum_strictMono`, `IsValidSplit.unique`, `psaSplitBySearch_eq_psaStateAfter`, `psaPackFrom_full_valid`, `parallelPack_valid`, `applyWrites_comm`, `psaSectionWrites_nodup_rows`, `parallelPack_sections_disjoint_rows`, `split_sections_overlapping_output_indices` |
| `Papers/arxiv_2106_12270/ChunkedPack.lean` | §2.2, §4.2–§4.3, Algorithm 2 (`main.tex:124, 179–210, 215–216`) | `ChunkCursor`, `copyChunks`, `packUntilChunkEnd`, `chunkedPack`, `hasLoadedChunk_copyChunks`, `chunkedPack_eq_psaPackFrom`, `parallelChunkedPack_valid`, `greedyPackLocal`, `greedyPackLocal_preserves_average`, `greedyPackLocal_exhausts`, `psaPlusMerge`, `psaPlusMerge_valid`, `chunkedPack_and_psaPlus_nonvacuity_witness` |
| `Papers/arxiv_2106_12270/SectionedSampling.lean` | §5 (`main.tex:218–229`) | `binomialPMF`, `binomialPMF_apply`, `binomialPMF_eq_binomial_singleton`, `iidBag`, `mixPMF`, `binomialSplitBag_eq_iidBag_mixPMF`, `uniformOfFinset_union_eq_mixPMF`, `SectionTree`, `AliasTable.treeSectionedSample`, `AliasTable.treeSectionedSample_eq_weighted_iidBag`, `AliasTable.treeSectionedSample_one_apply`, `sectionedSampling_nonvacuity_witness` |

## Upstream Libraries Used

- **Mathlib**: `Mathlib.Probability.ProbabilityMassFunction.Constructions`,
  `Mathlib.Probability.Distributions.Binomial`, `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`,
  `Mathlib.Algebra.Order.Floor.Defs`.
- **TauCeti**: `TauCeti.Algebra.BigOperators.Finset.PartialSum` (`TauCeti.prefixSum`).
- **Cslib / CslibFrontier**: `Cslib.Probability.PMF` (`uniformOfFintype`, `uniformOfFinset`),
  `CslibFrontier.Probability.IID` (`Cslib.Probability.PMF.iid`),
  `CslibFrontier.Probability.PMF.Uniform`, and
  `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`Cslib.Algorithms.Lean.lowerBound`,
  `Cslib.Query.lowerBoundQ`, `Cslib.Query.countQueries_lowerBoundQ_le`).

## Formalization Notes

- **Algorithm 1 (`alg:partialParySearch`, `main.tex:141–162`, `arXiv:2106.12270`)**:
  In the pseudocode for `binarySearch` (`main.tex:141`), the loop condition is printed as
  `while a - b > 1 do` with initial range `(a, b) := (0, N)` (`main.tex:148`). Whenever `a ≤ b`,
  the integer condition `a - b > 1` is never satisfied, as recorded by
  `Papers.arxiv_2106_12270.literal_alg1_binarySearch_loop_vacuous`. In addition, the pseudocode
  mixes 1-based list notation `⟨l_1, ..., l_N⟩`, `⟨x_1, ..., x_p⟩` (`main.tex:139, 147`) with
  0-based pivot indexing `x_0` and `s_t := a + t · (b - a) / (p - 1)` (`main.tex:153–154`). Our
  formalization adopts uniform 0-based `Fin N` and `Fin p` indexing on the half-open search
  interval `[a, b)`, delegating Phase 2 directly to `Cslib.Algorithms.Lean.lowerBound` (looping
  while `a < b`), where the branch `if l_s > x then b := s else a := s + 1` locates the exact
  upper-bound index for every key.
