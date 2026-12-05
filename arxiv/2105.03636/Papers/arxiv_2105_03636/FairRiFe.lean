module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.FairRiFe.Construction
public import Papers.arxiv_2105_03636.FairRiFe.RankOneExtraction
public import Papers.arxiv_2105_03636.FairRiFe.MulticastAndBenchmark

/-!
# Closed-Form Fair-RiFe Configuration, Rank-One Extraction, Multicast Rate, and Benchmark Geometry

Umbrella module re-exporting the closed-form Fair-RiFe configuration, spectral and Gaussian
randomization extraction, worst-case multicast rate, and Table I simulation benchmark of
`arXiv:2105.03636v1` under standard Lean axioms across three specialized leaf modules:

- `Papers.arxiv_2105_03636.FairRiFe.Construction`: sum-of-distances normalization factor
  $\overline{\lambda}$ and simplex weights (`fairLambdaBar`, `fairWeight`,
  `sum_fairWeight_eq_one`, `fairWeight_le_fairWeight_iff`), closed-form conjugate-correlation
  combination (`fairThetaBar`, `posSemidef_fairThetaBar`, `diag_fairThetaBar_eq_one`), Fair-RiFe
  and zero-variance Fair-agnostic specializations (`fairRiFeMatrix`, `fairAgnosticMatrix`,
  `fairAgnosticMatrix_eq_sum_vecMulVec`), and single-target rank-one exactness
  (`rank_fairRiFeMatrix_single_target_le_one`, `rank_fairRiFeMatrix_single_target_eq_one`).
- `Papers.arxiv_2105_03636.FairRiFe.RankOneExtraction`: principal-eigenvector rank-one
  reconstruction (`topEigenIndex`, `spectralRankOneVec`,
  `vecMulVec_spectralRankOneVec_eq_of_rank_le_one`), entrywise unit-modulus phase projection and
  passive-disc-projected principal-eigenvector RIS vector (`unitModulusPhaseProj`,
  `principalEigenRISVec`, `isPassiveRISVec_principalEigenRISVec`,
  `vecMulVec_principalEigenRISVec_eq_of_rank_le_one`), Hermitian square-root covariance
  factorization for Gaussian randomization (`posSemidefSqrt`, `posSemidefSqrt_mul_conjTranspose`,
  `exists_mul_conjTranspose_eq_of_posSemidef`, `mul_one_mul_conjTranspose`, `gaussianRandRISVec`,
  `isPassiveRISVec_gaussianRandRISVec`), and inverse path-loss weight monotonicity
  (`fairWeight_le_fairWeight_iff_beta2`).
- `Papers.arxiv_2105_03636.FairRiFe.MulticastAndBenchmark`: continuous-area and finite-sample
  worst-case multicast rates (`multicastRate`, `multicastRateFinset`,
  `multicastRateFinset_eq_multicastRate`, `multicastRate_nonneg`, `multicastRate_le_of_mem`,
  `multicastRate_lt_multicastRate_of_sInf_lt`, `multicastRate_anti_set`), and concrete 16-antenna
  BS, $10 \times 10$ half-wavelength planar RIS, 30 GHz air-to-ground configuration witnessing
  joint satisfiability (`tableOneQ`, `tableOneCBar`, `tableOneFairRiFe`,
  `tableOne_joint_satisfiability`).

## Source correspondence

- Section IV.B (``, Algorithm `\ref{alg:FD_Alg}`): rank-one
  projection via eigenvalue decomposition and Gaussian randomization (`RankOneExtraction`).
- Section V (``, `\eqref{eq:Theta_bar_heur}`–`\eqref{eq:Theta_bar_heur2}`,
  Algorithm `\ref{alg:FD_Alg_Heur}`): closed-form Fair-RiFe weights and matrix construction
  (`Construction`, `fairWeight_le_fairWeight_iff_beta2`).
- Section VI & Table I (``, ``,
  `\eqref{eq:multicast_rate}`): default 3D air-to-ground simulation geometry, worst-case multicast
  rate metric, and perturbation-agnostic Fair-RiFe baseline (`MulticastAndBenchmark`,
  `Construction`).

## Formalization Notes

None.
-/
