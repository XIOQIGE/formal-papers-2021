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

public import Papers.arxiv_2105_03636.BeamformingOptimization.MRTReduction
public import Papers.arxiv_2105_03636.BeamformingOptimization.RankOneLifting
public import Papers.arxiv_2105_03636.BeamformingOptimization.SampledSDR

/-!
# Beamforming Optimization, Rank-One Lifting, and Semidefinite Relaxation

This module re-exports under standard Lean axioms the robust worst-case expected signal-to-noise
ratio (SNR) maximization framework ("RIS to compensate flight effects", RiFe) for UAV-mounted
reconfigurable intelligent surface (RIS) communications in `arXiv:2105.03636v1`.

## Main submodules

- `Papers.arxiv_2105_03636.BeamformingOptimization.MRTReduction`: differential array-response
  correlation bridge (`phiT_sub_phiR_eq_tildePhi`, `star_aT_mul_aR_eq_tildeA`), expected
  received SNR under Gaussian orientation perturbations (`bsBeamformingGain`, `expectedSNR`,
  `integrable_snr`, `expectedSNR_diagonal_eq_quadratic`,
  `expectedSNR_diagonal_eq_const_mul_reducedObj`), maximum
  ratio transmission (MRT) precoder optimality (`IsFeasiblePrecoder`, `mrtPrecoder`,
  `expectedSNR_le_mrtPrecoder`, `worstCaseExpectedSNR_le_mrtPrecoder`), and canonical bridges to
  `ProbabilityTheory.mrtBeamformer` and `ProbabilityTheory.mrtProjectedGain`.
- `Papers.arxiv_2105_03636.BeamformingOptimization.RankOneLifting`: RIS-only worst-case objective
  reduction from Problem $P_1$ to Problem $P_{\mathrm{FD}}$ (`risObjectiveVec`,
  `worstCaseRISObjVec`, `sup_p1_eq_const_mul_sup_pFD`, `sup_p1_eq_const_mul_sup_pFD_geom`),
  lifted matrix trace objective (`risObjectiveMat`, `risObjectiveMat_eq_hermTraceInner_div`),
  outer-product lifting `liftRISVec`, spectral rank-one decomposition
  (`exists_eq_liftRISVec_of_posSemidef_of_rank_le_one`), exact bijective image characterizations
  (`sdrFeasible_inter_rank_le_one_eq_image_liftRISVec`,
  `sdrFeasible_inter_rank_eq_one_eq_image_liftRISVec`), and exact optimal-value agreement at rank
  at most $1$ and rank $1$ (`sup_pFD_eq_sup_rankLeOneLifting`, `sup_pFD_eq_sup_rankOneLifting`).
- `Papers.arxiv_2105_03636.BeamformingOptimization.SampledSDR`: Monte Carlo sampled worst-case
  RIS and SDR objectives (`sampledWorstObjVec`, `sampledWorstObjSDR`), convexity, closedness, and
  compactness of the SDR spectrahedron and passive RIS constraint set (`convex_sdrFeasible`,
  `isCompact_sdrFeasible`, `isCompact_passiveRISVec`), concavity and global optimizer attainment
  (`concaveOn_sampledWorstObjSDR`, `exists_isMaxOn_sdrFeasible`, `exists_isMaxOn_passiveRISVec`),
  SDR upper bound (`sampledWorstObjVec_le_sSup_sdr`, `sSup_sampledWorstObjVec_le_sSup_sdr`), and
  zero-gap tightness under rank-$\le 1$ and rank-$1$ attainment
  (`exists_optimal_passiveRISVec_of_rank_le_one`,
  `sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_le_one`,
  `exists_optimal_passiveRISVec_of_rank_eq_one`,
  `sSup_sampledWorstObjVec_eq_sSup_sdr_of_rank_eq_one`).

## Source correspondence

- Section III (`main.tex:207`): canonical RIS-relative spherical elevation and azimuth maps
  `relElevation q` and `relAzimuth q`.
- Section IV.A (``, lines 380–398, `\eqref{eq:snr_2}` and Problem `P_1`
  ``): expected SNR objective, passive diagonal RIS constraint, and BS transmit power
  budget.
- Section IV.B (``, lines 402–483, `\eqref{eq:espectation_final}`,
  `\eqref{eq:MRT}`, Problem `P_FD` ``, `\eqref{eq:P_optim_Thetab_1}`,
  Problem `P_FD_SDR` ``, and Algorithm `\ref{alg:FD_Alg}`): BS array gain,
  expectation factorization, MRT optimality, RIS-only reformulation, semidefinite lifting, spectral
  rank-one equivalence, Monte Carlo sampled SDR relaxation, and global optimizer attainment.

## Formalization Notes

None in Section IV.
-/
