# Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks

Formalization in Lean 4 of Bassel Al Homssi and Akram Al-Hourani, *Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks* (`arXiv:2110.06649v1`, DOI: `10.1109/LWC.2022.3143498`).

## Source & Attribution

- **Title**: *Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks*
- **Author(s)**: Bassel Al Homssi, Akram Al-Hourani
- **Copyright**: Copyright © 2021 Bassel Al Homssi, Akram Al-Hourani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06649 (`arXiv:2110.06649v1`); DOI: https://doi.org/10.1109/LWC.2022.3143498; arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All definitions and theorems live inside `namespace Papers.arxiv_2110_06649` and compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or megatheorems.

- The analytical model in Section II.C (Equation (12)) and Appendix B (Equation (20)) replaces the random aggregate interference $I$ by its analytical mean $\bar{I}$ (`avgInterference`) when evaluating the SINR exceedence integral; the formalization faithfully captures both the mean-interference equivalence `sinr_gt_iff_excessGain_gt` and the resulting integral coverage formula `coverageProb`, while Appendix A (`campbell_averageInterference_eq`) rigorously derives $\bar{I}$ from Campbell's theorem for a marked Poisson point process.
- Numerical optimization curves and Monte-Carlo simulation plots (Figures 2–6, Section IV) are analytic/empirical validations rather than mathematical theorems; the mathematical existence statements for Equations (14)–(16), horizon-saturation behavior, SINR threshold antitonicity, Walker latitude band bounds, and the Table I concrete parameter check are formalized directly.

## Module Map

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [Geometry.lean](Papers/arxiv_2110_06649/Geometry.lean) | Sec. II.A, Fig. 1, Eqs. (1)–(4), App. A | `orbitRatio`, `horizonBeamwidth`, `deviceEquivBeamwidth`, `effectiveBeamwidth`, `effectiveBeamwidth_occlusion_limited`, `effectiveBeamwidth_satellite_limited`, `effectiveBeamwidth_device_limited`, `maxZenithAngle`, `maxZenithAngle_branch_eq_at_horizon`, `continuousOn_maxZenithAngle`, `slantDistSq`, `norm_sq_sat_sub_user_eq_slantDistSq`, `effectiveFootprint`, `sphericalCapArea_eq_integral`, `contactAngleCDF`, `contactAnglePDF`, `hasDerivAt_contactAngleCDF`, `integral_contactAnglePDF` |
| [Channel.lean](Papers/arxiv_2110_06649/Channel.lean) | Sec. II.B, Eqs. (5)–(8), (11), (13) | `freeSpacePathGain`, `receivedPower`, `losProb`, `nlosProb`, `losProb_add_nlosProb`, `dbToLinearFactor`, `excessGainDbMeasure`, `isProbabilityMeasure_excessGainDbMeasure`, `excessGainMean`, `integral_linearExcessGain_eq_excessGainMean`, `excessGainCDF`, `measureReal_excessGain_le_eq_excessGainCDF` |
| [Coverage.lean](Papers/arxiv_2110_06649/Coverage.lean) | Sec. II.C, Apps. A & B, Eqs. (9)–(10), (12), (17)–(20) | `avgInterference`, `continuousOn_avgInterference_of_lt`, `campbell_averageInterference_eq`, `sinr`, `excessGainThreshold`, `sinr_gt_iff_excessGain_gt`, `coverageProb`, `coverageProb_eq_integral_one_sub`, `coverageProb_eq_expectation_survival`, `coverageProb_nonneg`, `coverageProb_le_availability`, `coverageProb_le_one` |
| [Optimization.lean](Papers/arxiv_2110_06649/Optimization.lean) | Sec. III, Eqs. (14)–(16), Table I, Sec. IV | `coverageProb_eq_coverageProb_horizon_of_ge`, `coverageProb_le_maxOn_subhorizon_of_nonneg`, `continuousOn_coverageProb_prod_of_lt`, `continuousOn_coverageProb_altitude`, `continuousOn_coverageProb_beamwidth`, `exists_optimalAltitude`, `exists_optimalBeamwidth`, `exists_jointOptimal`, `jointOptimal_ge_single_altitude`, `jointOptimal_ge_single_beamwidth`, `coverageProb_antitone_gamma`, `abs_latitude_sub_le_maxZenithAngle`, `walker_latitude_window_bound`, `tableI_joint_realization` |
