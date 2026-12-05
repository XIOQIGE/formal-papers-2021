# Content Delivery over Broadcast Erasure Channels with Distributed Random Cache (`arXiv:2105.00323v1`)

A Lean 4 formalization of **Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai**, *"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"* (arXiv metadata title: *"Index Coding Over Broadcast Erasure Channels"*, `arXiv:2105.00323v1`, *IEEE Journal on Selected Areas in Information Theory*, vol. 2, no. 4, pp. 1225–1238, Dec. 2021, `DOI: 10.1109/JSAIT.2021.3126622`).

---

## Formalization Notes

1. **Remark 2 (Section III.A, `arXiv:2105.00323v1`) — Boundary condition for strict enlargement**:
   - **Compiled statement**: Assuming $\delta_2 \ge \delta_1$, the final sentence of Remark 2 states that *"any side-information at the weaker receiver results in an outer-bound region that is strictly larger than the capacity region with no side-information at either receivers."*
   - **Boundary discrepancy**: When $\delta_1 = \delta_2 < 1$ and $\epsilon_1 = 1$, both receivers have the same channel erasure probability, so receiver $1$ is equally weak and has no side-information. In this boundary case, even full side-information at receiver $2$ ($\epsilon_2 = 0 < 1$) yields the region $\{0 \le R_1, R_2 \mid R_2 \le 1 - \delta_2,\; R_1 + R_2 \le 1 - \delta_1\} = \{0 \le R_1, R_2 \mid R_1 + R_2 \le 1 - \delta_1\}$, which coincides with the no-side-information region.
   - **Formalized counterexample (standard Lean axioms)**: `Papers.arxiv_2105_00323.remark2_boundary_counterexample` (`RateRegions.lean`) and `Papers.arxiv_2105_00323.remark_2_boundary_counterexample_operational` (`CapacityRegions.lean`) at $(\delta_1, \delta_2, \epsilon_1, \epsilon_2) = (1/2, 1/2, 1, 0)$.
   - **Adjusted formulation (standard Lean axioms)**: `Papers.arxiv_2105_00323.noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff` (`RateRegions.lean`) and `Papers.arxiv_2105_00323.remark_2_strict_enlargement_iff` (`CapacityRegions.lean`) establish that for $0 \le \delta_1 \le \delta_2 < 1$, $\epsilon_1 \in [0, 1]$, and $\epsilon_2 \in [0, 1)$, strict containment holds if and only if $\delta_1 < \delta_2 \lor \epsilon_1 < 1$. All main theorems (Theorems 1–4, Corollary 1, Lemma 1, Lemma 2) are unaffected.

2. **Receiver cache-index knowledge $(E_1, E_2)$ in block decoders (`Decoders.lean`)**:
   - In the formalization, the block decoder types (`NoCSITBlockDecoder`, `OneSidedDelayedCSITBlockDecoder`, and `DelayedCSITBlockDecoder` in `Papers/arxiv_2105_00323/Decoders.lean`) receive both cache-index masks `(e₁, e₂)` as arguments.
   - This reflects the paper's Section IV converse conditioning on global channel state and cache-index information $G^n = \{S^n, E^n\}$, as well as the packet-header / cache-index convention used in Remark 1 (stronger receiver emulating the weaker receiver's side-information), Section V (semi-blind and non-blind no-CSIT protocols), and Section VII Case C (non-blind DN protocol).
   - For all blind achievability protocols (Theorem 2 Cases A and B, Theorem 3, and Theorem 4), the constructed decoders ignore the opposite receiver's cache-index mask and depend only on the receiver's own local cache mask.

## Source & Attribution

- **Title**: *"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"* (arXiv metadata title: *"Index Coding Over Broadcast Erasure Channels"*)
- **Author(s)**: Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, Yi-Chun Lai
- **Copyright**: Copyright © 2021 Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, Yi-Chun Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00323 (`arXiv:2105.00323v1`); DOI: https://doi.org/10.1109/JSAIT.2021.3126622; *IEEE Journal on Selected Areas in Information Theory*, vol. 2, no. 4, pp. 1225–1238, Dec. 2021.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2105_00323.lean` and `Papers/arxiv_2105_00323/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Mathematical Overview

All declarations in this formalization live strictly inside `namespace Papers.arxiv_2105_00323` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper investigates content delivery (probabilistic index coding) over a two-user memoryless binary broadcast erasure channel with i.i.d. erasure probabilities $(\delta_1, \delta_2) \in [0, 1)^2$ and decentralized random cache placement where receiver $\mathsf{Rx}_i$ independently caches each bit of message $W_{\bar{i}}$ with probability $1 - \epsilon_i$ ($\epsilon_1, \epsilon_2 \in [0, 1]$). The formalization proves the complete operational capacity characterizations (both Shannon-entropy converses and finite-blocklength random $\mathbb{F}_2$ linear coding achievability with vanishing average block error probability) for the entire compiled source (`main.tex` and `Hetro_BIC.tex`):

1. **System Model, Causal Encoders, Block Decoders & Operational Capacity (Section II)**:
   - Binary erasure channel $Y_i[t] = S_i[t] X[t]$ (`erasureSymbol`, `blockErasureOutput`), decentralized random cache placement (`cachedMsg`, `uncachedMsg`, `cachedBitCount`, `uncachedBitCount`), global state/cache tuple $G^n = (S_1^n, S_2^n, E_1^{m_2}, E_2^{m_1})$ (`GlobalStateCache`), and product Bernoulli laws (`bernoulliBoolPMF`, `iidBernoulliPMF`, `globalStateCachePMF`, `jointChannelPMF`).
   - Full causal transmitter encoder hierarchy (`NoCSITBlindEncoder`, `NoCSITSemiBlindRx2Encoder`, `NoCSITSemiBlindRx1Encoder`, `NoCSITNonBlindEncoder`, `OneSidedDelayedCSITBlindEncoder`, `OneSidedDelayedCSITSemiBlindEncoder`, `OneSidedDelayedCSITSemiBlindRx1Encoder`, `OneSidedDelayedCSITNonBlindEncoder`, `DelayedCSITBlindEncoder`, `DelayedCSITSemiBlindRx2Encoder`, `DelayedCSITSemiBlindRx1Encoder`, `DelayedCSITNonBlindEncoder`) and block decoder hierarchy (`NoCSITBlockDecoder`, `OneSidedDelayedCSITBlockDecoder`, `DelayedCSITBlockDecoder`).
   - Exact operational achievability (`IsAchievable*`) requiring sequences of encoders and decoders with $(m_1(n)/n, m_2(n)/n) \to (R_1, R_2)$ and average block error probabilities $(\lambda_{1,n}, \lambda_{2,n}) \to (0, 0)$, and operational capacity regions (`operationalCapacity* := closure {R | IsAchievable* ... R}`), with operational time-sharing convexity (`TimeSharing.lean`).

2. **Converse Proofs & Conditional Entropy Calculus (Section IV, Appendix A, Lemma 1, Lemma 2)**:
   - Conditional Shannon entropy calculus on `InformationTheory.condEntropyRVReal` (`ConverseEntropyBase.lean`, `ConverseEntropy.lean`): Bernoulli erasure output entropy scaling, uncached bit entropy, virtual-channel coupling $Y_1[t] = (Y_2[t], \tilde{Y}_1[t])$, Appendix A chain inequality, and Fano's inequality.
   - Lemma 2 (`leakage_lemma_noCSIT`), finite-blocklength and asymptotic outer bounds $\mathbf{B1}$ and $\mathbf{B2}$, Theorem 1 converse (`converse_operationalCapacityNoCSITNonBlind`), delayed-CSIT leakage inequality (`leakage_lemma_delayedCSIT`), and Lemma 1 delayed-CSIT converse (`converse_operationalCapacityDelayedCSITNonBlind`, `lemma_1_delayedCSIT_outer_bound`).

3. **No-CSIT Operational Achievability & Capacity Equalities (Section V, Appendices B–C, Theorems 1, 3, 4, Corollary 1, Remarks 1–2)**:
   - Random $\mathbb{F}_2$ linear coding rank-failure bounds (`LinearCoding.lean`), Chebyshev tail concentration (`Concentration.lean`), single-user BEC achievability (`SingleUserBEC.lean`), and block concatenation (`BlockConcatenation.lean`).
   - Section V two-phase semi-blind protocol (`NoCSITProtocols.lean`, `NoCSITCapacity.lean`) proving Theorem 1 (`theorem_1_nonBlindNN_capacity`) and Corollary 1 (`corollary_1_semiBlindNN_capacity_rx2_weaker`, `corollary_1_semiBlindNN_capacity_rx1_weaker`).
   - Appendix B blind protocol proving Theorem 3 Cases 1 and 2 (`theorem_3_case1_blindNN_capacity`, `theorem_3_case2_symmetric_blindNN_capacity`).
   - Appendix C two-phase blind inner-bound protocol proving Theorem 4 (`theorem_4_blindNN_inner_bound`) and its $\delta_1 = 0$ tightness (`theorem_4_delta1_zero_tight`).
   - Remark 1 simplified region and $(4/11, 5/11)$ weaker-receiver-higher-rate benchmark (`remark_1_simplified_nonBlindNN_capacity`, `remark_1_weaker_receiver_higher_rate`), and Remark 2 with its sharp boundary condition and counterexample (`remark_2_no_side_info_at_weaker`, `remark_2_strict_enlargement_iff`, `remark_2_boundary_counterexample_operational`; see `## Formalization Notes`).

4. **Delayed-CSIT Operational Achievability & Capacity Equalities (Sections VI–VII, Theorem 2 Cases A, B, C)**:
   - Section VI homogeneous four-phase blind delayed-CSIT protocol (`DelayedCSITProtocols.lean`, `DelayedCSITCaseABase.lean`, `DelayedCSITCaseA.lean`) covering both Scenario 1 ($\epsilon \le \delta$) and Scenario 2 ($\epsilon > \delta$) and proving Theorem 2 Case A (`theorem_2_caseA_symmetric_blindDD_capacity`).
   - Section VII (`Hetro_BIC.tex`) heterogeneous ARQ + random linear fountain coding with interference alignment (`DelayedCSITCaseB.lean`) proving Theorem 2 Case B (`theorem_2_caseB_oneSided_semiBlindDN_capacity`, `theorem_2_caseB_global_semiBlindDD_capacity`, `theorem_2_caseB_oneSided_blindDN_capacity`).
   - Section VII (`Hetro_BIC.tex`) heterogeneous four-phase double pre-encoding protocol (`DelayedCSITCaseCBase.lean`, `DelayedCSITCaseC.lean`) proving Theorem 2 Case C (`theorem_2_caseC_oneSided_nonBlindDN_capacity`, `delayedCSITNonBlind_capacity`).

---

## Section-to-Module Mapping

| Compiled TeX Section | Formalization Module(s) | Main Lean Declarations (in `Papers.arxiv_2105_00323`) |
|:--- |:--- |:--- |
| **Section II**: Problem Formulation | `Defs.lean`, `Encoders.lean`, `Decoders.lean`, `Operational.lean` | `erasureSymbol`, `blockErasureOutput`, `cachedMsg`, `uncachedMsg`, `GlobalStateCache`, `bernoulliBoolPMF`, `NoCSIT*Encoder`, `OneSidedDelayedCSIT*Encoder`, `DelayedCSIT*Encoder`, `*BlockDecoder`, `jointChannelPMF`, `rx1AvgErrorProb`, `rx2AvgErrorProb`, `IsAchievable*`, `operationalCapacity*` |
| **Section III**: Main Results & Rate Regions (Theorems 1–4, Lemma 1, Corollary 1, Remarks 1–2) | `RateRegions.lean`, `CapacityRegions.lean` | `betaNo1`, `betaNo2`, `nonBlindNNCapacityRegion`, `nonBlindNNSimplifiedRegion`, `noSideInfoNNRegion`, `betaDelayed1`, `betaDelayed2`, `delayedCSITOuterRegion`, `blindNNInnerRegion`, `theorem_1_nonBlindNN_capacity`, `remark_1_weaker_receiver_higher_rate`, `remark_2_strict_enlargement_iff`, `remark_2_boundary_counterexample_operational`, `corollary_1_semiBlindNN_capacity_rx2_weaker`, `corollary_1_semiBlindNN_capacity_rx1_weaker`, `lemma_1_delayedCSIT_outer_bound`, `theorem_2_caseA_symmetric_blindDD_capacity`, `theorem_2_caseB_oneSided_semiBlindDN_capacity`, `theorem_2_caseB_global_semiBlindDD_capacity`, `theorem_2_caseB_oneSided_blindDN_capacity`, `theorem_2_caseC_oneSided_nonBlindDN_capacity`, `theorem_3_case1_blindNN_capacity`, `theorem_3_case2_symmetric_blindNN_capacity`, `theorem_4_blindNN_inner_bound`, `theorem_4_delta1_zero_tight` |
| **Section IV & Appendix A**: Converse for Theorem 1 (Lemma 2) & Lemma 1 Converse | `ConverseEntropyBase.lean`, `ConverseEntropy.lean`, `Converse.lean` | `leakage_lemma_noCSIT`, `finite_bound_B1_noCSITNonBlind`, `finite_bound_B2_noCSITNonBlind`, `converse_bound_B1_noCSITNonBlind`, `converse_bound_B2_noCSITNonBlind`, `converse_operationalCapacityNoCSITNonBlind`, `leakage_lemma_delayedCSIT`, `converse_operationalCapacityDelayedCSITNonBlind` |
| **Section V, Appendices B & C**: No-CSIT Achievability (Non-Blind, Blind, and Blind Inner Bound) | `LinearCoding.lean`, `Concentration.lean`, `SingleUserBEC.lean`, `BlockConcatenation.lean`, `TimeSharing.lean`, `NoCSITProtocols.lean`, `NoCSITCapacity.lean` | `f2LinearComb`, `f2SolveLinearSystem`, `exists_code_of_typical_ensemble_bound`, `semiBlindTwoPhaseEnc`, `semiBlindTwoPhaseDec`, `blindSinglePhaseEnc`, `blindSinglePhaseDec`, `blindInnerEnc`, `blindInnerDec`, `nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2`, `nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITNonBlind`, `nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_symmetric`, `blindNNInnerRegion_subset_operationalCapacityNoCSITBlind` |
| **Section VI**: Delayed-CSIT Achievability — Case A (Symmetric Blind DD) | `DelayedCSITProtocols.lean`, `DelayedCSITCaseABase.lean`, `DelayedCSITCaseA.lean` | `symmetricDelayedCorner`, `symmetricDelayedCorner_mem_operationalCapacityDelayedCSITBlind`, `delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITBlind` |
| **Section VII** (`Hetro_BIC.tex`): Delayed-CSIT Achievability — Cases B & C (One-Sided Delayed CSIT) | `DelayedCSITProtocols.lean`, `DelayedCSITCaseB.lean`, `DelayedCSITCaseCBase.lean`, `DelayedCSITCaseC.lean` | `dnCaseBEnc`, `dnCaseBCorner_mem_operationalCapacityOneSidedDelayedCSITBlind`, `delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITBlind_of_eps1_zero`, `delayedCSITCorner_mem_operationalCapacityOneSidedDelayedCSITNonBlind`, `delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITNonBlind` |
