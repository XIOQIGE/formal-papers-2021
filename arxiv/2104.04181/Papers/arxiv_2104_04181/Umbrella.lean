module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04181.ErrataCounterexamples
public import Papers.arxiv_2104_04181.KnownChannelExtension
public import Papers.arxiv_2104_04181.MultiSensorExtension
public import Papers.arxiv_2104_04181.RedundantExtension

/-!
# Remote State Estimation of Multiple Systems over Multiple Markov Fading Channels

Formalizes Wanchun Liu, Daniel E. Quevedo, Karl H. Johansson, Branka Vucetic, and Yonghui Li,
*Stability Conditions for Remote State Estimation of Multiple Systems over Multiple Markov Fading
Channels* (`arXiv:2104.04181v3`), in Lean 4 under standard Lean axioms.

## Scope and Mathematical Overview

All definitions, intermediate lemmas, theorems, corollaries, examples, and mathematical remarks of
`arXiv:2104.04181v3` (together with the earlier `v1` Section IV extensions) are formalized inside
`namespace Papers.arxiv_2104_04181` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Matrix.perronRoot`, `Matrix.IsIrreducible`, `Matrix.IsAperiodic`, `Matrix.IsRowSubstochastic`,
`Matrix.IsUnichain`, `ProbabilityTheory.IsStochasticMatrix`,
`ProbabilityTheory.kalmanTimeUpdateCov`, `ProbabilityTheory.kalmanMeasUpdateCov`,
`ProbabilityTheory.vecCov`, `ProbabilityTheory.Kernel.ofPMF`,
`TauCeti.Probability.markovChainLaw`):

1. **System Model & Covariance Growth (Section II)**:
   - `MatrixPrelims.lean`: spectral radius identities (`perronRoot_mul_comm`, `perronRoot_pow`,
     `perronRoot_fromBlocks_zero₁₂`, `perronRoot_eq_of_constant_rowSum`), positive-definite trace
     growth bounds (`trace_pow_mul_posDef_ge`, `trace_pow_mul_posSemidef_le`), entrywise matrix
     power decay (`lemma_rho`), and primitive-matrix power positivity (`primitive_exists_pow_pos`).
   - `SystemModel.lean`: discrete-time LTI processes (`DiscreteLTI`,
     `DiscreteLTI.IsSteadyStateKalman`), open-loop covariance update `zeta`
     (`ProbabilityTheory.kalmanTimeUpdateCov`), stochastic second-order realization
     (`vecCov_ltiErrorStep_eq`, `integral_dotProduct_ltiErrorStep`), trace estimation error
     `traceErr` (`c_n(i)`) and cycle MSE `cycleCost` (`g_n(T)`), asymptotic trace growth bounds
     (`lemma_c_lower`, `lemma_c_lower_sum`, `lemma_c_upper_repaired`,
     `lemma_c_upper_of_one_le_perronRoot`, `traceErr_uniform_bound_of_perronRoot_lt_one`), Markov
     fading channels (`MarkovFadingChannel`, `MarkovFadingChannel.ofBinary`, `channelOnSet`),
     stationary policies (`AdmissibleAction`, `Policy`), closed-loop Markov chain
     (`closedLoopKernel`, `closedLoopLaw`), and average mean-square stability (`avgMSE`,
     `IsStableUnder`, `IsStabilizable`, `IsStabilizableAt`).
2. **Main Stability Condition, Necessity, Sufficiency & Special Cases (Section III)**:
   - `SpectralIndicators.lean`: error/success matrices `errMatrix` ($\mathbf{E}(\mathbf{v})$) and
     `succMatrix` ($\tilde{\mathbf{E}}(\mathbf{v})$), spectral quality indicators `lambdaL`
     ($\lambda_L$) and `lambdaInf` ($\lambda_\infty$), infimum characterization `lambdaInf_eq_iInf`,
     uniform multi-step reachability `lemma_nec_pos` (`Lemma 4`), and the finite-horizon
     Bellman minimization operator `bellmanOp` (`exists_state_lambdaInf_pow_le_bellmanOp`).
   - `MarkovMarginals.lean`: finite-time pushforward PMF marginals of `Kernel.ofPMF` chains on
     `TauCeti.Probability.markovChainLaw`, single-sensor transition marginalization
     (`lintegral_closedLoopStepPMF_sensor`), and uniform upper / divergence criteria for `avgMSE`.
   - `Necessity.lean`: cycle error/absorption matrices `xiMat`, `tildeXiMat`, `preCycleMat`,
     Type-I/II policy dichotomy (`IsTypeIPolicy`, `IsTypeIIPolicy`,
     `isTypeIPolicy_or_isTypeIIPolicy`), repaired unichain pre-cycle structure
     `lemma_G_unichain_repaired` (`Lemma 2`) and `remark_2_preCycleMat_zero_col` (`Remark 2`),
     renewal cycle finiteness equivalences `lemma_C_only`, `cycleRenewalRatio`, and
     `lemma_C_only_of_one_le_perronRoot` (`Lemma 3`), and unconditional necessity
     `theorem_1_necessity`.
   - `Sufficiency.lean`: deterministic stationary persistent serial scheduling policy
     `persistentSerialPolicy` (`argMinLast`, `scheduledSensor`, `turnPhase`, `turnsLeft`), geometric
     tail bounds across multi-sensor turns, and `theorem_1_sufficiency`.
   - `SpecialCases.lean`: `theorem_1_iff` and `theorem_1_at_iff` (`Theorem 1`), finite-horizon
     computable sufficient bounds `remark_1_finite_approx` (`Remark 1`), explicit stabilizing policy
     guarantee `remark_3_persistent_policy_stabilizes` (`Remark 3`), single-sensor single-channel
     specialization `theorem_1_single_sensor_single_channel_iff` (`Remark 5`), multi-level hidden
     Markov channels (`MarkovFadingChannel.ofMultiLevel`, `theorem_3_hidden_markov_iff`,
     `v1 Theorem 3`), independent binary Markov channels (`TwoStateChannel`,
     `indepBinaryChannel`, `indepBinaryTransMat_two_reindex_eq_kronecker`,
     `perronRoot_errMatrix_const_eq`, `corollary_1_alex`, `Corollary 1`), and Example 1 Case (c)
     (`isSteadyStateKalman_example1Proc`, `example_1_case_c_strict_improvement`).
3. **Alternative Network Architectures (`v1` Section IV Extensions)**:
   - `KnownChannelExtension.lean`: known current channel state (`currDiagMat`, `currErrMatrix`,
     `currLambdaL`, `currLambdaInf`, `currLambdaInf_eq_currLambdaL_one`), `theorem_2_iff` and
     `theorem_2_at_iff` (`v1 Theorem 2`), spectral comparison `remark_4_currLambdaL_le_lambdaL`
     and `remark_4_currLambdaInf_le_lambdaInf` (`Remark 4`, `v1 Remark 4`), and
     single-sensor single-channel specialization `remark_5_single_sensor_iff` (`Remark 5`).
   - `RedundantExtension.lean`: redundant multi-channel allocation (`RedundantAction`,
     `RedundantPolicy`, `redundantErrMat`, `redundantLambdaInf`), `theorem_4_iff` and
     `theorem_4_at_iff` (`v1 Theorem 4`), and memoryless i.i.d. binary specialization
     `remark_6_iid_binary_iff` (`Remark 6`, $\rho_{\max}^2 p^M < 1$).
   - `MultiSensorExtension.lean`: gateway-free wireless sensors with independent per-sensor Markov
     channels (`jointChannelPMF`, `MultiSensorPolicy`, `multiSensorLaw`), necessary and sufficient
     conditions `theorem_5_necessity` and `theorem_5_sufficiency` (`v1 Theorem 5`), and equal
     spectral-radius coincidence `remark_7_cond_iff` / `remark_7_equal_radii` (`Remark 7`).
4. **Source Discrepancy Counterexamples & Non-Vacuity Witnesses**:
   - `ErrataCounterexamples.lean`: compiling counterexamples on canonical carriers satisfying all
     standing paper assumptions for the statement discrepancies documented in
     `README.md#formalization-notes` (`counterexample_lemma_c_upper`,
     `counterexample_lemma_G_reducible`, `counterexample_lemma_C_only`,
     `counterexample_lemma_tech_swap`, `counterexample_lambda_m_inf_ne_lambdaInf`,
     `counterexample_remark_4_elementwise`), paired with sharp repaired statements
     (`lambdaStateInf_le_lambdaInf`, `remark_4_repaired_right_mul`) and non-degenerate $N = 2$,
     $M = 2$, two-dimensional correlated steady-state Kalman witnesses
     (`intended_domain_nonvacuity`).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2104_04181/ErrataCounterexamples.lean`
for statement discrepancies in `arXiv:2104.04181v3` (`Lemma 1` for
$\rho(\mathbf{A}_n) < 1$, `Lemma 2` irreducibility/uniqueness, `Lemma 3` under
$\mathsf{E}[T] = \infty$ and $\rho(\mathbf{A}_n) < 1$, `Lemma 5` and
$\max_m \lambda_{m,\infty} = \lambda_\infty$, plus standing Kalman covariance guards and the
infimum formulation in Eq. (16), as well as the intermediate elementwise inequality in `Remark 4`
`v1 Remark 4` from the earlier `v1` preprint), none of which invalidate the main stability
theorems (`Theorems 1–5`, `Corollary 1`, or `v1 Remark 4`).
-/

public section

namespace Papers.arxiv_2104_04181

end Papers.arxiv_2104_04181
