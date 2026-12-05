# Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, and derivations in *Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations* (`arXiv:2110.11847v1`).

## Formalization Notes

The following mathematical typos and omitted hypotheses were identified during formalization of Krämer, Schmidt, and Hennig, *Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations* (`arXiv:2110.11847v1`, `pnmol_paper.tex`):

1. **Supplement C, Negative Log-Likelihood Sign and Product Index (`pnmol_paper.tex:840, 845`)**:
   - **Location**: Supplement C (Section "Quasi-Maximum-Likelihood Estimation of the Output Scale"), displayed equations on lines 840 and 845 of `pnmol_paper.tex`.
   - **Issue**: Line 845 writes
     $$-\log p(x; r(t_0), \dots, r(t_K) \mid \gamma) = \frac{1}{2}\left(\sum_{k=0}^K \|x - \mathbb{E}[r(t_k)]\|_{\mathbb{C}[r(t_k)]^{-1}}^2 - (K+1)(N+1)\log \gamma^2\right)$$
     with a minus sign in front of $(K+1)(N+1)\log \gamma^2$ instead of a plus sign $+ (K+1)(N+1)\log \gamma^2$ (coming from $\log \det(\gamma^2 \breve{S}_k) = (N+1)\log \gamma^2 + \log \det \breve{S}_k$). With the minus sign, the expression is strictly decreasing as $\gamma \to \infty$ whenever the quadratic form is positive and is unbounded below on $(0, \infty)$, so it has no minimizer. In addition, line 840 writes $\prod_{k=1}^N p(r(t_k) \mid r(t_{k-1}), \gamma)$ instead of $\prod_{k=1}^K$.
   - **Formalization**: `erratumEq44NegLogLik` and `exists_erratum_eq44_negLogLik_unbounded_below` in [`InferenceAndCalibration.lean`](Papers/arxiv_2110_11847/InferenceAndCalibration.lean) construct an explicit 1-point grid witness showing that the literal expression on line 845 attains values strictly below every real bound $B \in \mathbb{R}$. The corrected objective `pnmolQuasiNegLogLik` (with $+ (K+1)(N+1)\log \gamma^2$) is linked directly to `ProbabilityTheory.gaussianInnovLogLikelihood` in `pnmolQuasiNegLogLik_eq_neg_two_mul_innovLogLik`, and `pnmolQuasiNegLogLik_ge_quasiMle` / `pnmolQuasiNegLogLik_eq_iff_quasiMle` prove that `quasiMleOutputScaleSq` ($\hat{\gamma}^2$) is its unique global minimizer.

2. **Section 5, Span Condition for Zero Error Covariance on Feature-Map Kernels (`pnmol_paper.tex:549-550`)**:
   - **Location**: Section 5 ("Hyperparameters"), lines 549–550 of `pnmol_paper.tex`.
   - **Issue**: The text states that for any feature-based kernel $k(x, y) = \Phi(x)^\top \Phi(y)$, both summands in $E = (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X}) - D k_x(\mathbb{X}, \mathbb{X}) D^\top$ cancel out and $E = 0$. This holds if and only if the grid feature matrix $\Psi = \Phi(\mathbb{X})$ spans the active feature space ($\Psi^\top K^{-1} \Psi = I_p$); when the number of grid nodes $N + 1$ is smaller than the feature dimension $p$ (for example, $N + 1 = 1$ node $x_0 = 0$ with linear kernel $k(x, y) = 1 + x y$ and $\mathcal{D} = \partial_x$), $K = (1)$ is invertible yet $E = (1) \ne 0$.
   - **Formalization**: `pnErrorCov_eq_zero_of_featureMap` and the exact characterization `pnErrorCov_eq_zero_of_featureMap_equiv` in [`Discretisation.lean`](Papers/arxiv_2110_11847/Discretisation.lean) formalize the precise condition $\Psi^\top K^{-1} \Psi = I_p$.

3. **Supplement D, Omitted Output-Scale Factor $\gamma^2$ in White-Noise Residual Covariances (`pnmol_paper.tex:880, 908`)**:
   - **Location**: Supplement D (Section "Fully Nonlinear (White-Noise) Approximate Inference"), Eq. (48) (line 880) and Eq. (52) (line 908).
   - **Issue**: When the white-noise approximation $\xi(t) \sim \mathcal{N}(0, \gamma^2 E)$ (Section 4.5, `pnmol_paper.tex:510, 520`) is pushed through the linear residual $\dot{U} - A U - B D U - B \xi$ and linearised residual $\dot{U} - H_U U - H_\xi \xi - b$, the resulting Gaussian covariances carry the output-scale factor $\gamma^2$, namely $\gamma^2 B E B^\top$ and $\gamma^2 H_\xi E H_\xi^\top$, whereas lines 880 and 908 omit $\gamma^2$ (matching $\gamma = 1$).
   - **Formalization**: `hasLaw_linearWhiteNoiseResidual` and `hasLaw_nonlinearWhiteNoiseResidual` in [`InferenceAndCalibration.lean`](Papers/arxiv_2110_11847/InferenceAndCalibration.lean) state and prove the general covariances `γ ^ 2 • (B * E * Bᵀ)` and `γ ^ 2 • (Hξ * E * Hξᵀ)`, which specialize to `B * E * Bᵀ` and `Hξ * E * Hξᵀ` at $\gamma = 1$.

## Source & Attribution

- **Title**: *Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations*
- **Author(s)**: Nicholas Krämer, Jonathan Schmidt, Philipp Hennig
- **Copyright**: Copyright © 2021 Nicholas Krämer, Jonathan Schmidt, Philipp Hennig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11847 (`arXiv:2110.11847v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv-2110.11847.lean` and `Papers/arxiv-2110.11847/*.lean` are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Formalized mathematical content**: Every mathematical definition, assumption, lemma, proposition, and derivation across Sections 2–5 and Supplements A–D of `arXiv:2110.11847v1` is formalized and proved in Lean 4, together with a non-degenerate end-to-end instantiation on a 3-point spatial grid (`Examples.lean`).
- **Empirical simulation plots**: Section 7 (Lotka–Volterra and SIR benchmark figures) reports numerical runtime/RMSE/$\chi^2$ benchmark experiments on spatial Lotka–Volterra and SIR systems rather than mathematical theorems; the underlying analytical formulas and error-covariance properties are formalized in `Discretisation.lean` and `InferenceAndCalibration.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2110.11847.lean`](Papers/arxiv_2110_11847/) | Top-level umbrella re-exporting all four formalization modules. |
| [`Papers/arxiv-2110.11847/Discretisation.lean`](Papers/arxiv_2110_11847/Discretisation.lean) | Global GP spatial discretisation ($D$, $E$, Eqs. 3–7), kernel-span and feature-map exactness (Section 5), sparse stencil localisation (Section 3, Eqs. 8–12), boundary operators (Supplement A, Eqs. 34–37), and Bayesian PNM proof (Supplement B, Proposition 4). |
| [`Papers/arxiv-2110.11847/SpatiotemporalPrior.lean`](Papers/arxiv_2110_11847/SpatiotemporalPrior.lean) | Separable spatiotemporal GP prior (Assumption 1), Kronecker LTI Itô SDE representation (Assumption 2, Lemma 3), and exact matrix-exponential discrete-time transitions and process noise covariances (Section 4.3, Eqs. 21–22). |
| [`Papers/arxiv-2110.11847/InferenceAndCalibration.lean`](Papers/arxiv_2110_11847/InferenceAndCalibration.lean) | PDE information operator, white-noise Gaussian likelihoods for semilinear, linear, and Taylor-linearised nonlinear PDEs (Sections 4.2, 4.5, Supplement D), Kalman covariance $\gamma^2$-scaling, and quasi-MLE output-scale $\hat{\gamma}^2$ global optimality (Section 5 Eq. 32, Supplement C). |
| [`Papers/arxiv-2110.11847/Examples.lean`](Papers/arxiv_2110_11847/Examples.lean) | Non-degenerate end-to-end instantiation on a 3-point equispaced spatial grid (`Fin 3`) with the rational quadratic spatial kernel and 1D Laplacian operator. |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2110.11847v1`) | Lean Declaration (`namespace Papers.arxiv_2110_11847`) | Module |
|:--- |:--- |:--- |
| Section 2, Eqs. (3)–(7) | `kernelGramMatrix`, `pnDiffMatrix`, `pnErrorCov`, `pnCondMean`, `pnCondCov`, `pnCondCov_add_mul`, `pnDiffMatrix_mul_add_pnErrorCov`, `pnErrorCov_eq_simpleKrigingPredCov`, `posSemidef_pnErrorCov`, `hasLaw_pnDiffMatrix_add_error` | `Discretisation.lean` |
| Section 3, Eqs. (8)–(12) | `stencilGramMatrix`, `localPnRowWeights`, `localPnErrorVar`, `localPnDiffMatrix`, `localPnErrorCov`, `localPnErrorVar_nonneg`, `posSemidef_localPnErrorCov`, `localPnDiffMatrix_univ_eq_pnDiffMatrix`, `localPnErrorCov_univ_eq_diagonal` | `Discretisation.lean` |
| Section 5, Span & feature-kernel exactness (`pnmol_paper.tex:549-550`) | `pnDiffMatrix_exact_on_kernel_span`, `localPnDiffMatrix_exact_on_stencil_span`, `pnErrorCov_eq_zero_of_featureMap`, `pnErrorCov_eq_zero_of_featureMap_equiv` | `Discretisation.lean` |
| Supplement A, Eqs. (34)–(37) | `fullPnmolResidual`, `pnBoundaryMatrix`, `pnBoundaryErrorCov`, `pnBoundaryMatrix_dirichlet`, `pnBoundaryErrorCov_dirichlet` | `Discretisation.lean` |
| Supplement B, Proposition 4 | `IsBayesianPNMethod`, `pnDiscretisation_isBayesianPNMethod` | `Discretisation.lean` |
| Section 4.1, Assumption 1 | `separableKernel`, `isCovarianceKernel_separableKernel`, `isCovarianceKernel_smul_separableKernel`, `HasSeparablePriorCovariance` | `SpatiotemporalPrior.lean` |
| Section 4.1, Assumption 2 & Lemma 3 | `IsMarkovSdeKernel`, `kroneckerStateStack`, `sde_representation_discretised`, `spatiotemporal_error_kernel_eq` | `SpatiotemporalPrior.lean` |
| Section 4.3, Eqs. (21)–(22) | `temporalTransition`, `pnmolTransition`, `temporalTransition_add`, `pnmolTransition_add`, `temporalProcessNoiseCov`, `stateProcessNoiseCov`, `errorProcessNoiseCov`, `posSemidef_temporalProcessNoiseCov`, `posSemidef_stateProcessNoiseCov`, `posSemidef_errorProcessNoiseCov`, `hasLaw_pnmolDiscreteStep` | `SpatiotemporalPrior.lean` |
| Sections 4.2 & 4.5, Eqs. (17), (27)–(28) | `pdeResidual`, `semilinearResidualMean`, `pdeResidual_semilinear_eq`, `hasLaw_semilinearWhiteNoiseResidual` | `InferenceAndCalibration.lean` |
| Supplement D, Eqs. (45)–(52) | `linearPdeResidual`, `hasLaw_linearWhiteNoiseResidual`, `nonlinearVectorField`, `hasFDerivAt_nonlinearVectorField`, `linearisedPdeResidual`, `hasLaw_nonlinearWhiteNoiseResidual` | `InferenceAndCalibration.lean` |
| Section 5, Eq. (32) & Supplement C | `filteredCov_smul_sq`, `predictedCov_smul_sq`, `seqInnovCov_smul_sq`, `seqKalmanGain_smul_sq`, `pnmolQuasiNegLogLik`, `pnmolQuasiNegLogLik_eq_neg_two_mul_innovLogLik`, `quasiMleOutputScaleSq`, `pnmolQuasiNegLogLik_ge_quasiMle`, `pnmolQuasiNegLogLik_eq_iff_quasiMle` | `InferenceAndCalibration.lean` |
