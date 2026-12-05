# Goal-Oriented Linear Bayesian Optimal Experimental Design (`arXiv:2102.06627v2`)

Lean 4 formalization of Keyi Wu, Peng Chen, and Omar Ghattas, *"An efficient method for goal-oriented linear Bayesian optimal experimental design: Application to optimal sensor placement"* (`arXiv:2102.06627v2`, updated 2022-01-05).

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization conventions identified while formalizing Keyi Wu, Peng Chen, and Omar Ghattas, *"An efficient method for goal-oriented linear Bayesian optimal experimental design: Application to optimal sensor placement"* (`arXiv:2102.06627v2`, `paper.tex`).

### 1. Upper Summation Limit in Theorem 3.4 (Equation (3.18))

- **Location in `arXiv:2102.06627v2`**: Theorem 3.4 (Equation (3.18), `paper.tex` lines 365–374) and the concluding step of its proof (`paper.tex` lines 483–500).
- **Printed statement**: Equation (3.18) bounds the low-rank approximation error of the goal-oriented expected information gain by
  $$|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| \le \frac{1}{2}\sum_{i=k+1}^d \log(1 + \zeta_i/\sigma_{\min}^2) + \frac{1}{2}\sum_{i=l+1}^k \log(1 + \lambda_i \zeta_1 / \sigma_{\min}^4),$$
  where $k \le d$ and $l \le d$ are the truncation ranks of $\mathbf{H}_d^{\rho}$ and $\Delta\mathbf{H}_d$, respectively.
- **Note**: In term $(b)$ of the proof, the matrix product $Z_k^{1/2} U_k^T W^T \hat{\mathbf{\Gamma}}_{\eta}^{-1} W V_\perp \Lambda_\perp V_\perp^T W^T \mathbf{\Gamma}_{\eta}^{-1} W U_k Z_k^{1/2}$ has rank at most $\min(d - l, k)$ because $U_k Z_k^{1/2}$ has rank at most $k$ and $V_\perp \Lambda_\perp V_\perp^T$ has rank at most $d - l$. Indexing the singular values $\lambda_{l+1}, \dots, \lambda_d$ of $\Delta\hat{\mathbf{H}}_d^{\perp} = V_\perp \Lambda_\perp V_\perp^T$ from $i = l + 1$ over $\min(d - l, k)$ terms therefore gives the upper limit
  $$l + \min(d - l, k) = \min(d, l + k),$$
  rather than $k$. Whenever $l \ge k$ (for instance $k = l = 1$), the printed range $i = l + 1, \dots, k$ is empty ($l + 1 > k$), causing the second sum to vanish even when the true approximation error is strictly positive.
- **Counterexample (formalized in `LowRankError.lean`)**:
  Take $d = 3$, $r = 1$, $k = 1$, $l = 1$, $\mathbf{\Gamma}_{\mathrm{n}}^3 = \mathbf{I}_3$ ($\sigma_{\min}^2 = 1$), sensor design matrix $W = \begin{bmatrix} 0 & 1 & 0 \end{bmatrix} \in \mathcal{W}$,
  $$\mathbf{H}_3^{\rho} = \hat{\mathbf{H}}_3^{\rho} = \mathrm{diag}(0, 10, 0) \quad (\zeta = (10, 0, 0)),$$
  $$\Delta\mathbf{H}_3 = \mathrm{diag}(10, 10, 0) \quad (\lambda = (10, 10, 0)), \qquad \Delta\hat{\mathbf{H}}_3 = \mathrm{diag}(10, 0, 0).$$
  All standing hypotheses of Theorem 3.4 hold, with $\mathbf{\Gamma}_{\eta}(W) = [11]$ ($L = [1/\sqrt{11}]$) and $\hat{\mathbf{\Gamma}}_{\eta}(W) = [1]$ ($\hat{L} = [1]$). Then:
  - $\Psi^{\rho}(W) = \frac{1}{2}\log(21/11)$ and $\hat{\Psi}^{\rho}(W) = \frac{1}{2}\log(11)$, so $|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| = \frac{1}{2}\log(121/21) > 0$;
  - the printed right-hand side evaluates to $\frac{1}{2}\sum_{i=2}^3 \log(1 + 0) + \frac{1}{2}\sum_{i=2}^1 \log(1 + 100) = 0 < \frac{1}{2}\log(121/21)$;
  - the corrected right-hand side with upper limit $\min(3, 1 + 1) = 2$ evaluates to $\frac{1}{2}\log(101) \ge \frac{1}{2}\log(121/21)$.
- **Formalization**:
  - Amended bound (with upper summation limit $\min(d, l + k)$): `Papers.arxiv_2102_06627.goalEIG_lowRank_error_bound` in [`Papers/arxiv-2102.06627/LowRankError.lean`](Papers/arxiv_2102_06627/LowRankError.lean).
  - Verified counterexample to the printed upper limit $k$: `Papers.arxiv_2102_06627.thm_lowRankEIG_printed_sum_counterexample` in [`Papers/arxiv-2102.06627/LowRankError.lean`](Papers/arxiv_2102_06627/LowRankError.lean).

### 2. Algebraic Formalization of Proposition 3.1

- Proposition 3.1 (`OfflineOnline.lean`) is formalized algebraically at the matrix and covariance/cross-covariance level (`qoi_observation_decomposition`, `qoi_residual_crossCov_eq_zero`, `goalNoiseCov_eq_residual_cov`, `goalNoiseCov_posDef`) rather than via measure-theoretic Gaussian random vectors, directly capturing the centered-prior covariance and orthogonality identities used in Theorem 3.2 and Section 3.3.

## Source & Attribution

- **Title**: *An efficient method for goal-oriented linear Bayesian optimal experimental design: Application to optimal sensor placement*
- **Author(s)**: Keyi Wu, Peng Chen, Omar Ghattas
- **Copyright**: Copyright © 2021 Keyi Wu, Peng Chen, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06627 (`arXiv:2102.06627v2`, updated 2022-01-05); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers the complete mathematical theory of Sections 2, 3.1–3.4, 4.1, and Appendix A of `arXiv:2102.06627v2` (linear Bayesian inverse problems, expected information gain, sensor design matrices, offline-online goal-oriented EIG decomposition, low-rank spectral truncation error bounds, leverage-score initialization and swapping greedy sensor placement, randomized SVD evaluation-count identities, and the contaminant transport PDE model setup). Numerical simulation plots and timing tables in Sections 4.2–4.3 are empirical demonstrations rather than formal mathematical theorems and are not formalized.
- **Formalization notes**: Theorem 3.4 (Equation (3.18)) prints the upper limit of the second sum as $k$ rather than $\min(d, l + k)$. The sharp bound with $\min(d, l + k)$ is proved in `LowRankError.lean`, together with a concrete disproof of the printed formula; see `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2102.06627/LinearInverse.lean`](Papers/arxiv_2102_06627/LinearInverse.lean) | Section 2 | Data-misfit Hessian $\mathbf{H}_m$, weighted adjoint $\mathbf{F}^*$, posterior covariance $\mathbf{\Gamma}_{\mathrm{post}}$, Bayesian completing-the-square identity, Kullback–Leibler divergence, expected information gain $\Psi$, and sensor design matrices $W \in \mathcal{W}$. |
| [`Papers/arxiv-2102.06627/OfflineOnline.lean`](Papers/arxiv_2102_06627/OfflineOnline.lean) | Sections 3.1–3.2 | QoI prior/posterior covariance, QoI lift $\mathbf{P}_\dagger$, orthogonal residual covariance $\mathbf{\Gamma}_\eta(W)$, Weinstein–Aronszajn determinant identity, offline-online goal-oriented EIG formula $\Psi^{\rho}(W)$, and a concrete `Fin 2` witness. |
| [`Papers/arxiv-2102.06627/LowRankError.lean`](Papers/arxiv_2102_06627/LowRankError.lean) | Section 3.3 | Nonzero eigenvalue invariance (Prop. 3.5), $\log\det(I + \cdot)$ Loewner difference bounds (Prop. 3.6), singular-value rearrangement inequalities (Prop. 3.7, Lem. 3.8), rank-$k$/rank-$l$ spectral truncation error bound (Theorem 3.4), and the printed-bound counterexample. |
| [`Papers/arxiv-2102.06627/SwappingGreedy.lean`](Papers/arxiv_2102_06627/SwappingGreedy.lean) | Section 3.4 | Sensor leverage scores, leverage-score greedy initialization (Equation (3.36) / Algorithm 3.1 line 3), single-sensor swapping greedy optimization (Algorithm 3.1), strict objective ascent per accepted swap, local-optimality certificates, and a concrete `Fin 3` witness. |
| [`Papers/arxiv-2102.06627/RandomizedSVDAndModel.lean`](Papers/arxiv_2102_06627/RandomizedSVDAndModel.lean) | Appendix A & Section 4.1 | Randomized SVD sketch, symmetric projection, forward/adjoint/QoI model-evaluation counts, contaminant transport domain $\Omega$, boundary velocity, true initial concentration, 9-sensor grid, and left/right wall QoI strips. |
| [`Papers/arxiv-2102.06627.lean`](Papers/arxiv_2102_06627/) | Umbrella | Re-exports all five formalization modules. |
