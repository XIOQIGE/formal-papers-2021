# Mean Field Game for Modeling of COVID-19 Spread

Lean 4 formalization of Viktoriya Petrakova and Olga Krivorotko, *Mean field game for modeling of COVID-19 spread* (`arXiv:2112.12313v1`, *Journal of Mathematical Analysis and Applications*, DOI `10.1016/j.jmaa.2022.126271`).

## Formalization Notes

During the formalization of Viktoriya Petrakova and Olga Krivorotko, *Mean field game for modeling of COVID-19 spread* (`arXiv:2112.12313v1`, `ArticleMFG_COVID.tex`), six localized discrepancies in the compiled discrete-scheme formulas and propositions were identified, paired with counterexamples and amended formulations in `Papers/arxiv_2112_12313/DiscreteFPK.lean` and `Papers/arxiv_2112_12313/DiscreteHJB.lean`.

### 1. Spurious `= 0` in the Operator-Split Right-Hand Side (`\eqref{eq_32}`, line 410)

- **Compiled statement (`ArticleMFG_COVID.tex`, line 410)**: The fourth equation of `\eqref{eq_32}` writes
  $$f^C_1 = \delta m_R - \beta m_C m_I - \mu m_C + \sigma_C^2 \Delta m_C / 2 = 0.$$
- **Note**: The trailing `= 0` is incompatible with the operator-split identity $f^C_1(t, x) + f^C_2(t, x) = 0$ (line 466) and with the cross-immune PDE in `\eqref{eq_8}` (line 187), where $\partial_t m_C + \nabla(m_C \alpha_C) = f^C_1 \ne 0$.
- **Formalization**: `advectionSplitRHS` (`DiscreteFPK.lean`) defines $f^C_1 = \delta m_R - \beta m_C m_I - \mu m_C + \sigma_C^2 \Delta m_C / 2$, satisfying `advectionSplitRHS_add_diffusionSplitRHS` and `advectionSplit_eq_iff_mfgSIRCPDEResidual_eq_zero`.

### 2. Unshifted Spatial Cell Index in the Weight Sum Identity (`\eqref{eq_Assesm1_1}`, lines 568–572)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 568–572)**: Remark 2 states
  $$\gamma^{i,1}_{k,j+1/2} + \gamma^{i,2}_{k,j+1/2} + \gamma^{i,3}_{k,j+1/2} = 1/\tau.$$
- **Note**: In `\eqref{eq_35}` (lines 435–437), $\gamma^{i,1}_{k,j+1/2}$ depends on $\alpha^i_{k,j}$ whereas $\gamma^{i,3}_{k,j+1/2}$ depends on $\alpha^i_{k,j+1}$. Consequently, the same-cell sum equals $\frac{1}{\tau} + \frac{1}{2h}(\alpha^i_{k,j} - \alpha^i_{k,j+1})$, which equals $1/\tau$ only when $\alpha^i_{k,j} = \alpha^i_{k,j+1}$. Mass conservation across cells instead relies on the shifted column sum of the matrix $\mathbb{B}^i_k$,
  $$\gamma^{i,1}_{k,j+3/2} + \gamma^{i,2}_{k,j+1/2} + \gamma^{i,3}_{k,j-1/2} = 1/\tau,$$
  together with homogeneous boundary drift $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (`\eqref{eq_20}`) at the boundary cells $j = 0, N - 1$.
- **Counterexample and formalization**:
  - `exists_shaydurovGamma_cell_sum_ne_inv_tau` (`DiscreteFPK.lean`) exhibits CFL-admissible parameters ($\tau = 1$, $h = 4$, $\alpha_L = 1$, $\alpha_R = 0$) where the same-cell sum is $11/8 \ne 1$, while the shifted sum equals $1$.
  - `shaydurovGamma_shifted_sum` and `colSum_shaydurovB_of_zero_boundary` (`ShaydurovMatrix.lean`) formalize the shifted identity and discrete mass conservation (`IsDiscFPKSIRCSolution.sum_totalMass_eq_initial` in `DiscreteFPK.lean`).

### 3. Omitted Reaction Time-Step Restriction in Discrete Nonnegativity (`Proposition 1`, lines 554–556)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 554–556)**: Proposition 1 asserts that $m^i_{k,j+1/2} \ge 0$ for all $i \in \{S,I,R,C\}$, $k = 1,\dots,M$, and $j = 1,\dots,N-1$ whenever $m^i_0(x_{j+1/2}) \ge 0$ and the Courant–Friedrichs–Lewy (CFL) conditions `\eqref{eq_43}` ($h^2 \le 4\tau\sigma_i^2$ and $\tau|\alpha^i_{k,j}| \le h/4$) hold.
- **Note**: In the explicit-reaction scheme `\eqref{eq_39}`–`\eqref{eq_41}`, the forward-Euler sink terms $-\beta m^S m^I - \mu m^S$, $-\gamma m^I$, $-\delta m^R$, and $-\beta m^C m^I - \mu m^C$ are subtracted at step $k-1$. Under `\eqref{eq_43}`, the diagonal advection-diffusion weight satisfies $\gamma^{i,2}_{k,j+1/2} \ge \frac{1}{2\tau}$, so nonnegativity of the right-hand side $\mathbb{B}^i_k m^i_{k-1} + f^{i,h}_{k-1}$ requires $\tau$ to satisfy the explicit reaction step-size conditions $2\tau\gamma \le 1$, $2\tau\delta \le 1$, and $2\tau(\beta m^I_{k-1,j+1/2} + \mu) \le 1$. In addition, the continuous intermediate-value argument in the proof (choosing $\zeta \in [(k_0-1)\tau, k_0\tau]$ with $m^{i_0,h}(\zeta, x_{j_0+1/2}) = 0$) does not restrict the jump across a single discrete time step of size $\tau$.
- **Counterexample and formalization**:
  - `exists_discFPKSIRC_neg_of_cfl_only` (`DiscreteFPK.lean`) constructs a strictly positive initial condition ($m^i_0 \equiv 1/10 > 0$), positive epidemiological parameters ($\beta = \mu = \gamma = \delta = 1$, $\varepsilon = 1/2$, $\sigma_i = 1$), and zero drift ($\alpha \equiv 0$, satisfying `SatisfiesDiscCFL` and `SatisfiesDiscZeroBoundaryControl` on $T = 10$, $M = 1$, $N = 2$) whose exact discrete solution has $m^I_{1, 1/2} = -3/4 < 0$.
  - `IsDiscFPKSIRCSolution.nonneg_succ_of_step_bound` and `IsDiscFPKSIRCSolution.nonneg_of_apriori_cfl` (`DiscreteFPK.lean`) prove nonnegativity under `\eqref{eq_43}`, zero boundary drift, $2\tau\gamma \le 1$, $2\tau\delta \le 1$, and the *a priori* mass-controlled bound $2\tau(\beta \|m_0\|_{1,h}/h + \mu) \le 1$.

### 4. Omitted CFL and Zero-Boundary-Drift Hypotheses in Discrete $L^1$ Stability (`Proposition 2`, lines 575–594)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 575–594)**: Proposition 2 states
  $$\max_{0 \le k \le M} \|m^{i,h}(t_k,\cdot)\|_{1,h} \le \|m^i_0(\cdot)\|_{1,h} + T \max_{0 \le k \le M} \|f^{i,h}(t_k,\cdot)\|_{1,h}$$
  for `\eqref{eq_39}`–`\eqref{eq_41}` with `\eqref{eq_FPK_init}` and `\eqref{eq_30}`, without restating `\eqref{eq_43}` or the zero boundary drift condition `\eqref{eq_20}` ($\alpha^i_{k,0} = \alpha^i_{k,N} = 0$) in the proposition statement.
- **Note**: Both `\eqref{eq_43}` (ensuring $\mathbb{A}$ is an M-matrix and $\mathbb{B}^i_k \ge 0$) and $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (ensuring the column sums of $\mathbb{B}^i_k$ equal $1/\tau$ at the boundary cells $j = 0, N - 1$) are necessary for the discrete $L^1$ contraction bound.
- **Counterexample and formalization**:
  - `exists_discFPKSIRC_violates_L1_bound_without_cfl` and `exists_discFPKSIRC_violates_L1_bound_without_zero_boundary` (`DiscreteFPK.lean`) construct exact discrete solutions with $f^{i,h} \equiv 0$ on $(T, M, N) = (1, 1, 2)$ where $\|m^S(t_1,\cdot)\|_{1,h} > \|m^S_0\|_{1,h}$ when either `\eqref{eq_43}` or $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ is omitted.
  - `IsDiscFPKSIRCSolution.sup_gridL1Norm_le` and `IsDiscFPKSIRCSolution.sup_gridL1Norm_le_all` (`DiscreteFPK.lean`) establish the sharp discrete $L^1(0,1)$ bound under `SatisfiesDiscCFL` and `SatisfiesDiscZeroBoundaryControl`.

### 5. Missing $\tau$ Scaling in the Discrete Infected Terminal Condition (`\eqref{eq_57}`, lines 669–676)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 669–676)**: Equation `\eqref{eq_57}` writes $\mathbb{A} v^{I,h}_{M,\cdot} = m^{I,h}_{M,\cdot}$ for $i = I$.
- **Note**: In the discrete Lagrangian `\eqref{eq_51}`–`\eqref{eq_52}` (lines 629–641), the FPK constraint inner products carry a factor of $\tau$, so the terminal boundary term is $\tau \langle m^{I,h}_{M,\cdot}, \mathbb{A} v^{I,h}_{M,\cdot} \rangle$, whereas the terminal cost in `\eqref{eq_47}` (line 602) is $\frac{h}{2} \sum_{j=0}^{N-1} (m^{I,h}_{M,j+1/2})^2 = \frac{1}{2} \langle m^{I,h}_{M,\cdot}, m^{I,h}_{M,\cdot} \rangle$. Differentiating `\eqref{eq_52}` with respect to $m^{I,h}_{M,\cdot}$ therefore gives
  $$\tau \mathbb{A} v^{I,h}_{M,\cdot} = m^{I,h}_{M,\cdot}.$$
- **Formalization**: `hasDerivAt_discMfgLagrangian_m_last_I` (`DiscreteHJB.lean`) proves that stationarity of `discMfgLagrangian` in $m^I_M$ is equivalent to $\tau \mathbb{A} v^I_M = m^I_M$ (`IsDiscHJBScaledSolution`), alongside `IsDiscHJBSolution` for the unscaled equation `\eqref{eq_57}`.

### 6. Omitted Zero-Boundary-Drift Hypothesis and $\tau$ Factor in Discrete $L^\infty$ Stability (`Proposition 3`, lines 678–705)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 678–705)**: Proposition 3 states under `\eqref{eq_43}` that
  $$\max_{0 \le k \le M} \|v^{i,h}(t_k,\cdot)\|_{\infty,h} \le T \max_{0 \le k \le M} \|z^{i,h}(t_k,\cdot)\|_{\infty,h} \quad (i \in \{S,R,C\}),$$
  $$\max_{0 \le k \le M} \|v^{I,h}(t_k,\cdot)\|_{\infty,h} \le \|m^I(t_M,\cdot)\|_{\infty,h} + T \max_{0 \le k \le M} \|z^{I,h}(t_k,\cdot)\|_{\infty,h}.$$
- **Discrepancies**:
  1. Backward $\ell_\infty$ stability of `\eqref{eq_54}` requires $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (`\eqref{eq_20}`) so that the row sums of $(\mathbb{B}^i_{k+1})^T$ equal $1/\tau$ at boundary cells $j = 0, N - 1$.
  2. Under unscaled `\eqref{eq_57}` ($\mathbb{A} v^I_M = m^I_M$), the proof's own estimate `\eqref{eq_Asessm2_2}` (line 703) gives $\|v^{I,h}(t_k,\cdot)\|_{\infty,h} \le \tau \|m^{I,h}(t_M,\cdot)\|_{\infty,h} + (M - k)\tau \|z^{I,h}(t_k,\cdot)\|_{\infty,h}$, which requires $\tau \le 1$ to bound $\tau \|m^{I,h}(t_M,\cdot)\|_{\infty,h}$ by $\|m^{I,h}(t_M,\cdot)\|_{\infty,h}$; under the variationally consistent scaled condition $\tau \mathbb{A} v^I_M = m^I_M$, $\|v^{I,h}(t_M,\cdot)\|_{\infty,h} \le \|m^{I,h}(t_M,\cdot)\|_{\infty,h}$ holds for all $\tau > 0$.
- **Counterexample and formalization**:
  - `exists_discHJB_violates_linfty_bound_without_zero_boundary_S` (`DiscreteHJB.lean`) constructs a solution of `IsDiscHJBSolution` on $(M, N, T) = (2, 2, 2)$ satisfying both CFL conditions `\eqref{eq_43}` with $\alpha^S_{k,0} = 1/8 \ne 0$ that violates the $S$-compartment bound.
  - `exists_discHJB_violates_linfty_bound_I_of_tau_gt_one` (`DiscreteHJB.lean`) constructs a solution of `IsDiscHJBSolution` on $(M, N, T) = (1, 2, 10)$ ($\tau = 10 > 1$) satisfying `\eqref{eq_43}` and zero boundary drift that violates the $\tau$-unscaled $I$-compartment bound.
  - `IsDiscHJBSolution.sup_gridLinftyNorm_le_of_ne_I`, `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_tau`, `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_of_timeStep_le_one`, and `IsDiscHJBScaledSolution.sup_gridLinftyNorm_I_le` (`DiscreteHJB.lean`) establish the sharp discrete $L^\infty$ bounds.

## Source & Attribution

- **Title**: *Mean field game for modeling of COVID-19 spread*
- **Author(s)**: Viktoriya Petrakova, Olga Krivorotko
- **Copyright**: Copyright © 2021 Viktoriya Petrakova, Olga Krivorotko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12313 (`arXiv:2112.12313v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126271; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All definitions, analytical results, finite-difference stability/conservation/optimality theorems, counterexamples, and regional parameter benchmarks are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, imported through the top-level module `Papers/arxiv_2112_12313.lean`. Empirical trajectory plots comparing numerical curves with Novosibirsk epidemiological time series (Figures 2–4) and external inverse-problem parameter fitting procedures lie outside the scope of the formalized mathematical statements; all underlying continuous and discrete models, propositions, and parameter datasets (Tables 1–3, `\eqref{eq_1}`–`\eqref{eq_65}`) are covered. See `## Formalization Notes` for localized statement discrepancies in the discrete scheme and Propositions 1–3.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2112_12313`:

- [`Papers/arxiv_2112_12313.lean`](Papers/arxiv_2112_12313/): top-level umbrella module exporting all seven submodules.
- [`Papers/arxiv_2112_12313/ContinuousSIRC.lean`](Papers/arxiv_2112_12313/ContinuousSIRC.lean): macroscopic SIRC compartmental ODE (`\eqref{eq_1}`), total mass conservation, nonnegativity, reduction to SIRS at $\varepsilon = 1$, piecewise-polynomial strategy cost $F_i$ and unique derivative inverse (`\eqref{eq_12}`–`\eqref{eq_13}`, `\eqref{eq_25}`), state payment $g_i$ and partial derivatives (`\eqref{eq_14}`), external corrective control $\rho_i$ (`\eqref{eq_26}`–`\eqref{eq_27}`), and smooth Neumann-compatible initial densities (`\eqref{eq_init}`, `\eqref{eq_65}`).
- [`Papers/arxiv_2112_12313/ContinuousMFG.lean`](Papers/arxiv_2112_12313/ContinuousMFG.lean): single-population 1D Fokker–Planck PDE (`\eqref{eq_5}`–`\eqref{eq_7}`), spatial four-compartment MFG-SIRC PDE system (`\eqref{eq_8}`–`\eqref{eq_10}`), reduction of total compartment density to the scalar Fokker–Planck equation, total population mass conservation, objective functional $J$ (`\eqref{eq_11}`), weak residuals (`\eqref{eq_15}`–`\eqref{eq_18}`), and 2D spacetime integration by parts under boundary conditions `\eqref{eq_19}`–`\eqref{eq_20}`.
- [`Papers/arxiv_2112_12313/OptimalityMFG.lean`](Papers/arxiv_2112_12313/OptimalityMFG.lean): saddle-point Lagrangian $\mathfrak{I}$ (`\eqref{eq_21}`–`\eqref{eq_22}`), coupled Hamilton–Jacobi–Bellman system (`\eqref{eq_23}`–`\eqref{eq_24}`) via directional first variations in $m_i$, unique optimal feedback control (`\eqref{eq_25}`), and external corrective control optimality (`\eqref{eq_28}`–`\eqref{eq_29}`).
- [`Papers/arxiv_2112_12313/ShaydurovMatrix.lean`](Papers/arxiv_2112_12313/ShaydurovMatrix.lean): uniform space-time grid, homogeneous Neumann ghost extension (`\eqref{eq_30}`), piecewise-linear spatial reconstruction, discrete $L^1$ and $L^\infty$ grid norms (`\eqref{eq_50}`), Shaydurov advection-diffusion matrices $\mathbb{A}$, $\mathbb{B}_k^i$, and $\mathfrak{A}^i$ (`\eqref{eq_34}`–`\eqref{eq_43}`), M-matrix and inverse $\ell_\infty$ bounds (Remark 1), shifted weight conservation (`\eqref{eq_Assesm1_1}`), and $O(\tau + h^2)$ Taylor consistency (Remark 3).
- [`Papers/arxiv_2112_12313/DiscreteFPK.lean`](Papers/arxiv_2112_12313/DiscreteFPK.lean): advection-diffusion operator split (`\eqref{eq_31}`–`\eqref{eq_33}`), coupled discrete FPK-SIRC scheme (`\eqref{eq_39}`–`\eqref{eq_43}`, `\eqref{eq_FPK_init}`), unique solvability, discrete total mass conservation (`\eqref{eq_44}`, Remark 2), discrete nonnegativity counterexample and sharp repaired step-size bounds (Proposition 1), discrete $L^1(0, 1)$ stability counterexamples and sharp bounds (Proposition 2), and the three-period Novosibirsk dataset and benchmark.
- [`Papers/arxiv_2112_12313/DiscreteHJB.lean`](Papers/arxiv_2112_12313/DiscreteHJB.lean): discrete objective functional $J^h$ (`\eqref{eq_47}`–`\eqref{eq_48}`), discrete weak FPK residual and summation by parts (`\eqref{eq_51}`), discrete saddle-point Lagrangian $\mathfrak{I}^h$ (`\eqref{eq_52}`–`\eqref{eq_53}`), backward adjoint HJB system (`\eqref{eq_54}`–`\eqref{eq_57}`), discrete $L^\infty$ counterexamples and sharp amended bounds (Proposition 3, `\eqref{eq_Asessm2_1}`–`\eqref{eq_Asessm2_2}`), and discrete feedback control optimality (`\eqref{eq_58}`).
- [`Papers/arxiv_2112_12313/DiscreteExternalControl.lean`](Papers/arxiv_2112_12313/DiscreteExternalControl.lean): discrete external corrective control (`\eqref{eq_59}`), preservation of discrete CFL and zero boundary drift, discrete external objective functional and Lagrangian (`\eqref{eq_60}`–`\eqref{eq_62}`), piecewise external optimality characterization, forward-backward policy iteration fixed-point equivalence, second-order spatial gradient/midpoint consistency, and Novosibirsk benchmarks.
