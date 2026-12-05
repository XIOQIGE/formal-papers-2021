# Eigensolution Analysis of Immersed Boundary Method Based on Volume Penalization (`arXiv:2107.10155v1`)

## Formalization Notes

1. **Section 3.2, Eq. (17) (``, `ms.tex`, line 242)**:
   - **Note**: Under the semi-discrete evolution $d\boldsymbol{u}_n / dt = \boldsymbol{M}\boldsymbol{u}_n$ and the non-dimensional convective time per degree of freedom $\tau^* = t c (P + 1) / h$ defined at line 240, applying the chain rule gives
     $$\tilde{\omega}^* = \left(\frac{d \log \|\boldsymbol{u}_n\|}{d\tau^*}\right)_{\tau^* = 0} = \frac{h}{c (P + 1)} \mathrm{Re}\!\left[\frac{(\boldsymbol{u}_{n,0})^\dagger \boldsymbol{M} \boldsymbol{u}_{n,0}}{(\boldsymbol{u}_{n,0})^\dagger \boldsymbol{u}_{n,0}}\right].$$
     Equation (17) at line 242 writes $\frac{1}{P + 1}$ in place of $\frac{h}{c(P + 1)}$, omitting the physical-to-nondimensional scaling factor $h / c$. Consequently, literal Eq. (17) agrees with the exact derivative if and only if $h = c$ or the real part of the Rayleigh quotient vanishes (`shortTermDiffusionPaperEq17_eq_exact_iff` in `Papers/arxiv_2107_10155/NonModalRayleigh.lean`).
   - **Counterexample and formalization**: For the paper's $P = 0$ upwind flux reconstruction setup with $c = 1$, $N = 40$ elements on $[-1, 1]$ ($h = 2 / 40 = 0.05$), and wavenumber $k h = \pi$, the exact derivative of $\log \|\boldsymbol{u}_n(\tau^*)\|$ at $\tau^* = 0$ equals $-2$ (matching the $P = 0$ von Neumann modified wavenumber), whereas literal Eq. (17) yields $-40$ (`paperEq17_ne_shortTermDiffusionExact_witness`, repaired by `shortTermDiffusionExact` and `hasDerivAt_log_norm_nondim` in `Papers/arxiv_2107_10155/NonModalRayleigh.lean`).

2. **Appendix A.2, Eq. (``, `ms.tex`, line 786)**:
   - **Note**: The first equality in `` writes
     $$\tilde{f}^{I,R}_n = \frac{\tilde{f}^{D,R}_n + \tilde{f}^{D,L}_{n+1}}{2} - \frac{1}{2}\lambda |c| (\tilde{u}^R_n - \tilde{u}^L_{n+1}),$$
     which has the sign of the interface jump $(\tilde{u}^R_n - \tilde{u}^L_{n+1})$ inverted relative to the bilinear form on the right-hand side of the same display,
     $$\frac{1}{2}(c + \lambda |c|)\boldsymbol{l}^T(1)\tilde{\boldsymbol{u}}_n + \frac{1}{2}(c - \lambda |c|)\boldsymbol{l}^T(-1)\tilde{\boldsymbol{u}}_{n+1}.$$
     The two expressions agree if and only if $\lambda = 0$, $c = 0$, or $\tilde{u}^R_n = \tilde{u}^L_{n+1}$ (`eq_intfluxr_literal_eq_bilinear_iff` in `Papers/arxiv_2107_10155/FluxReconstruction.lean`).
   - **Counterexample and formalization**: For $c = 1$, $\lambda = 1$, $\tilde{u}^R_n = 1$, and $\tilde{u}^L_{n+1} = 0$, the literal middle expression evaluates to $0$, whereas the bilinear form on the right-hand side evaluates to $1$ (`eq_intfluxr_literal_ne_bilinear`, repaired by `laxFriedrichsInterfaceFluxRight` and `laxFriedrichsInterfaceFluxRight_bilinear` in `Papers/arxiv_2107_10155/FluxReconstruction.lean`, which match interface conservation `laxFriedrichsInterfaceFluxRight_eq_left` and the local matrices `(L, C, R)` in lines 837–845).

## Source & Attribution

- **Title**: *Eigensolution analysis of immersed boundary method based on volume penalization: applications to high-order schemes*
- **Author(s)**: Jiaqing Kou, Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer
- **Copyright**: Copyright © 2021 Jiaqing Kou, Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10155 (`arXiv:2107.10155v1`); DOI: https://doi.org/10.1016/j.jcp.2021.110817; Journal of Computational Physics (Elsevier)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the analytical definitions, algebraic identities, spectral and non-modal formulas, stability bounds, and high-order flux reconstruction (FR) formulations of Jiaqing Kou, Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer, *Eigensolution analysis of immersed boundary method based on volume penalization: applications to high-order schemes* (`arXiv:2107.10155v1`, `ms.tex`), proved in Lean 4 under standard Lean axioms.

- **Formalized analytical content**:
  - Continuous 1D linear advection equation, harmonic plane waves, volume-penalized solid indicator mask, exact damped wave solutions inside a no-slip solid region, and penalization/discretization error convergence (Section 2.1–2.2, Eqs. (1)–(9)).
  - Semi-discrete modified frequency and modified wavenumber, global $N$-element periodic/Bloch IBM operator matrix, Bloch–Floquet lifting of elemental eigenmodes, solid-ratio wavenumber rescaling $\hat{k} = k / (1 - r)$, IBM-induced dissipation subtraction $\gamma = \gamma_{\mathrm{IBM}} + \gamma_{\mathrm{FR}}^*$, and exact $P = 0$ upwind loop dispersion (Sections 3.1, 3.3, and 4.1, Eqs. (10)–(15) and (18)–(21)).
  - Non-dimensional convective time $\tau^* = t c (P + 1) / h$, complex Rayleigh quotient (bridged to `ContinuousLinearMap.rayleighQuotient`), exact matrix-exponential logarithmic derivative at $\tau^* = 0$, consistency with von Neumann modal analysis on eigenvectors and at $P = 0$, diagonal volume-penalization damping shift, and analysis of the non-dimensionalization factor in Eq. (17) (Section 3.2, Eqs. (16)–(17)).
  - Fully-discrete three-stage, third-order explicit Runge–Kutta (RK3) amplification operator derived from explicit order-3 `ButcherTableau 3` and Shu–Osher `shuOsherStages`, modified wavenumber and spectral stability equivalence $\mathrm{Im}(k^*_m) \le 0 \iff \|\lambda_m\| \le 1$, CFL number parameterizations, and sharp bounds $0.4 \Delta t < \eta_{\mathrm{critical}} < 0.5 \Delta t$ for the critical penalization threshold (Sections 3.4 and 4.1, Eqs. (22)–(24)).
  - Viscous volume-penalized 1D advection with second-order artificial viscosity inside the solid, discrete mean squared error, two-dimensional compressible Navier–Stokes volume-penalization source terms, and circular-cylinder solid ratio and viscosity scaling predictors (Sections 4.2–4.3, Eqs. (25)–(29)).
  - One-dimensional flux reconstruction spatial discretization on $[-1, 1]$, Gauss–Legendre solution nodes, Lagrange nodal/flux interpolation, Lax–Friedrichs numerical interface fluxes (bridged to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`), canonical Radau correction polynomials, weak DG orthogonality equivalence, and local $(L, C, R)$ matrix decomposition (Appendix A).
- **Outside scope**: Floating-point PDE solver runs, empirical curve fits from numerical experiments, and plotting figures in Section 4 (`Figures 2–18`) are computational experiments rather than mathematical theorems; their underlying exact formulas, benchmark parameter values, and analytical bounds are formalized.

## Module Map

All declarations live in `namespace Papers.arxiv_2107_10155`:

- `Papers/arxiv_2107_10155.lean`: Root module re-exporting all formalization leaves.
- `Papers/arxiv_2107_10155/AdvectionPDE.lean`: Continuous 1D linear advection equation, harmonic waves, volume penalization mask, damped solid wave decay, and total error bounds (Section 2.1–2.2).
- `Papers/arxiv_2107_10155/BlochGlobalOperator.lean`: Semi-discrete modified wavenumber, global $N$-element periodic/Bloch IBM operator, Bloch mode lifting, solid-ratio wavenumber rescaling, IBM dissipation subtraction, and $P = 0$ upwind loop dispersion (Sections 3.1, 3.3, and 4.1).
- `Papers/arxiv_2107_10155/NonModalRayleigh.lean`: Non-dimensional convective time, complex Rayleigh quotient, matrix-exponential norm derivative, diagonal penalty shift, and Eq. (17) scaling discrepancy witness (Section 3.2).
- `Papers/arxiv_2107_10155/FullyDiscreteRK3.lean`: Three-stage third-order Runge–Kutta amplification matrix, fully-discrete modified wavenumber, CFL benchmarks, and critical penalization bounds $0.4 \Delta t < \eta_{\mathrm{critical}} < 0.5 \Delta t$ (Sections 3.4 and 4.1).
- `Papers/arxiv_2107_10155/ViscousAndNavierStokesIBM.lean`: Viscous volume penalization, discrete mean squared error, 2D compressible Navier–Stokes IBM source terms, and circular-cylinder benchmark geometry and scaling predictors (Sections 4.2–4.3).
- `Papers/arxiv_2107_10155/FluxReconstruction.lean`: Reference cell maps, Gauss nodes, Lagrange basis, Lax–Friedrichs interface fluxes, Radau correction polynomials, weak DG equivalence, and local $(L, C, R)$ matrices (Appendix A).
