# Time-Dependent Stochastic Basis Adaptation for Uncertainty Quantification

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the mathematical framework, basis-adaptation derivations,
domain-decomposition formulations, constitutive equations, and sparse-grid collocation counts from
`arXiv:2103.03316v1`.

## Source & Attribution

- **Title**: *Time-dependent stochastic basis adaptation for uncertainty quantification*
- **Authors**: Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky
- **Source**: [https://arxiv.org/abs/2103.03316](https://arxiv.org/abs/2103.03316)
  (`arXiv:2103.03316v1`, dated 2021-03-04)
- **Copyright**: Copyright © 2021 Ramakrishna Tipireddy, Panos Stinis, and Alexandre M.
  Tartakovsky (Pacific Northwest National Laboratory, operated by Battelle for the U.S. Department
  of Energy under Contract DE-AC05-76RL01830), retained under the Creative Commons Attribution 4.0
  International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_03316.lean` and
  `Papers/arxiv_2103_03316/*.lean`) together with `README.md` and `formalization.yaml` constitute an
  AI-generated mathematical formalization adapted and translated into Lean 4 from the preprint
  `arXiv:2103.03316v1`. No endorsement by, or affiliation with, the original authors, Battelle,
  Pacific Northwest National Laboratory, the University of Illinois Urbana-Champaign, or the U.S.
  Department of Energy is implied.

## Scope Disclosure

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 2 (`UniformHermiteCounterexample.lean`, `StochasticExpansions.lean`)**: general
    time-dependent SPDE operator and boundary formulation (`eq:spdeop`, `eq:spdebc`), log-normal
    random diffusivity $a(x, \omega) = \exp(g(x, \omega))$ (`TauCeti.Probability.logNormalMeasure`),
    truncated Karhunen–Loève (KL) expansion (`eq:gkl`) associated with the Fredholm covariance
    integral eigenvalue equation (`eq:eig`) and $L^2(D)$ spatial orthonormality (`eq:ortho`)
    together with exact mean, covariance, variance, Gaussian-process, and log-normal marginal
    identities (`isGaussianProcess_truncatedKL`, `hasLaw_lognormalTruncatedKL`), and truncated
    multivariate Hermite polynomial chaos (PC) expansions (`eq:pce_a`, `eq:pce_u`, `eq:innprod`)
    along product standard Gaussian random vectors (`TauCeti.gaussianHermitePiBasis` and
    `ProbabilityTheory.HasLaw.gaussianVectorHermite`) with exact expectation, Parseval $L^2$-norm,
    and variance formulas (`covariance_fieldTruncatedPC`, `variance_fieldTruncatedPC`).
  - **Section 3 (`BasisAdaptationDefs.lean`, `BasisAdaptation.lean`,
    `BasisAdaptationGaussian.lean`, `SynthesisWitness.lean`)**: linear-order PC surrogate
    (`RK:eq:pce_ug2`, `linearPC_eq_truncatedPCEval`), non-overlapping spatial domain decomposition
    (`eq:dd`) and subdomain indicator restriction (`RK:eq:pce_ug_s`), subdomain covariance kernel
    (`RK:eq:cov_ug`, proved PSD via `IsCovarianceKernel`), unconditional spectral construction of
    the sorted Hilbert KL eigensystem $(\mu_i^s(t), \phi_i^s(t, \cdot))$ from the symmetric
    positive semidefinite spatial Gram matrix (`Matrix.gram ℝ`) together with its concrete
    $L^2(D_s, \mu)$ Fredholm integral-operator bridge (`eq:cov_cg`) and a.e. PC-to-KL bridge
    (`ae_linearPC_eq_kl_reconstruction`), exact derivation of the time-dependent linear
    basis-adaptation map $\eta_i^s(t) = \sum_{j=1}^d a_{ij}^s(t) \xi_j$ (`eq:pce_eta`,
    `eq:eta_xi`), row orthonormality of $A^s(t)$, pushforward invariance of the product standard
    Gaussian law under reduced adaptation matrices (`hasLaw_reducedAdapt_pi_gaussianReal`),
    orthonormality of the multivariate Hermite chaos basis in $\boldsymbol{\eta}^s(t)$
    (`orthonormal_reducedAdapt_hermite`), stochastic $L^2(P)$ orthonormality, exact Hilbert KL
    reconstruction (`RK:eq:ugkl`), exact $r$-term tail-eigenvalue truncation residual $\sum_{i \ge
    r} \mu_i^s(t)$ (`truncation_energy_eq_tail_sum`, `integral_kl_reduced_error_norm_sq_gaussian`),
    and a genuine Hilbert-KL analytical separation theorem between time-dependent and fixed basis
    adaptation (`timeVarying_vs_fixed_basis_separation_hilbertKL`).
  - **Section 4.1 & Section 5.1 (`LinearDiffusionDD.lean`, `LinearDiffusionBenchmark.lean`)**:
    classical 1D linear time-dependent diffusion PDE (`eqn:1d_diff`, `RK:eqn:rich_boundary`) and
    its subdomain restriction (`eqn:1d_diff_dd`, `RK:eqn:rich_nl`), the $0$/$1$ interface
    superposition principle, equivalence between interior interface flux continuity and a
    tridiagonal (`Matrix.IsTridiagonal`) linear algebraic system
    (`fluxContinuity_iff_interfaceLinearSystem`, `subdomainSuperposition_fluxContinuity_iff`),
    piecewise global subdomain gluing (`linearDiffusion_dd_global_gluing`), dynamic $L^2$ and
    spatial Dirichlet energy dissipation (`hasDerivAt_l2_energy_linearDiffusion_diff`), Section 5.1
    boundary/initial conditions (`RK:eqn:rich_nl_boundary`, `RK:eqn:rich_nl_initial`), exponential
    covariance kernel and log-normal diffusivity process (`exists_linearBenchmark_lognormal_process`),
    the Figure 1 four-subdomain partition of $(0, 1]$ (`linearBenchmarkFourSubdomains`,
    `linearBenchmarkNodes`), and the exact harmonic-resistance steady state
    (`linearDiffusionSteadyState`, `isLinearDiffusionSol_steadyState`).
  - **Section 4.2 & Section 5.2 (`RichardsEquation.lean`, `RichardsBenchmark.lean`)**: classical 1D
    nonlinear Richards diffusion PDE (`eqn:1d_richards`, `RK:eqn:rich_boundary2`), van Genuchten
    water-retention and van Genuchten–Mualem hydraulic conductivity constitutive equations
    (`eq:vg_Se`, `eq:vg_K`) with positivity, saturation bounds, and strict monotonicity, formal
    proofs that both the nonlinear Richards flux operator and PDE solutions violate linear
    superposition (`richards_superposition_fails`, `richards_pde_superposition_fails`), iterative
    subdomain interface-matching equivalence (`IsRichardsInterfaceMatched`,
    `isRichardsInterfaceMatched_fixedPoint_iff`) and global piecewise gluing
    (`glueRichardsSubdomains`, `IsRichardsInterfaceMatched.glue_global_properties`), hydrostatic
    equilibrium solutions (`isRichardsSol_hydrostatic`), and the Section 5.2 exponential-covariance
    log-normal hydraulic conductivity process (`exists_richardsBenchmark_lognormal_process`).
  - **Section 5 (`SparseGridCost.lean`, `SynthesisWitness.lean`)**: Smolyak sparse-grid
    collocation point count hierarchy (`smolyakGridCount`) with dimension/level monotonicity,
    closed-form polynomial formulas, canonical equivalence with `SparseGrid.smolyakPointCount` for
    levels $1 \le L \le 4$ (`smolyakGridCount_eq_smolyakPointCount_of_le_four`) verifying the exact
    simulation counts $21$ ($d = 10$, level $2$), $781$ ($r = 5$, level $5$), $3124 = 4 \times 781$,
    and $8761$ ($d = 10$, level $5$), plus joint non-degenerate intended-domain synthesis witnesses
    across all sections (`exists_intendedDomain_basisAdaptation_witness`,
    `exists_fourSubdomain_interface_steadyState_witness`,
    `exists_section5_stochastic_benchmarks_witness`).
- **Outside formalization scope**:
  - Empirical floating-point PDE discretizations, iterative solver trajectories, kernel-density
    PDF curves, and space-time error colormaps reported in Figures 2–6 of Section 5, together with
    narrative background and future-work remarks in Section 1 and Section 6.

## Formalization Notes

- **Section 2.1 (``, `main.tex` lines 88, 95–98,
  107, and 120–124, `arXiv:2103.03316v1`) — Uniform input variables vs. Hermite polynomial chaos
  orthonormality**:
  - Lines 88 and 95–98 introduce $g(x, \omega)$ as a Gaussian random field approximated by the
    truncated Karhunen–Loève expansion (`eq:gkl`), and lines 120–124 state that
    $\{\psi_i(\boldsymbol{\xi})\}$ are multivariate Hermite polynomials that are orthonormal in
    $L^2(P)$ (``). In between, line 107 states that the input random variables
    $\xi_i$ are uniformly distributed. Under any non-degenerate uniform distribution $[a, b]$ ($a <
    b$), multivariate probabilists' Hermite polynomials fail $L^2$-orthonormality (the orthogonal
    Askey family for uniform laws is normalized Legendre polynomials, not Hermite polynomials),
    and nontrivial linear combinations of independent uniform variables are not Gaussian.
  - **Formalized counterexamples**:
    - `Papers.arxiv_2103_03316.integral_uniform_hermiteOne_sq_ne_one` verifies that under
      $\mathrm{Unif}[-1, 1]$, $H_1(x) = x$ has squared $L^2$ norm $\frac{1}{3} \ne 1$.
    - `Papers.arxiv_2103_03316.integral_unitVarUniform_hermiteTwo_sq_ne_one` and
      `Papers.arxiv_2103_03316.exists_zeroMean_unitVar_uniform_law` verify that even under the
      zero-mean unit-variance uniform law $\mathrm{Unif}[-\sqrt{3}, \sqrt{3}]$ (satisfying
      $\mathbb{E}[\xi] = 0$ and $\mathbb{E}[\xi^2] = 1$), the normalized degree-2 Hermite polynomial
      $(x^2 - 1)/\sqrt{2}$ has squared $L^2$ norm $\frac{2}{5} \ne 1$.
    - `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform`,
      `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform_measure`, and
      `Papers.arxiv_2103_03316.not_orthonormal_mvHermite_uniform_pi` show that no non-degenerate
      product uniform measure makes the multivariate probabilists' Hermite basis orthonormal.
  - **Formalized resolution**:
    - Exact Hermite polynomial chaos orthonormality (`inner_gaussianVectorHermite_eq_delta`,
      `integral_gaussianVectorHermite_mul_eq_delta`), Parseval identity (`norm_sq_truncatedPC`),
      Gaussianity of the truncated KL expansion (`isGaussianProcess_truncatedKL`), log-normal
      marginal laws (`hasLaw_lognormalTruncatedKL`), and Gaussian subspace invariance under basis
      adaptation (`HilbertKLBasis.hasLaw_reducedAdapt_pi_gaussianReal`,
      `HilbertKLBasis.orthonormal_reducedAdapt_hermite`) are proved for the product standard
      Gaussian law $\bigotimes_{i} \mathcal{N}(0, 1)$, matching $g(x, \omega)$ being Gaussian and
      `eq:innprod`. Second-moment formulas (`integral_truncatedKL`, `cov_truncatedKL`,
      `var_truncatedKL`, `HilbertKLBasis.adaptedVar_orthonormal_L2`) are proved in full generality
      for arbitrary zero-mean $L^2$-orthonormal input variables.

## Module Map

| Paper section | Lean module | Contents |
| :--- | :--- | :--- |
| Section 2.1 (`sec:pce`) | `Papers/arxiv_2103_03316/UniformHermiteCounterexample.lean` | Uniform-measure counterexamples for Hermite polynomial orthonormality (`not_orthonormal_mvHermite_uniform_pi`) |
| Section 2 (`sec:spde`, `sec:pce`) | `Papers/arxiv_2103_03316/StochasticExpansions.lean` | SPDE operator/boundary predicates, log-normal random fields, truncated KL moments/Gaussianity, and multivariate Hermite PC expansions |
| Section 3 (`sec:ba_time`) | `Papers/arxiv_2103_03316/BasisAdaptationDefs.lean` | Core definitions and `@[simp]`/`_def` API for linear PC surrogates, domain decomposition, subdomain covariance, and `HilbertKLBasis` |
| Section 3 (`sec:ba_time`) | `Papers/arxiv_2103_03316/BasisAdaptation.lean` | Subdomain Gram matrix PSD, unconditional `HilbertKLBasis` existence, exact adaptation matrix derivation, $L^2(P)$ orthonormality, and KL reconstruction |
| Section 3 (`sec:ba_time`) | `Papers/arxiv_2103_03316/BasisAdaptationGaussian.lean` | Pushforward invariance of product standard Gaussian law, reduced-dimension Hermite chaos orthonormality, truncation residual energy, and time-varying vs. fixed basis separation |
| Section 4.1 (`sec:dd`) | `Papers/arxiv_2103_03316/LinearDiffusionDD.lean` | 1D linear diffusion PDE, $0$/$1$ interface superposition, tridiagonal (`Matrix.IsTridiagonal`) interface linear system, and global subdomain gluing |
| Section 5.1 (`sec:numerical`) | `Papers/arxiv_2103_03316/LinearDiffusionBenchmark.lean` | Dynamic $L^2$ and spatial Dirichlet energy dissipation, §5.1 benchmark data, Figure 1 four-subdomain partition, log-normal diffusivity process, and steady state |
| Section 4.2 (`sec:1d_richards`) | `Papers/arxiv_2103_03316/RichardsEquation.lean` | 1D Richards equation, van Genuchten water retention and hydraulic conductivity bounds/monotonicity, hydrostatic solution, and nonlinearity counterexamples |
| Section 4.2 & 5.2 (`sec:1d_richards`, `sec:numerical`) | `Papers/arxiv_2103_03316/RichardsBenchmark.lean` | Iterative Richards DD interface matching (`IsRichardsInterfaceMatched`), piecewise gluing (`glueRichardsSubdomains`), and §5.2 exponential-covariance log-normal process |
| Section 5 (`sec:numerical`) | `Papers/arxiv_2103_03316/SparseGridCost.lean` | Smolyak sparse-grid collocation cardinality recurrences, canonical `SparseGrid.smolyakPointCount` bridge, and verification of $21$, $781$, $3124$, and $8761$ simulation counts |
| Sections 2–5 synthesis | `Papers/arxiv_2103_03316/SynthesisWitness.lean` | Concrete $L^2(D_s, \mu)$ Fredholm eigenvalue and linear-PC bridges plus joint Gaussian, 4-subdomain DD steady-state, and §5 benchmark witnesses |
| Paper umbrella | `Papers/arxiv_2103_03316.lean` | Public re-export of all paper modules |
