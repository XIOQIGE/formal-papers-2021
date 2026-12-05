# Formalization of `arXiv:2108.12772v1`

## Formalization Notes

1. **Appendix A (``, first unnumbered display after `` in `vcfd.tex`) — Extra $u'(x)$ factor in the compensating integral**:
   - **Original statement**: In decomposing the 1D non-symmetric fractional gradient integral by adding and subtracting the Taylor counterterm
     $$\frac{(y - x)\,w(y - x)\,[u(x) + u'(x)(y - x)]}{|y - x|^{\beta(x) + 2}},$$
     the second compensating integral is written with an extra outer factor $u'(x)$:
     $$+ u'(x) \int_\Omega \frac{(y - x)\,w(y - x)\,[u(x) + u'(x)(y - x)]}{|y - x|^{\beta(x) + 2}}\,dy.$$
   - **Note**: Because the integrand already carries $u'(x)(y - x)$ (while the odd $u(x)(y - x)$ part integrates to zero over symmetric neighborhoods), multiplying the integral by $u'(x)$ produces $u'(x)^2 \int_\Omega w(y - x)/|y - x|^{\beta(x)}\,dy$ whenever $u'(x) \notin \{0, 1\}$, rather than the subsequent simplified expression $+ u'(x) \int_\Omega w(y - x)/|y - x|^{\beta(x)}\,dy$ in ``.
   - **Counterexample and formalization**: For $u(y) = 2 y$ at $x = 0$ ($u(0) = 0$, $u'(0) = 2$) on $S = (-1, 1)$ with $\delta = 1$ and $\beta = 1/2$, the outer factor $u'(0) = 2$ doubles the strictly positive compensating integral (`Papers.arxiv_2108_12772.erratum_appA_eq51_counterexample` in `Papers/arxiv_2108_12772/Singularity1D.lean`). Removing the spurious outer $u'(x)$ factor yields the exact identity `Papers.arxiv_2108_12772.integral_desingNonSymm1D_eq` and regularized splitting `Papers.arxiv_2108_12772.nonSymmOp1D_eq_regularized_add`.

2. **Appendix A (`` in `vcfd.tex`) — Common prefactor $-\kappa(x_i)\omega(x_i)$ in the forward flux difference**:
   - **Original statement**: Starting from $Q^\beta(x_i) \approx -\kappa(x_i)\omega(x_i)\,F_i$ (``), the forward difference $\frac{1}{h}(Q^\beta(x_{i+1}) - Q^\beta(x_i))$ in `` is written with a single common prefactor $-\kappa(x_i)\omega(x_i)$ multiplying both the $x_{i+1}$ and $x_i$ terms.
   - **Note**: When the product $\kappa(x)\omega(x)$ varies spatially ($\kappa(x_{i+1})\omega(x_{i+1}) \ne \kappa(x_i)\omega(x_i)$) and $F_{i+1} \ne 0$, the exact forward difference $(Q^\beta(x_{i+1}) - Q^\beta(x_i))/h$ differs from the common-prefactor formula by $-\frac{\kappa(x_{i+1})\omega(x_{i+1}) - \kappa(x_i)\omega(x_i)}{h}\,F_{i+1}$ (an $O(1)$ discrepancy in $\frac{dQ^\beta}{dx}$ unless $\kappa(x_{i+1})\omega(x_{i+1}) = \kappa(x_i)\omega(x_i)$).
   - **Counterexample and formalization**: For $\kappa_i = 1$, $\kappa_{i+1} = 2$, $\omega_i = \omega_{i+1} = 1$, $h = 1$, $F_i = 0$, and $F_{i+1} = 1$, the exact flux difference equals $-2$ whereas `` yields $-1$ (`Papers.arxiv_2108_12772.erratum_appA_eq58_counterexample` in `Papers/arxiv_2108_12772/Singularity1D.lean`). The exact identity and necessary-and-sufficient equality criterion are proved in `Papers.arxiv_2108_12772.nonSymmDiscOp1D_eq_paperEq58_sub` and `Papers.arxiv_2108_12772.nonSymmDiscOp1D_eq_paperEq58_iff`.

## Source & Attribution

- **Title**: *Space-Fractional Diffusion with Variable Order and Diffusivity: Discretization and Direct Solution Strategies*
- **Author(s)**: Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes
- **Copyright**: Copyright © 2021 Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12772 (`arXiv:2108.12772v1`, `vcfd.tex`); arXiv `math.NA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical formulations, singularity-subtraction regularizations, finite-difference/quadrature discretizations, tile low-rank (TLR) matrix approximations, left-looking block Cholesky solver, and numerical benchmark profiles of `arXiv:2108.12772v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All declarations in `Papers/arxiv_2108_12772/` live inside `namespace Papers.arxiv_2108_12772` and are re-exported from `Papers/arxiv_2108_12772.lean`.

Empirical timing/memory plots and benchmark tables from Section 6 (hardware wall-clock timings on Xeon processors, plotted error curves, and empirical rank histograms) are represented via their underlying mathematical definitions, two-grid convergence-order formulas, storage/flop complexity bounds, and smooth coefficient profiles rather than empirical run-log data.

## Module Map

### Paper Modules (`Papers/arxiv_2108_12772/`)

- `Papers/arxiv_2108_12772.lean`: Root umbrella module re-exporting all five paper modules below.
- `Papers/arxiv_2108_12772/Formulation.lean`: Section 2 symmetric nonlocal vector calculus ($\mathcal{D}$, $\mathcal{D}^*$, $L^2$-adjointness, Green's first identity, operator symmetry, energy nonnegativity, geometric-mean diffusivity $a(x, y) = \sqrt{\kappa(x)\kappa(y)}$, variable-order kernel $\gamma(x, y)$, homogeneous Dirichlet volume-constraint splitting on $\Omega \cup \Omega_0$, constant-coefficient fractional Laplacian reduction), Section 2.2 non-symmetric fractional gradient $\nabla^\beta$, scaling factor $\omega(x) > 0$, nonlocal flux $\mathbf{Q}^\beta$, and Section 6 smooth 1D/2D bump profiles (`bump1D`, `bump2D`, `kappa1DExample`, `beta1DExample`, `kappa2DExample`, `beta2DExample`).
- `Papers/arxiv_2108_12772/Window.lean`: Degree-7 Hermite radial window polynomial $p(t) = 1 - 35 t^4 + 84 t^5 - 70 t^6 + 20 t^7$ (`fig:window`), $C^3$ regularity and $O(|r|^4)$ flatness at the origin of $w_\delta(r)$, 1D odd-function cancellation, exact closed-form 1D analytic window integrals, and $n$-dimensional coordinate-reflection/swap symmetries and weighted radial integrability.
- `Papers/arxiv_2108_12772/Singularity1D.lean`: Section 3.1 variable-diffusivity desingularization, Taylor cancellation limit at $y = x$, generalized second-derivative stencil $\overline{u''_i}$ (`eq:ubar1d`), symmetric discrete operator $A = B + D + C$, Section 3.2 variable-order logarithmic desingularization and symmetrized $(C + C^{\mathsf{T}})/2$, and Appendix A non-symmetric 1D regularization and discrete flux operators (including exact repairs for two Appendix A algebraic slips; see `## Formalization Notes`).
- `Papers/arxiv_2108_12772/SingularityND.lean`: Section 4.1 $n$-dimensional variable-diffusivity desingularization, vanishing of odd linear and off-diagonal cross-coordinate integrals via coordinate reflections, reduction to the $n$-direction sum $\sum_{d=1}^n \overline{\partial^2_{dd} u_i}\,w_\delta(\|r\|)\,r_d^2 / \|r\|^{n + 2\beta}$, $n = 1$ specialization, $(2n + 1)$-point Cartesian stencil decomposition $A = B + D + C$ (5-point in 2D, 7-point in 3D, and scaled discrete Laplacian reduction for constant diffusivity), and Section 4.2 $n$-dimensional variable-order logarithmic desingularization.
- `Papers/arxiv_2108_12772/TLRCholesky.lean`: Section 5.1 admissibility condition (`eq:admissibility`), exponential Chebyshev low-rank decay (`eq:kernel_err`, `eq:block_error`) for both symmetric ($\sigma = n + 2\beta$) and non-symmetric ($\sigma = n + 1 + \beta$) kernels, `TLRMatrix` assembly and Frobenius error bounds, $O(k N^{1.5})$ storage complexity (with the $N = 512^2$, $m = 1024$, $n_b = 256$ witness), recursive power-of-two KD-tree clustering, Section 5.2 positive definiteness of the discretized operator, left-looking block Cholesky factorization (`alg:left_cholesky`) and low-rank Schur update identity (`eq:45`) with $O(k N^2)$ arithmetic complexity, and Section 6 two-grid convergence order $p = \log_2(\|e^h\| / \|e^{h/2}\|)$ and end-to-end 2D benchmark theorem.

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/NumericalAnalysis/Approximation/TensorChebyshev.lean`: Axis-aligned boxes `AxisBox n`, separation distance `boxDist`, admissibility predicate `IsAdmissibleBoxes`, uniform Chebyshev-zero Lagrange basis bound $|\ell_j(t)| \le 2$, and tensor-product Chebyshev interpolation error bounds on hyperrectangles.
- `PaperLib/NumericalAnalysis/Approximation/TensorChebyshevKernel.lean`: Analytic continuation of $\|y - x\|^{-\sigma}$ to Bernstein ellipses $\mathcal{E}_{1 + 1/(2\eta)}$ on admissible box pairs, exponential kernel approximation decay $O((4\eta / (4\eta + 1))^d)$, explicit rank-$d^n$ low-rank factors, Frobenius block error bounds, and positive/negative admissibility witnesses.
- `PaperLib/NumericalAnalysis/LinearAlgebra/BlockCholesky.lean`: Tile decomposition (`Matrix.tile`, `Matrix.ofTiles`), positive-definite left-looking block Cholesky factorization (`Matrix.PosDef.leftLookingCholesky`), Schur-complement positive definiteness preservation, exact factorization $L L^{\mathsf{T}} = A$, low-rank tile update identity, and positive/indefinite matrix witnesses.
