# Time-Series Estimation from Randomly Time-Warped Observations (`arXiv:2112.01464v1`)

Lean 4 formalization of İlker Bayram, *Time-Series Estimation from Randomly Time-Warped
Observations* (`arXiv:2112.01464v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical discrepancies between the compiled LaTeX source of İlker
Bayram, *Time-Series Estimation from Randomly Time-Warped Observations* (`arXiv:2112.01464v1`,
`main.tex`), and the mathematically valid statements formalized in
Lean 4.

### 1. Variance of the Gaussian Kernel in Proposition 1 (`prop:average`, `main.tex:146`)

- **Source statement (`main.tex:137-146`)**: Under the additive warping model
  $g_k(t) = t + u_k(t)$ where $u_k$ is sampled from a zero-mean stationary Gaussian process $U$
  with covariance $\mathbb{E}[U(t_0)U(t_1)] = h(t_0 - t_1)$ and squared-exponential kernel
  $h(t) = \alpha \exp(-t^2 / (2\sigma^2))$, Proposition 1 states that the almost-sure limit of the
  ensemble average $\bar{f}_N(t)$ is $(f \ast q)(t)$, where $q(t)$ is a centered normal density
  with variance $1 / h(0) = 1 / \alpha$.
- **Note**: Evaluating the covariance kernel at $t_0 = t_1 = t$ gives
  $\mathrm{Var}(U(t)) = \mathbb{E}[U(t)^2] = h(0) = \alpha$, so $u_1(t) \sim \mathcal{N}(0, \alpha)$
  has variance $\alpha$ rather than its reciprocal $1 / \alpha$.
- **Counterexample**: Take the integrable test function $f(x) = \exp(-x^2 / 2)$ and variance
  parameter $\alpha = 2$ ($v = h(0) = 2$). At $t = 0$, convolution with the true marginal
  Gaussian density $q_2$ yields $(f \star q_2)(0) = 1 / \sqrt{3}$, whereas convolution with the
  reciprocal-variance density $q_{1/2}$ yields $(f \star q_{1/2})(0) = \sqrt{2 / 3} \ne 1 / \sqrt{3}$.
  This inequality is formalized and proved in
  `Papers.arxiv_2112_01464.propAverage_reciprocal_variance_counterexample`
  ([`EnsembleAverage.lean`](Papers/arxiv_2112_01464/EnsembleAverage.lean)).
- **Formalization**: `Papers.arxiv_2112_01464.integral_comp_add_gaussianReal`,
  `Papers.arxiv_2112_01464.expectation_warpedObservation_eq_convolution`, and
  `Papers.arxiv_2112_01464.ensembleAverage_tendsto_ae_convolution` state the result with the
  marginal variance parameter $v$ (equal to $h(0) = \alpha$ when $u_1(t) \sim \mathcal{N}(0, \alpha)$).

### 2. Diagonal Entry Index in the Laplacian Definition (`main.tex:228`)

- **Source statement (`main.tex:225-230`)**: The diagonal entry $L(i, i)$ of the graph Laplacian
  is printed as $\sum_{k \ne i} w_{ij}$ (with free index $j$ instead of the summation index $k$).
- **Discrepancy & repair**: This is a pure subscript misprint; the author's own pseudocode in
  Algorithm 2 (`main.tex:310`, $L_{ii} \gets -\sum_{j \ne i} L_{ji}$) uses the standard row-sum
  formula $\sum_{k \ne i} w_{ik}$. `SimpleGraph.edgeWeightLapMatrix`
  ([`WeightedLaplacian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/WeightedLaplacian.lean))
  uses $\sum_{k \ne i} w(i, k)$.

## Source & Attribution

- **Title**: *Time-Series Estimation from Randomly Time-Warped Observations*
- **Author(s)**: İlker Bayram
- **Copyright**: Copyright © 2021 İlker Bayram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01464 (`arXiv:2112.01464v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2112_01464.lean`](Papers/arxiv_2112_01464/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2112_01464/EnsembleAverage.lean`](Papers/arxiv_2112_01464/EnsembleAverage.lean):
  - Time-warped observation model $f_k(t) = f(g_k(t)) + n_k(t)$, additive Gaussian shifts
    $g_k(t) = t + u_k(t)$, and squared-exponential covariance kernel
    $h(t) = \alpha \exp(-t^2 / (2\sigma^2))$ (`sqExpKernel`, `warpedObservation`, `additiveWarp`).
  - **Proposition 1 (`prop:average`)**: Almost-sure convergence of the ensemble average
    $\bar{f}_N(t)$ to the Gaussian convolution $(f \star q_v)(t)$ (`ensembleAverage_tendsto_ae_convolution`),
    Lipschitz blurring bound (`norm_convolution_gaussianPDFReal_sub_le_of_lipschitz`), and a
    compiling counterexample (`propAverage_reciprocal_variance_counterexample`) documenting the
    variance reciprocal misprint $1/\alpha$ vs. $\alpha$ (see `## Formalization Notes`).
  - **Section 2.1**: Feasibility events $E_{N,\varepsilon}$, $\tilde{E}_{N,\delta}$, and
    $E'_{N,\delta}$ (`normFeasibleEvent`, `singularityWarpEvent`, `uniformWarpEvent`) with
    event inclusions and measure monotonicity bounds.
- [`Papers/arxiv_2112_01464/DirichletCentrality.lean`](Papers/arxiv_2112_01464/DirichletCentrality.lean):
  - Discrete heat diffusion steady state (`discreteHeatStep_steadyState_iff`) and two-terminal
    discrete Dirichlet temperature field (`dirichletRandomVar`, `dirichletRandomVar_mem_Icc`).
  - **Proposition 2**: Boundary-swap symmetry $X(i_1, i_0) = \mathbf{1} - X(i_0, i_1)$
    (`dirichletRandomVar_swap`) and expectation identity $\mathbb{E}[X_k] = 1/2$ under any
    swap-invariant probability measure on distinct seed pairs (`expected_dirichletRandomVar_eq_half`,
    `expected_dirichletRandomVar_uniform_eq_half`).
  - **Algorithm 1 (`algo:center`)**: Sample-variance inverse centrality score `algoCenter`,
    bounds (`algoCenter_nonneg`, `algoCenter_le`), and expectation formula (`expected_algoCenter_eq`).
  - **Example 1 (`ex:dirichlet`)**: 4-neighbor rectangular grid Laplacian (`grid4Weights`) and
    an asymmetric L-shaped grid arc (`asymmetricArcSet`) whose Euclidean average lies outside the
    set (`asymmetricArcSet_mean_not_mem`) while its minimum-variance central vertex lies inside
    (`asymmetricArcSet_center_lt_endpoints`).
- [`Papers/arxiv_2112_01464/EstimationAlgorithm.lean`](Papers/arxiv_2112_01464/EstimationAlgorithm.lean):
  - **Algorithm 2 (`algo:Lap`)**: Symmetrized $M$-nearest-neighbor Gaussian affinity and
    Lafon–Keller–Coifman density-normalized graph Laplacian (`algoLap`), with symmetry
    (`algoLap_isSymm`), zero row sums (`algoLap_mulVec_one_eq_zero`), positive semidefiniteness
    (`algoLap_posSemidef`), and the Section 3.4 row-sparsity bound (`algoLap_row_nonzero_card_le`).
  - **Algorithm 3 (`algo:complete`)**: Centrality-ranked top-$K$ prototype averaging
    (`algoComplete`), range/convex-hull membership (`algoComplete_one_mem_range`,
    `algoComplete_mem_convexHull`), and $\ell_2$ error bound (`algoComplete_norm_sub_le`).
  - **Section 5 (`sec:outlook`)**: Tapered partition-of-unity overlap-add windowing
    (`overlapAddEstimate`, `overlapAddEstimate_eq_of_exact`, `abs_overlapAddEstimate_sub_le`).
- [`PaperLib/Combinatorics/SimpleGraph/WeightedLaplacian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/WeightedLaplacian.lean):
  Reusable weighted graph Laplacian matrix, quadratic form, support-graph kernel characterization,
  and two-terminal discrete Dirichlet existence, uniqueness, maximum principle, and boundary-swap
  duality.

## Mathematical Scope

All mathematical definitions, propositions, algorithms, complexity sparsity bounds, and structural
examples in Sections 2, 3, and 5 of `arXiv:2112.01464v1` are formalized under standard Lean
axioms. Empirical signal-processing demonstrations on the MIT-BIH ECG and pulse-oximetry PPG
recordings in Section 4 (`sec:experiment`) are experimental evaluations rather than mathematical
theorems and are not part of the formalization. Two minor typographical discrepancies in the
source preprint are documented with repairs in `## Formalization Notes`.
