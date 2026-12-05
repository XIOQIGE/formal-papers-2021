# A Note on Averaging Prediction Accuracy, Green's Functions and Other Kernels

Lean 4 formalization of `arXiv:2111.08146v1` under standard Lean axioms.

## Formalization Notes

The notes below record a minor formula discrepancy observed in the compiled LaTeX source of
J. Galvis, F. Hernández-Romero, and F. Gómez, *"A note on averaging prediction accuracy, Green's
functions and other kernels"*, `arXiv:2111.08146v1`.

### 1. Definite Integral Endpoint Term in Example 1 (Section 2.3, Equation (11))

- **Source location**: `main.tex`, lines 404–412, Example 1,
  Equation (11) (``), version `arXiv:2111.08146v1`.
- **Printed statement**: For integer $p \ge 1$, $\lambda = 1$, and $y \in (0, 1]$, Equation (11)
  writes
  $$K_\psi(y) = \int_0^{(1-y)^p} \frac{1}{2(1 - s^{1/p})} \, ds
    = \frac{1}{2} p \left( -\log(y) + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
      \frac{(-1)^\ell}{\ell} x^\ell \right).$$
- **Formalization note**: Substituting $u = 1 - s^{1/p}$ ($s = (1 - u)^p$,
  $ds = -p (1 - u)^{p-1} \, du$) transforms the definite integral over $s \in [0, (1 - y)^p]$ into
  $$\frac{1}{2} p \int_y^1 \frac{(1 - u)^{p-1}}{u} \, du
    = \frac{1}{2} p \int_y^1 \left( \frac{1}{u} + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
      (-1)^\ell u^{\ell - 1} \right) du.$$
  Evaluating the antiderivative $\log u + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
  \frac{(-1)^\ell}{\ell} u^\ell$ between the lower limit $u = y$ and the upper limit $u = 1$ gives
  $$K_\psi(y) = \frac{1}{2} p \left( -\log(y) + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
    \frac{(-1)^\ell}{\ell} (1 - y^\ell) \right).$$
  In the printed right-hand side of Equation (11), the factor $(1 - y^\ell)$ from taking the
  difference between the upper limit $u = 1$ and lower limit $u = y$ is written as $x^\ell$ (with
  $x$ for $y$). In particular, at the boundary point $y = 1 \in (0, 1]$, the upper limit of
  integration $(1 - y)^p$ is $0$, so the integral $K_\psi(1)$ vanishes (as shown by the green curve
  in Figure 1 of the paper), whereas the printed right-hand side evaluates to $-1$ for $p = 2$ and
  $-9/4$ for $p = 3$.
- **Lean counterexample and amended statement**
  (`Papers/arxiv_2111_08146/PredictionAccuracy.lean`):
  - `Papers.arxiv_2111_08146.example1KernelIntegral_ne_example1KernelPrintedRHS_at_one`:
    at $p = 2$ and $y = 1 \in (0, 1]$, `example1KernelIntegral 2 1 = 0` whereas
    `example1KernelPrintedRHS 2 1 = -1`, so `example1KernelIntegral 2 1 ≠ example1KernelPrintedRHS 2 1`.
  - `Papers.arxiv_2111_08146.example1KernelIntegral_ne_example1KernelPrintedRHS_three_at_one`:
    at $p = 3$ and $y = 1 \in (0, 1]$, `example1KernelIntegral 3 1 = 0` whereas
    `example1KernelPrintedRHS 3 1 = -9 / 4`, so
    `example1KernelIntegral 3 1 ≠ example1KernelPrintedRHS 3 1`.
  - `Papers.arxiv_2111_08146.example1KernelIntegral_eq_example1KernelFormula`:
    for every integer $p \ge 1$ and every $y \in (0, 1]$,
    `example1KernelIntegral (p : ℝ) y = example1KernelFormula p y`.

## Source & Attribution

- **Title**: *A note on averaging prediction accuracy, Green's functions and other kernels*
- **Author(s)**: J. Galvis, Freddy Hernández-Romero, Francisco Gómez
- **Copyright**: Copyright © 2021 J. Galvis, Freddy Hernández-Romero, Francisco Gómez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08146 (`arXiv:2111.08146v1`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, identities, examples, remarks, and theorems of `arXiv:2111.08146v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Averaging prediction accuracy (Section 2)**:
   - Superlevel sets $[\psi > r] = \psi^{-1}((r, +\infty))$ and maximizer sets $B^* = \phi^{-1}(\{R\}) \cap A$.
   - The hit rate $H_\phi(B) = (\int_B \phi) / (\int_A \phi)$ and Prediction Accuracy Index $\mathrm{PAI}_\phi(B) = H_\phi(B) / (|B| / |A|) = (\fint_B \phi) / (\fint_A \phi)$, benchmark evaluations ($B = A$, $|B|/|A| = 0.5$ with $H_\phi(B) = 0.5$, and $|B|/|A| = 0.2$ with $H_\phi(B) = 0.8$), and the three subregion maximization properties showing that maximizing $\mathrm{PAI}_\phi(B)$ over Borel subsets is ill-posed when $|B^*| = 0$.
   - Penalized PAI $\mathrm{PPAI}_\phi(B) = \lambda(B)\mathrm{PAI}_\phi(B)$, power penalization $(|B|/|A|)^{1-\alpha}\mathrm{PAI}_\phi(B)$, and the layered-cake inner-product identity (Equation (2)) for averages of PPAI over nested subregions $B_N \subseteq B_{N-1} \subseteq \cdots \subseteq B_1$.
   - The level-$s$ threshold $r(s)$, level-$s$ hot spot subregion $B_s(\psi) = [\psi > r(s)] \cap A$, level-$s$ PPAI $p(s; \psi, \phi)$, its five unpenalized properties, discrete and continuous averages $P_N(\psi, \phi)$ and $P(\psi, \phi) = \int_0^1 p(s; \psi, \phi) \, ds$, the Fubini inner-product representation $P(\psi, \phi) = (\fint_A \phi)^{-1} \int \phi(\mathbf{y}) K_\psi(\mathbf{y}) \, d\mathbf{y}$ (Equation (8)), and Example 1 ($\psi(x) = \frac{1}{2} p (1 - |x|)^{p-1}$ on $[-1, 1]$).

2. **The integral average transform and Poisson's equation (Section 3)**:
   - The integral average transform $u(\mathbf{x}) = \int_{\mathbb{R}} \lambda(s, \mathbf{x}) \fint_{B_{s, \mathbf{x}}} f(\mathbf{y}) \, d\mathbf{y} \, ds$ (Equation (12)), its Fubini equivalence with integration against the two-variable kernel $K(\mathbf{y}, \mathbf{x}) = \int_{\mathbb{R}} \frac{\lambda(s, \mathbf{x})}{|B_{s, \mathbf{x}}|} \mathbf{1}_{B_{s, \mathbf{x}}}(\mathbf{y}) \, ds$ (Theorem 3.1), and the inverse level-set representation of any positive kernel $K(\mathbf{y}, \mathbf{x})$ as an integral average transform using $B_{s, \mathbf{x}} = \{ \mathbf{z} : s^{-1/q} < K(\mathbf{z}, \mathbf{x}) \}$ and $\lambda(s, \mathbf{x}) = \frac{1}{q s^{1/q + 1}} |B_{s, \mathbf{x}}|$.
   - The Euclidean ball family $B_s(\mathbf{x}) = \{ \mathbf{z} \in \mathbb{R}^n : \|\mathbf{z} - \mathbf{x}\| < s \}$ with volume-to-surface-area weight $\lambda(s, \mathbf{x}) = \frac{|B_s(\mathbf{x})|}{|\partial B_s(\mathbf{x})|} = \frac{s}{n}$, explicit evaluation of the truncated kernel $K_R(\mathbf{y}, \mathbf{x}) = C_n(R) + G(\mathbf{y}, \mathbf{x})$ for $n = 2$ and $n \ge 3$ (Equations (16)–(18)), and convergence to the Newtonian fundamental solution $G(\mathbf{y}, \mathbf{x})$ as $R \to \infty$ for $n \ge 3$.
   - The whole-space Poisson equation $-\Delta u = f$ on $\mathbb{R}^n$ ($n \ge 3$) for the ball integral average transform $u(\mathbf{x}) = \int_0^\infty \frac{s}{n} \fint_{B_s(\mathbf{x})} f(\mathbf{y}) \, d\mathbf{y} \, ds$ (Theorem 3.2), along with its two-dimensional truncated counterpart $-\Delta u_R(\mathbf{x}) = f(\mathbf{x})$ for $R \ge R_0 + \|\mathbf{x}\| + \epsilon$ (Remark 3).
   - The generalized mean value property (Theorem 3.3, Equation (22)) for solutions of $-\Delta u = f$ in $B_R(\mathbf{x}_0)$:
     $$u(\mathbf{x}_0) = \fint_{\partial B_R(\mathbf{x}_0)} u(\mathbf{y}) \, d\sigma(\mathbf{y}) + \int_0^R \frac{s}{n} \fint_{B_s(\mathbf{x}_0)} f(\mathbf{y}) \, d\mathbf{y} \, ds.$$
   - Half-space Dirichlet Poisson solutions $-\Delta u = f$ in $\mathbb{R}^n_+$ with $u = 0$ on $\partial \mathbb{R}^n_+$ represented both via cut-ball averages over $B_s(\mathbf{x}) \setminus B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$ (Theorem 3.4 and Remark 4) and via full-ball averages of the odd reflection extension $Ef$ (Theorem 3.5).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (``): Averaging prediction accuracy (Subsections 2.1–2.3, Equations (1)–(11), Example 1) | `Papers/arxiv_2111_08146/PredictionAccuracy.lean` | `superlevelSet`, `maximizerSet`, `hitRate`, `pai`, `pai_eq_setAverage_div`, `pai_le_div_setAverage`, `pai_le_pai_of_subset_maximizerSet`, `exists_strict_subregion_pai_lt`, `ppai`, `ppaiPow`, `avgPPAI`, `layeredKernel`, `avgPPAI_eq_integral_layeredKernel`, `levelThreshold`, `levelSubregion`, `levelPPAI`, `discreteAvgPPAI`, `avgLevelPPAI`, `densityKernel`, `avgLevelPPAI_eq_integral_densityKernel`, `example1Density`, `example1Threshold`, `example1KernelIntegral`, `example1KernelFormula`, `example1KernelIntegral_eq_example1KernelFormula` |
| Section 3 (``): The integral average transform & fundamental solution of Laplace equation (Subsection 3.1, Equations (12)–(25), Theorems 3.1–3.5, Remarks 2–5) | `Papers/arxiv_2111_08146/IntegralAverageTransform.lean` | `integralAverageTransform`, `iatKernel`, `integralAverageTransform_eq_integral_iatKernel`, `sublevelRegion`, `kernelLevelRegion`, `kernelLevelWeight`, `integral_kernelLevelWeight_eq_kernel`, `laplaceWeight`, `truncatedLaplaceKernel`, `laplaceTruncConst`, `laplaceFundamentalSol`, `truncatedLaplaceKernel_eq_add_laplaceFundamentalSol`, `poissonBallIAT`, `laplacian_poissonBallIAT`, `laplacian_truncatedPoissonBallIAT_two`, `mean_value_poisson_ball`, `halfSpaceCutBallIAT`, `oddHalfSpaceExt`, `halfSpaceExtIAT`, `halfSpaceCutBallIAT_eq_halfSpaceExtIAT`, `laplacian_halfSpaceCutBallIAT`, `halfSpaceCutBallIAT_eq_zero_of_mem_halfSpaceBoundary`, `laplacian_halfSpaceExtIAT`, `halfSpaceExtIAT_eq_zero_of_mem_halfSpaceBoundary` |
| Umbrella re-export | `Papers/arxiv_2111_08146.lean` | Re-exports all declarations under `namespace Papers.arxiv_2111_08146` |
