# Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear Systems

Lean 4 formalization of Edward Kim, Stanley Bak, and Parasara Sridhar Duggirala, *Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear Systems* (`arXiv:2105.11796v1`).

## Scope

All formalized definitions, algorithms, examples, and soundness theorems in `Papers.arxiv_2105_11796` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 3 (Preliminaries)**: Discrete-time trajectories and reachable sets (`trajectory`, `reachableSet`), generator-representation parallelotopes (`GenParallelotope`) and their equivalence with translated `Convex.zonotope`s, half-space parallelotopes (`HalfSpaceParallelotope`), vertex-based conversion from half-space to generator representation (`toGenParallelotope`) and the exact set-equivalence theorem (`toGenParallelotope_toSet_eq`), parallelotope bundles (`ParallelotopeBundle`, `SharedTemplateBundle`), and conservative box optimization upper bounds (`BoxUpperBoundSolver`, `exactBoxSolver`).
- **Section 4.1 & Algorithm 1 (Manual Static Reachability)**: Box-domain directional reformulation, `TransformBundle` (`transformBundle`), one-step soundness (`transformBundle_sound`, Lemma 1), and multi-step soundness (`staticReachability_sound`, Algorithm 1).
- **Section 4.2 & Algorithm 2 (Automatic Dynamic Reachability)**: Exact linear image transformation (`linear_image_halfSpaceParallelotope`), bundle support maximization (`IsSupportPoint`, `BundleSupportOracle`, `compactBundleSupportOracle`, `getSupportPoints`), local linear approximation via Moore–Penrose pseudoinverse (`approxLinearTrans` using `Matrix.pinv`), principal component analysis directions via symmetric covariance spectral decomposition (`pcaTemplate` using `Matrix.IsHermitian.eigenvectorUnitary`), template lifespan `L` refinement (`transformBundleBlocks_anti_templates`, `dynamicReachStep_anti_lifespan`), and multi-step soundness (`dynamicReachability_sound`, Algorithm 2).
- **Examples 1–2 & Section 5 Benchmarks**: Concrete 2D parallelotope vertex and generator calculations (Example 1), axis-aligned and diagonal direction combinatorics $n + 2\binom{n}{2} = n^2$ and $\binom{n^2}{n}$ (Example 2), the six Table 1 initial boxes, and the 7-dimensional COVID supermodel dynamics with concrete static and dynamic reachability soundness theorems. (Empirical runtime and volume comparison plots in Section 5 are experimental benchmarks rather than mathematical theorems.)

## Module Map

- `Papers/arxiv_2105_11796/Defs.lean`: Discrete-time systems, reachable sets, generator and half-space parallelotopes, representation equivalence, parallelotope bundles, and box optimization solvers.
- `Papers/arxiv_2105_11796/StaticReachability.lean`: `TransformBundle` (`transformBundle`), Lemma 1 (`transformBundle_sound`), and multi-step static reachability (`staticReachability_sound`).
- `Papers/arxiv_2105_11796/DynamicReachability.lean`: Support point extraction, Moore–Penrose linear approximation, PCA template construction, lifespan refinement, and multi-step dynamic reachability (`dynamicReachability_sound`).
- `Papers/arxiv_2105_11796/ExamplesAndBenchmarks.lean`: Worked examples (Examples 1 and 2), diagonal template counting theorems, Table 1 initial boxes, and the 7D COVID supermodel benchmark.

## Formalization Notes

- **Algorithm 2 template update and matrix orientation (`DynamicReachability.lean`)**:
  - *Singular least-squares fallback*: In Algorithm 2 (`algorithm_new.tex:35–36`), the local linear transition fit $A = X' X^\dagger$ can be singular in degenerate configurations, in which case $A^{-1}$ is not invertible. To preserve template nonsingularity (`IsUnit`) unconditionally across all steps, `updateLinearTemplate` guards the update $\Lambda \mapsto \Lambda A^{-1}$ with `if IsUnit A then Λ * A⁻¹ else Λ`.
  - *Row-vs-column template orientation*: In Section 3 (`prelims.tex:43, 71`) and Section 4.2 (`theory.tex:133`), parallelotope templates $\Lambda \in \mathbb{R}^{n \times n}$ store template directions as rows ($c_l \le \Lambda x \le c_u$, transforming as $\Lambda \mapsto \Lambda A^{-1}$), whereas Algorithm 2's pseudocode (`algorithm_new.tex:29, 38`) uses column-stacking notation (`hstack`, $T_{*,i}$). The formalization consistently adopts the row-template convention so that `updateLinearTemplate` and `dynamicReachStep` align directly with `HalfSpaceParallelotope` and `linear_image_halfSpaceParallelotope`.
- **Section 5 benchmarks and source-text clarifications (`ExamplesAndBenchmarks.lean`)**:
  - *COVID-19 supermodel parameters*: Table 1 (`evaluation.tex:52`) lists the 7D COVID supermodel parameters as $\beta = 0.05$, $\gamma = 0.0$, $\Delta = 0.08$, whereas the accompanying prose (`evaluation.tex:75`) specifies $\beta = 0.25$, $\gamma = 0.02$, $\Delta = 0.1$. Continuity of `covidSupermodelStep` is proved parametrically in $(\beta, \gamma, \eta, \Delta)$, and the concrete static and dynamic reachability soundness theorems adopt the prose parameter values.
  - *Jet Engine initial box*: The initial interval for $y$ in Table 1 (`evaluation.tex:44`), printed with a comma typo as $y \in [0,8, 1.2]$, is formalized as $[0.8, 1.2]$.
  - *COVID-19 supermodel Eq. (9)*: The dynamics in Eq. (9) are transcribed verbatim from the source, including the printed $A'$ term in `evaluation.tex:68`.

## Source & Attribution

- **Title**: *Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear Systems*
- **Author(s)**: Edward Kim, Stanley Bak, Parasara Sridhar Duggirala
- **Copyright**: Copyright © 2021 Edward Kim, Stanley Bak, Parasara Sridhar Duggirala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11796 (`arXiv:2105.11796v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
