# Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions

Lean 4 formalization of James V. Burke and Qiuying Lin, *Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions* (`arXiv:2107.04918v1`, 2021).

## Formalization Notes

All theorem, lemma, corollary, and equation numbers below refer to the compiled source `main.tex` of James V. Burke and Qiuying Lin, *Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions* (`arXiv:2107.04918v1`). Compiling Lean 4 counterexamples on genuine mathematical carriers satisfying all standing assumptions are provided in `Papers/arxiv_2107_04918/ErrataCounterexamples.lean` and `Papers/arxiv_2107_04918/NonVacuityWitness.lean`.

### 1. Lemma 1 (`main.tex`, Section 2.2, lines 574–599)

- **Source statement**: For a nonempty closed cone $K \subset \mathbb{R}^n$, the lemma asserts that (i) $K$ is pointed is equivalent to (ii) $K \cap (-K) = \{0\}$, without assuming that $K$ is convex.
- **Note**: While (i) $\implies$ (ii) holds for every cone (`IsPointedCone.inter_neg_eq_singleton_zero`), the converse (ii) $\implies$ (i) fails for non-convex closed cones in $\mathbb{R}^2$: for instance, the union of three rays spaced $120^\circ$ apart satisfies $K \cap (-K) = \{0\}$ even though three nonzero vectors along the rays sum to $0$.
- **Amended formalization**: `isPointedCone_iff_inter_neg_eq_singleton_zero` (`Papers/arxiv_2107_04918/ConesAndSubdifferentials.lean`) adds the convexity hypothesis `hconv : Convex ℝ K`, which holds in every downstream application in the paper.

### 2. Lemma 8 and Theorem 3 (`main.tex`, Section 2.4, lines 1039–1049 and 1082–1095)

- **Source statement**: For $f : \mathbb{R}^n \to \mathbb{R}$ continuous on $B_\delta(\bar{x})$ ($\delta > 0$) and $\mathcal{Q} \subset B_\delta(\bar{x})$ of full Lebesgue measure consisting of differentiability points of $f$, Lemma 8 asserts $\hat{\partial} f(\bar{x}) \subset G_\delta(\bar{x})$ (and Theorem 3 derives the gradient-hull intersection formulas) if *either* (i) $f$ is absolutely continuous on line segments in $B_\delta(\bar{x})$, *or* (ii) $\mathcal{Q}$ is open and $f$ is continuously differentiable on $\mathcal{Q}$.
- **Note**: Disjunct (ii) omits absolute continuity on line segments, allowing a continuous singular component supported on the closed measure-zero complement $B_\delta(\bar{x}) \setminus \mathcal{Q}$.
- **Counterexample (`erratum1_cantor_frechet_not_in_gradHull`)**: Take $n = 1$, $\bar{x} = 0$, $\delta = 1$, $f = \text{Cantor function}$ (`TauCeti.cantorFunction`), and $\mathcal{Q} = (-1, 1) \setminus \mathcal{C}$ where $\mathcal{C}$ is the middle-thirds Cantor set. Then $f$ is continuous on $(-1, 1)$, $\mathcal{Q}$ is open and of full Lebesgue measure in $(-1, 1)$, and $f$ is locally constant (hence $C^\infty$) on $\mathcal{Q}$ with $\nabla f(x) = 0$ for all $x \in \mathcal{Q}$, so $G_1(0) = \{0\}$. However, $f(z) \ge \frac{1}{2} z$ for all $z \in (-1, 1)$ and $f(0) = 0$, so $\frac{1}{2} \in \hat{\partial} f(0) \setminus G_1(0)$.
- **Amended formalization**: `innerFrechetSubdiff_subset_gradHull` (`Papers/arxiv_2107_04918/SubdifferentialApprox.lean`) retains the segmentwise absolute-continuity hypothesis `IsACOnSegmentsOn f (Metric.ball xbar δ)` (which is also propagated to `innerErealClarkeSubdiff_eq_iInter_gradHull`, `innerErealClarkeHorizonSubdiff_eq_iInter_horizonCone_gradHull`, Lemma 9, Lemma 11, and the main convergence theorems).

### 3. Lemma 11 (`main.tex`, Section 3.1, lines 1448–1471)

- **Source statement**: After obtaining $\eta > 0$ and $\delta > 0$ from Lemma 9, the lemma quantifies $\varepsilon > 0$ arbitrarily ("Moreover, given $\varepsilon > 0$, we can choose $\tau \in (0, \varepsilon/3)$...") and concludes that for all $x \in B_\tau(\bar{x})$ and $(x^1, \dots, x^m) \in \mathbb{V} \subset V_\varepsilon(\bar{x}, x, \delta)$, the Armijo step $\hat{t}$ satisfies $\min\{1, \gamma\varepsilon/3\} \le \hat{t}$.
- **Note**: In the proof (line 1482), Lemma 9 is applied to $G_\varepsilon(\bar{x})$, which requires $\varepsilon \in (0, \eta]$. When $\varepsilon > \eta$, $G_\varepsilon(\bar{x})$ can contain $0$ or gradients opposing the steepest-descent direction at $\bar{x}$.
- **Counterexample (`erratum2_large_eps_no_armijo_step`)**: Take $n = 1$, $f(x) = x^2$, $\bar{x} = 1$, $\beta = \gamma = \frac{1}{2}$, $m = 2$, and $\varepsilon = 2$. Then $f$ satisfies Hypothesis $\mathcal{H}$ and all three regularity conditions in Eq. `(11)` at $\bar{x} = 1$, while $0 = f'(0) \in G_2(1)$ gives $\rho_2(1) = 0$. For every $\delta > 0$ and every $\tau \in (0, 2/3)$, the nonempty open set $\mathbb{V} = (-r, -r/2)^2$ with $r = \min(1/4, \delta/2)$ satisfies $\mathbb{V} \subset V_2(1, x, \delta)$ for all $x \in B_\tau(1)$, yet every $(x^1, x^2) \in \mathbb{V}$ yields $g < 0$ and $d = +1$, for which $f(1 + t d) = (1 + t)^2 > 1 > f(1) - \beta t \|g\|$ for all $t > 0$.
- **Amended formalization**: `exists_stepsize_lower_bound` (`Papers/arxiv_2107_04918/GradientSampling.lean`) and `exists_stepsize_lower_bound_insert` (`Papers/arxiv_2107_04918/MainConvergence.lean`) restrict $\varepsilon \in (0, \eta]$ and include segmentwise absolute continuity.

### 4. Theorem 5 (`main.tex`, Section 3.1, lines 1517–1552)

- **Source statement**: States deterministic/almost-sure convergence of the GS Algorithm under standing hypothesis $\mathcal{H}$ without explicitly listing directional Lipschitzness in the theorem statement.
- **Note**: The proof invokes Lemma 6 (which requires pointedness of $\partial^\infty f(\bar{x})$, equivalently directional Lipschitzness) and Lemma 11 / Lemma 8 (which require segmentwise absolute continuity). In addition, the formalization takes `[Nontrivial H]` so that the ambient finite-dimensional Euclidean space is non-degenerate for unit-ball sampling and direction normalization.
- **Amended formalization**: `gs_convergence_deterministic` and `gs_convergence_ae` (`Papers/arxiv_2107_04918/MainConvergence.lean`) explicitly include `hf_dl : IsDirectionallyLipschitz (fun z => (f z : EReal))` and `[Nontrivial H]` alongside `hf_ac : IsACOnSegmentsOn f univ`.

### 5. Corollary 2 (`main.tex`, Section 3.1, lines 1670–1705)

- **Source statement**: When $0 < \varepsilon_{opt}$ and $0 < \nu_{opt}$, outcome (a) asserts $\mathrm{dist}(0 \mid \bar{\partial}_{\varepsilon_{opt}} f(x^{k_0})) \le \nu_{opt}$ and outcome (c) asserts $\nu_{opt} < \bar{\nu} := \inf_k \nu_k$ alongside convergence $x^k \to \bar{x}$ to a point violating Eq. `(11)`.
- **Note**: In step (iv) of the GS Algorithm (lines 1328–1329), termination requires both $\|g^k\|_2 \le \nu_{opt}$ and $\varepsilon_k \le \varepsilon_{opt}$. When $\varepsilon_0 > \varepsilon_{opt} > 0$, finitely many initial null steps with $\|g^k\|_2 \le \nu_k$ while $\varepsilon_k > \varepsilon_{opt}$ execute step (vi) ($\nu_{k+1} \gets \theta_\nu \nu_k$) without terminating, which can drive $\nu_k$ strictly below $\nu_{opt}$ (with $0 < \bar{\nu}$ remaining true because step (vi) still executes only finitely many times). Moreover, $g^{k_0}$ lies in the convex hull of sampled gradients in $\bar{\partial}_{\varepsilon_{opt}} f(x^{k_0})$, which need not itself be convex.
- **Counterexample (`erratum3_pos_tol_nubar_below_nuOpt`)**: Take $n = 1$, $f(x) = x^{1/3}$ for $x \ge 0$ and $f(x) = 10(-x)^{1/3}$ for $x < 0$ ($\mathcal{D} = \mathbb{R} \setminus \{0\}$), $\varepsilon_{opt} = 1$, $\nu_{opt} = 1/5$, $\varepsilon_0 = 4$, $\nu_0 = 1/4$, $\theta_\varepsilon = 1/2$, $\theta_\nu = 6/7$, $m = 2$, $\beta = \gamma = 1/2$, and $x^0 = 2$. At $k = 0, 1$, sampling at $x^k = 2$ gives $g^k = \frac{1}{3} 2^{-2/3} \in (1/5, 3/14) \subset (0, \nu_k)$ while $\varepsilon_k > 1$, so two null steps yield $\nu_2 = 9/49 < 1/5 = \nu_{opt}$ and $\varepsilon_2 = 1$. For $k \ge 2$, the Armijo iterates $x^2 = 2$ and $x^k = 2^{-(k-3)}$ ($k \ge 3$) satisfy $\|g^k\| > 1/5 = \nu_{opt} > \nu_k$, $f(x^k) \ge 0$, and $x^k \to 0$ with $0 \in \partial_C f(0)$, so outcomes (a) and (b) fail while outcome (c) holds with $\bar{\nu} = 9/49 < 1/5 = \nu_{opt}$.
- **Amended formalization**: `gs_convergence_pos_tol_ae` (`Papers/arxiv_2107_04918/ConvergenceCorollaries.lean`) wraps $\bar{\partial}_{\varepsilon_{opt}} f(x^{k_0})$ in `convexHull ℝ` in outcome (a), states $0 < \bar{\nu}$ (`∃ nubar > 0, ∀ k, nubar ≤ r.nu k`) in outcome (c), and inherits `hf_dl`, `hf_ac`, and `[Nontrivial H]` from Theorem 5.

### 6. Corollary 3 (`main.tex`, Section 3.1, lines 1722–1751)

- **Source statement**: When $\nu_{opt} = \nu_0 = 0$, $\varepsilon_{opt} = \varepsilon_0 > 0$, $\theta_\nu = 0$, and $\theta_\varepsilon = 1$, outcome (d) asserts that if the sequence $\{x^k\}$ is infinite with $\inf_{k \in J} \|g^k\| = 0$, then every cluster point $\bar{x}$ satisfies $0 \in \partial_C f(\bar{x})$.
- **Note**: Because $\theta_\varepsilon = 1$, the sampling radius $\varepsilon_k \equiv \varepsilon_{opt} > 0$ remains fixed rather than shrinking to $0$. When $x^{k_r} \to \bar{x}$ and $\|g^{k_r}\| \to 0$, Lemma 6 (a) places $0$ in $\bigcap_{\delta > 0} G_{\varepsilon_{opt} + \delta}(\bar{x})$, rather than in $\partial_C f(\bar{x})$.
- **Counterexample (`erratum4_fixed_radius_cluster_not_clarke_stationary`)**: Take $n = 2$, $f(x_1, x_2) = ((2x_1 - 1)^3 + 1)/6 + 100 x_2^2$ ($C^\infty$ on $\mathbb{R}^2$), $\varepsilon_{opt} = \varepsilon_0 = 1$, $\nu_{opt} = \nu_0 = 0$, $\theta_\nu = 0$, $\theta_\varepsilon = 1$, $m = 3$, and $\beta = \gamma = 1/2$. For $x^k = (0, 2^{-(k+2)})$ with samples $x^{k,i} = (1/2, 2^{-(k+2)}) \in B_1(x^k)$, we have $g^k = (0, 200 \cdot 2^{-(k+2)})$ with $\|g^k\| \to 0$, $d^k = (0, -1)$, $t_k = 2^{-(k+3)}$, and $x^k \to (0, 0) = \bar{x}$. At $\bar{x} = (0, 0)$, $(0, 0) \in \bigcap_{\delta > 0} G_{1 + \delta}(0, 0)$ (since $\nabla f(1/2, 0) = (0, 0)$), yet $\partial_C f(0, 0) = \{\nabla f(0, 0)\} = \{(1, 0)\} \not\ni (0, 0)$.
- **Amended formalization**: `gs_convergence_fixed_radius_ae` (`Papers/arxiv_2107_04918/ConvergenceCorollaries.lean`) states `(0 : H) ∈ ⋂ δ > 0, gradHull f D (P.epsOpt + δ) xbar` in outcome (d), clarifies non-termination in (a) and (c)–(d), and inherits `hf_dl`, `hf_ac`, and `[Nontrivial H]` from Theorem 5.

## Source & Attribution

- **Title**: *Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions*
- **Author(s)**: James V. Burke, Qiuying Lin
- **Copyright**: Copyright © 2021 James V. Burke, Qiuying Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04918 (`arXiv:2107.04918v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate variational lemmas, steepest-descent duality results, approximate mean value theorem, gradient-hull approximations, probability-1 convergence theorems (Theorem 5, Corollary 2, Corollary 3), and counterexamples are formalized in `namespace Papers.arxiv_2107_04918` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical variational-analytic carriers (`VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.innerErealClarkeSubdiff`, `VariationalAnalysis.innerLimitingNormalCone`, `VariationalAnalysis.regularNormalCone`, `VariationalAnalysis.epigraph`, `clarkeSubdiff`, `asymptoticCone`, `polarCone`) are reused directly and connected to the paper's horizon subdifferential, $\varepsilon$-Clarke subdifferential, regular subderivative, and gradient-hull approximations.
- Four statement discrepancies in `arXiv:2107.04918v1` (in Lemma 8 / Theorem 3, Lemma 11, Corollary 2 (c), and Corollary 3 (d)) are documented with compiling Lean counterexamples on genuine carriers in `Papers/arxiv_2107_04918/ErrataCounterexamples.lean` and `Papers/arxiv_2107_04918/NonVacuityWitness.lean` and detailed in `## Formalization Notes`, alongside two additional explicit hypotheses required by the formalization: `Convex ℝ K` in Lemma 1 (`isPointedCone_iff_inter_neg_eq_singleton_zero`), and `hf_dl : IsDirectionallyLipschitz (fun z => (f z : EReal))` together with `[Nontrivial H]` (needed for Lemma 6) and `hf_ac : IsACOnSegmentsOn f univ` (which holds automatically for locally Lipschitz functions via `LocallyLipschitz.isACOnSegmentsOn`) in Theorem 5 (`gs_convergence_deterministic`, `gs_convergence_ae`) and Corollaries 2 and 3.

## Module Guide

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2107_04918.lean` | Top-level re-export of all formalization and counterexample modules. |
| `Papers/arxiv_2107_04918/ConesAndSubdifferentials.lean` | Cones, pointedness (`IsPointedCone`), horizon/recession cones (`horizonCone`), polar sets (`polarSet`), barrier cones (`barrierCone`), support/indicator functions (`supportFunEReal`, `indicatorEReal`), regular tangent cones, regular subderivatives (`regularSubderiv`), Clarke horizon subdifferentials (`innerErealClarkeHorizonSubdiff`), $\varepsilon$-Clarke subdifferentials (`epsClarkeSubdiff`), and Lemma 1, Lemma 2, Lemma 3, Theorem 1 (1)–(3). |
| `Papers/arxiv_2107_04918/SteepestDescentDuality.lean` | Polyhedral/pointed-cone subdifferential decomposition (Theorem 1 (4)), regular subderivative as support function (Theorem 1 (5)), minimum-norm duality (Theorem 2, Corollary 1), and interior/continuity equivalence for steepest descent (Lemma 5). |
| `Papers/arxiv_2107_04918/SteepestDescentExample.lean` | Two-dimensional non-Lipschitz Example 1 (`example1Fun`, `example1Fun_innerErealClarkeSubdiff_zero`, `example1Fun_innerErealClarkeHorizonSubdiff_zero`, `example1Fun_polarSet_horizonSubdiff_zero`, `example1Fun_neg_proj_dichotomy`). |
| `Papers/arxiv_2107_04918/DirectionallyLipschitz.lean` | Directional Lipschitzness (`IsDirectionallyLipschitzAt`, `IsDirectionallyLipschitz`, Definition 1), the Borwein–Zhu approximate mean value theorem (`exists_approximate_mean_value`, Theorem 4), pointed-horizon equivalence (`isDirectionallyLipschitzAt_iff_isPointedCone`, Lemma 4), and cone-monotonicity characterization (`isDirectionallyLipschitzAt_iff_exists_coneMonotone_add_linear`, Proposition 1). |
| `Papers/arxiv_2107_04918/GradientHullLimits.lean` | Cube-root jump example (`jumpCubeRootFun`, Equation `(8)`), closed convex gradient hulls (`gradHull`, Equation `(9)`), and outer semicontinuity / horizon-cone containment under perturbations (`tendsto_mem_innerErealClarkeSubdiff_of_gradHull`, `tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull`, Lemma 6 (a)–(b)). |
| `Papers/arxiv_2107_04918/SubdifferentialApprox.lean` | Convex projections (`projConvex`), segmentwise absolute continuity (`IsACOnSegmentsOn`), local pointedness (`exists_local_isPointedCone`, Lemma 7), regular subgradient containment (`innerFrechetSubdiff_subset_gradHull`, Lemma 8), gradient-hull intersection formulas (`innerErealClarkeSubdiff_eq_iInter_gradHull`, `innerErealClarkeHorizonSubdiff_eq_iInter_horizonCone_gradHull`, Theorem 3), and uniform descent inner-product bound (`exists_gradHull_inner_gt_mul_norm_sq`, Lemma 9). |
| `Papers/arxiv_2107_04918/GradientSampling.lean` | Standing hypothesis $\mathcal{H}$ (`SatisfiesHypothesisH`), approximate descent sets (`rhoEps`, `sampleDomain`, `approxDescentSet`), GS algorithm parameters (`GSParams`), canonical Lebesgue product probability space (`unitBallUniformMeasure`, `stepSampleMeasure`, `gsProductMeasure`), finite Armijo backtracking (`exists_armijo_step`, Remark 1), GS trajectories (`GSRun`), local uniformity (`exists_local_uniform_sample_open`, Lemma 10), and stepsize lower bound (`exists_stepsize_lower_bound`, Lemma 11). |
| `Papers/arxiv_2107_04918/ConvergenceAnalysis.lean` | Finite-prefix disintegration of the infinite product measure (`prefixMeasure`, `extendPrefix`), adapted GS runs (`IsAdaptedGSRun`), almost-sure avoidance of non-differentiability sets (`ae_forall_active_sample_mem_D`), and Borel–Cantelli visitation of open target sample sets (`ae_frequently_visit_ball_and_sample`). |
| `Papers/arxiv_2107_04918/MainConvergence.lean` | Almost-sure good sample paths (`GoodGSSamplePath`, `ae_good_gs_sample_path`), local Lipschitz segmentwise AC (`LocallyLipschitz.isACOnSegmentsOn`), augmented gradient-hull stepsize lower bound (`exists_stepsize_lower_bound_insert`), Armijo-tail convergence to singular points (`gs_armijo_tail_converges_to_singular`), cluster-point stationarity (`gs_cluster_point_has_zero_g_subseq`), and main convergence theorem (`gs_convergence_deterministic`, `gs_convergence_ae`, Theorem 5). |
| `Papers/arxiv_2107_04918/ConvergenceCorollaries.lean` | Positive-tolerance convergence (`gs_convergence_pos_tol_ae`, Corollary 2) and fixed-sampling-radius convergence (`gs_convergence_fixed_radius_ae`, Corollary 3). |
| `Papers/arxiv_2107_04918/ErrataCounterexamples.lean` | Compiling counterexamples on genuine carriers for Lemma 8 / Theorem 3, Lemma 11, and Corollary 2 (c). |
| `Papers/arxiv_2107_04918/NonVacuityWitness.lean` | Compiling 2D counterexample for Corollary 3 (d) and joint intended-domain non-vacuity witness on a non-Lipschitz directionally Lipschitz objective. |

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2107.04918v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, cones & pointedness (lines 420–425) | `IsCone`, `IsPointedCone` |
| Section 2.1, horizon cone & polar (lines 426–432) | `horizonCone`, `horizonCone_eq_recessionCone`, `polarSet` |
| Section 2.1, indicator & support function (lines 433–444) | `indicatorEReal`, `supportFunEReal` |
| Section 2.1, subdifferentials & tangent cones (lines 466–531) | `VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.innerErealClarkeSubdiff`, `innerErealClarkeHorizonSubdiff`, `epsClarkeSubdiff`, `regularTangentCone`, `regularSubderiv` |
| Theorem 1 (lines 536–569) | `isClosed_innerErealClarkeHorizonSubdiff`, `convex_innerErealClarkeHorizonSubdiff`, `horizonCone_innerErealClarkeSubdiff_eq`, `innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone`, `innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone`, `regularSubderiv_eq_supportFunEReal` |
| Lemma 1 (lines 574–599) | `isPointedCone_iff_inter_neg_eq_singleton_zero`, `isPointedCone_iff_nonempty_interior_polarSet`, `mem_interior_polarSet_iff_exists_pos` (adds `Convex ℝ K`; see `## Formalization Notes`) |
| Lemma 2 (lines 631–649) | `inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar`, `inner_gt_mul_norm_sq_of_neg_proj_mem_interior_polar` |
| Lemma 3 (lines 715–725) | `horizonCone_eq_polarSet_barrierCone`, `closure_barrierCone_eq_polarSet_horizonCone`, `closure_normalUnion_eq_polarSet_horizonCone` |
| Theorem 2 (lines 756–765) | `infDist_eq_iSup_sub_supportFun`, `iInf_supportFun_unitBall_eq_neg_infDist` |
| Corollary 1 (lines 783–795) | `iInf_regularSubderiv_unitBall_eq_neg_infDist` |
| Definition 1 (Section 2.4) | `IsDirectionallyLipschitzAt`, `IsDirectionallyLipschitz` |
| Lemma 4 (Section 2.4) | `isDirectionallyLipschitzAt_iff_isPointedCone` |
| Proposition 1 (Section 2.4) | `isDirectionallyLipschitzAt_iff_exists_coneMonotone_add_linear` |
| Lemma 5 (Section 2.4) | `interior_polarSet_horizonSubdiff_eq_interior_dom_regularSubderiv`, `continuousOn_regularSubderiv_toReal_interior_polarSet` |
| Equation `(8)` (Section 2.4) | `jumpCubeRootFun`, `jumpCubeRootFun_directionallyLipschitzAt_zero`, `continuousAt_jumpCubeRootFun_zero_iff` |
| Equation `(9)` (Section 2.4) | `gradHull` |
| Lemma 6 (lines 895–910) | `tendsto_mem_innerErealClarkeSubdiff_of_gradHull`, `tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull` |
| Lemma 7 (lines 988–1008) | `exists_local_isPointedCone` |
| Lemma 8 (lines 1039–1049) | `innerFrechetSubdiff_subset_gradHull` (repaired; see `## Formalization Notes`) |
| Theorem 3 (lines 1082–1095) | `innerErealClarkeSubdiff_eq_iInter_gradHull`, `innerErealClarkeHorizonSubdiff_eq_iInter_horizonCone_gradHull` (repaired; see `## Formalization Notes`) |
| Lemma 9 (lines 1143–1158) | `exists_gradHull_inner_gt_mul_norm_sq` |
| Example 1 (lines 1250–1277) | `example1Fun`, `example1Fun_innerErealClarkeSubdiff_zero`, `example1Fun_innerErealClarkeHorizonSubdiff_zero`, `example1Fun_polarSet_horizonSubdiff_zero`, `example1Fun_neg_proj_dichotomy` |
| Hypothesis $\mathcal{H}$ & GS Algorithm (lines 1283–1365) | `SatisfiesHypothesisH`, `GSParams`, `gsProductMeasure`, `GSRun` |
| Remark 1 (lines 1366–1370) | `exists_armijo_step` |
| Equation `(14)` and Section 3.1 (lines 1385–1401) | `rhoEps`, `sampleDomain`, `approxDescentSet` |
| Lemma 10 (lines 1407–1416) | `exists_local_uniform_sample_open` |
| Theorem 4 (lines 1425–1437) | `exists_approximate_mean_value` |
| Lemma 11 (lines 1448–1471) | `exists_stepsize_lower_bound`, `exists_stepsize_lower_bound_insert` (repaired; see `## Formalization Notes`) |
| Theorem 5 (lines 1517–1552) | `gs_convergence_deterministic`, `gs_convergence_ae` (see `## Formalization Notes`) |
| Corollary 2 (lines 1670–1705) | `gs_convergence_pos_tol_ae` (repaired; see `## Formalization Notes`) |
| Corollary 3 (lines 1722–1751) | `gs_convergence_fixed_radius_ae` (repaired; see `## Formalization Notes`) |
