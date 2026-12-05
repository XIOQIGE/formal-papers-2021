# Formalization of `arXiv:2109.12198v1`: Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic Adaptive Control

This directory formalizes the mathematical setup, auxiliary metric construction, metric-space
proof, reflected SDE framework, Ornstein–Uhlenbeck counterexample, and Section 4 stochastic
adaptive regulation bounds from Tyler Lekang and Andrew Lamperski, *Wasserstein Contraction
Bounds on Closed Convex Domains with Applications to Stochastic Adaptive Control*
(`arXiv:2109.12198v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

**Scope note**: Theorem 1 (`thm:genContraction`) splits into two claims: **Part 1** (`paperMetric`
is a metric over $\mathcal{X}$) holds and is proved in `MetricProperties.lean`, whereas **Part 2**
(exponential $W_{\rho}$-contraction at rate $a$) is **refuted** under all Section 3 hypotheses
in `Counterexamples.lean` (`Papers.arxiv_2109_12198.not_thm_genContraction_wasserstein_contraction`).
The strictly dependent downstream claims **Corollary 1** (`cor:equilibrium`,
`general.tex:137–153`) and **Theorem 2** (`control.tex:301–305`) are omitted; all sound Section 2,
Section 3, and Section 4 definitions, lemmas, and adaptive-control inequalities (`control.tex:9–297`)
are formalized and proved.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Tyler Lekang and
Andrew Lamperski, *Wasserstein Contraction Bounds on Closed Convex Domains with Applications to
Stochastic Adaptive Control* (`arXiv:2109.12198v1`).

### Refuted Claim: Exponential $W_{\rho}$-Contraction in Theorem 1 (Part 2)

- **Source location**: `general.tex:124–133` (Theorem 1, `thm:genContraction`), proof in
  `appendixGen.tex:146–185` (`arXiv:2109.12198v1`).
- **Statement**: Under the Section 3 standing hypotheses (`general.tex:21–133`), for any two
  reflected SDE solutions $\mathbf{x}_t, \mathbf{y}_t$ on a closed convex domain
  $\mathcal{X} \subseteq \mathbb{R}^n$ with laws $\mathbb{P}_t, \mathbb{Q}_t$ satisfying
  $\int_{\mathcal{X}} \mathscr{V}(x)\, d\mathbb{P}_0(x) < \infty$ and
  $\int_{\mathcal{X}} \mathscr{V}(x)\, d\mathbb{Q}_0(x) < \infty$, the paper asserts that the
  metric $\rho$ from `general.tex:90–96` satisfies
  $$W_{\rho}(\mathbb{P}_t, \mathbb{Q}_t) \le e^{-at} W_{\rho}(\mathbb{P}_0, \mathbb{Q}_0)$$
  with $a = \min\{\lambda, \xi \sigma_{\min}(G)^2, \beta \sigma_{\min}(G)^2\} / 2$.
- **Why the proof step fails**:
  1. In `appendixGen.tex:163–185`, applying the Meyer–Itô formula to the convex function
     $F(r) = \max\{r, \phi(M)\}$ on $\mathscr{V}(\mathbf{x}_t)$ produces a jump/kink local-time
     term $+\frac{1}{2} \hat{\mathbf{L}}_t^{\phi(M)}$ (`appendixGen.tex:153`). Although the
     occupation time of $\{\mathscr{V}(\mathbf{x}_t) = \phi(M)\}$ has Lebesgue measure zero, the
     continuous semimartingale local time $\hat{\mathbf{L}}_t^{\phi(M)}$ at $\phi(M)$ is strictly
     increasing whenever the path visits $\|\mathbf{x}_t\| = M$ and cannot be omitted in
     `appendixGen.tex:164–169`.
  2. When differentiating $e^{at}(\mathscr{V}(\mathbf{x}_t) \lor \phi(M))$ in
     `appendixGen.tex:175–184`, the drift term $a(\mathscr{V}(\mathbf{x}_t) \lor \phi(M))$ equals
     $a \mathscr{V}(\mathbf{x}_t)\mathbf{1}_{\{\|\mathbf{x}_t\| > M\}} +
     a \phi(M)\mathbf{1}_{\{\|\mathbf{x}_t\| \le M\}}$, omitting the strictly positive term
     $+a\phi(M)\mathbf{1}_{\{\|\mathbf{x}_t\| \le M\}}$ inside the region $\|\mathbf{x}_t\| \le M$.
     Because the remaining drift terms are negative of order $O(1)$ on compact balls while
     $a\phi(M)$ grows superlinearly in $M$ (e.g., $\phi(M) = K M^2 + 1$), the supermartingale
     inequality fails inside $\{\|\mathbf{x}_t\| \le M, \|\mathbf{y}_t\| \le M\}$ even for
     $\alpha = 0$.
- **Formal refutation and joint non-vacuity (under standard Lean axioms)**:
  - `Papers.arxiv_2109_12198.section3_standing_hypotheses_nonvacuous` proves that all Section 3
    hypotheses of `Papers.arxiv_2109_12198.GenContractionWassersteinClaim` hold jointly on the
    1D Ornstein–Uhlenbeck SDE `dX_t = -X_t dt + dW_t` over $\mathcal{X} = \mathbb{R}$ with
    $G = 1$, $V(x) = 10^7 x^2 + 1$, $\phi(r) = 10^7 r^2 + 1$ ($r \ge 0$, extended strictly
    monotonically by $e^r$ for $r < 0$), $\kappa \equiv 0$, $\alpha = 0$, $\lambda = 2$,
    $C = 10^7 + 2$, and $M = 10$ ($2 \le R_1 \le 3$, $R_2 = 20$, $a = 1/400$).
  - `Papers.arxiv_2109_12198.ou_counterexample_violates_thm_genContraction` and
    `Papers.arxiv_2109_12198.not_thm_genContraction_wasserstein_contraction` disprove
    `GenContractionWassersteinClaim` strictly under standard Lean axioms (`propext`,
    `Classical.choice`, `Quot.sound`), using initial states $\mathbf{x}_0 = 0$ and
    $\mathbf{y}_0 = 1/2$ at $t_0 = 1/1000$: Gaussian Chernoff bounds via `mgf_gaussianReal` give
    $W_{\rho}(\mathbb{P}_{t_0}, \mathbb{Q}_{t_0}) \ge 2\phi(M)(1 - 2e^{-31}) >
    e^{-a t_0}(2\phi(M) + 1) \ge e^{-a t_0} W_{\rho}(\mathbb{P}_0, \mathbb{Q}_0)$.

### Dependent Downstream Results

- **Corollary 1 (`cor:equilibrium`, `general.tex:137–153`, `arXiv:2109.12198v1`)**: Claims
  exponential convergence in total variation and $W^q$ using Theorem 1 (`thm:genContraction`) and
  is omitted from the formalization because it directly relies on the refuted contraction bound.
- **Theorem 2 (`control.tex:301–305`, `arXiv:2109.12198v1`)**: Summarizes exponential convergence
  to a unique stationary distribution for the adaptive regulator by explicitly citing Theorem 1
  (`thm:genContraction`) and Corollary 1 (`cor:equilibrium`), and is likewise omitted. All
  independent Section 4 algebraic, Lyapunov, Foster–Lyapunov, and one-sided growth results
  preceding Theorem 2 (`control.tex:9–297`) are verified in `AdaptiveSetup.lean` and
  `AdaptiveBounds.lean`.

### Minor Notational Note (Section 4.3)

- In the trace-expansion display of Section 4.3 (`control.tex:223`), the intermediate line writes
  $Q_x$ for the Lyapunov matrix $Q$ appearing on the surrounding lines (`control.tex:231, 264`);
  the formalization in `AdaptiveBounds.lean` uses $Q$ consistently.

## Source & Attribution

- **Title**: *Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic Adaptive Control*
- **Author(s)**: Tyler Lekang, Andrew Lamperski
- **Copyright**: Copyright © 2021 Tyler Lekang, Andrew Lamperski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12198 (`arXiv:2109.12198v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1, Part 2 (`thm:genContraction`, `general.tex:124–133`, `arXiv:2109.12198v1`)**:
  Refuted by `Papers.arxiv_2109_12198.not_thm_genContraction_wasserstein_contraction` and
  `Papers.arxiv_2109_12198.ou_counterexample_violates_thm_genContraction` in
  [Counterexamples.lean](Papers/arxiv_2109_12198/Counterexamples.lean), paired with the joint non-vacuity witness
  `Papers.arxiv_2109_12198.section3_standing_hypotheses_nonvacuous` proving all standing Section 3
  hypotheses hold on a 1D Ornstein–Uhlenbeck RSDE (`K = 10^7`, `M = 10`, `a = 1/400`,
  `t₀ = 1/1000`). See `## Formalization Notes` for details of the omitted $+a\phi(M)\mathbf{1}_{\{\|\mathbf{x}_t\| \le M\}}$
  and Meyer–Itô local-time terms at $\phi(M)$ in `appendixGen.tex:146–185`.
**Downstream results not formalized (depend on refuted `thm:genContraction`, disproved by `Papers.arxiv_2109_12198.not_thm_genContraction_wasserstein_contraction`)**: Corollary 1 (`cor:equilibrium`, `general.tex:137–153`, `arXiv:2109.12198v1`, stationary distribution existence/uniqueness and TV / $W^q$ exponential convergence rates derived directly from the $W_\rho$-contraction bound of Theorem 1) and Theorem 2 (`control.tex:301–305`, `arXiv:2109.12198v1`, stationary convergence conclusion for the stochastic adaptive regulator explicitly invoking Theorem 1 and Corollary 1).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [../arxiv_2109_12198.lean](Papers/arxiv_2109_12198/) | Root package exports | Re-exports all 9 modules |
| [Defs.lean](Papers/arxiv_2109_12198/Defs.lean) | `absIntroNotation.tex`, `general.tex:58–132` | `minSingularValue_mul_norm_le_adjoint`, `lyapunovPairDiam`, `ballPairDiam`, `auxH`..`auxFExt`, `contractionRate`, `paperMetric`, `metricWassersteinOneEDist` |
| [DiametersAndWeights.lean](Papers/arxiv_2109_12198/DiametersAndWeights.lean) | `general.tex:58–70, 102–132` | `ballPairDiam_le_two_mul`, `lyapunovPairDiam_le_ballPairDiam`, `add_generator_le_of_lyapunovPairDiam_lt`, `auxG_ge_half`, `contractionRate_pos` |
| [ConcaveProfile.lean](Papers/arxiv_2109_12198/ConcaveProfile.lean) | `general.tex:110–111`, `appendixGen.tex:17–32, 84, 134` | `concaveOn_auxF`, `concaveOn_auxFExt`, `lipschitzWith_one_auxFExt`, `auxF_add_le`, `deriv_deriv_auxF`, `deriv_deriv_auxF_nonpos` |
| [MetricProperties.lean](Papers/arxiv_2109_12198/MetricProperties.lean) | `absIntroNotation.tex:42`, `general.tex:127–129`, `appendixGen.tex:10–33` | `norm_sub_metricProj_le`, `eq_metricProj_of_norm_sub_le`, `paperMetricSpace` (**Theorem 1 Part 1**), `lowerSemicontinuous_ofReal_paperMetric`, `metricWassersteinOneEDist_paperMetric_lt_top` |
| [ReflectedSDE.lean](Papers/arxiv_2109_12198/ReflectedSDE.lean) | `general.tex:21–70, 124–133`, `appendixGen.tex:42–77` | `IsStdHilbertBrownianMotion`, `IsReflectedSDESolution`, `projectedEulerStep`, `HasOneSidedGrowth`, `HasFosterLyapunovGen`, `householderReflect`, `householderReflect_eq_orthogonal_reflection`, `trace_perpRankOne_mul_eq_zero`, `normalCone_reflection_dissipation`, `GenContractionWassersteinClaim` |
| [OrnsteinUhlenbeck.lean](Papers/arxiv_2109_12198/OrnsteinUhlenbeck.lean) | Counterexample construction | `isStdHilbertBrownianMotion_gluedWienerProcess`, `ae_eq_ornsteinUhlenbeckPathwise_of_isReflectedSDESolution`, `isReflectedSDESolution_ornsteinUhlenbeckPathwise`, `integral_ornsteinUhlenbeckPathwise_sq`, `tendsto_ou_generator` |
| [Counterexamples.lean](Papers/arxiv_2109_12198/Counterexamples.lean) | Refutation of `thm:genContraction` Part 2 | `section3_standing_hypotheses_nonvacuous`, `ou_zero_tail_le`, `ou_half_tail_le`, `ou_wasserstein_target_ge`, `ou_wasserstein_init_le`, `ou_counterexample_violates_thm_genContraction`, `not_thm_genContraction_wasserstein_contraction` |
| [AdaptiveSetup.lean](Papers/arxiv_2109_12198/AdaptiveSetup.lean) | `control.tex:9–184` | `adaptive_plant_matching_eq`, `reshapeEquiv`, `dotProduct_eq_frobenius_inner_reshapeEquiv`, `frobenius_norm_reshapeEquiv`, `blockWeightMatrix`, `mem_normalCone_jointConstraintSet_dotProduct_iff`, `existsUnique_posDef_lyapunov`, `adaptiveLyapunov`, `adaptiveUpdate`, `adaptiveLyapunov_ito_drift`, `adaptiveLyapunov_foster_bound` |
| [AdaptiveBounds.lean](Papers/arxiv_2109_12198/AdaptiveBounds.lean) | `control.tex:185–297` | `spectralNorm_reshapeEquiv_le`, `spectralNorm_transpose_reshapeEquiv_le`, `adaptiveDrift_inner_sub_eq`, `adaptiveDrift_inner_sub_le`, `adaptive_oneSided_growth`, `adaptive_section4_witness` |

*(Note: Section 5 `numerical.tex` describes numerical Euler simulation plots and Section 6
`conclusion.tex` provides closing discussion with no formal theorem statements.)*

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2109_12198
lake exe axioms --module Papers.arxiv_2109_12198
```
