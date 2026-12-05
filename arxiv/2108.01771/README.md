# Formalization of *On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria*

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Kevin M. Smith and Margaret P. Chapman, *"On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria"* (`arXiv:2108.01771v2`), together with compiling Lean counterexamples and amended formulations.

### 1. Domain Closure of the Augmented State Space $S \times \mathcal{Z}$ in Exact CVaR Dynamic Programming

- **Source location (`arXiv:2108.01771v2`)**:
  - `main.tex`, Section III-B2 Step 1 (line 348), Algorithm 2, and Theorem 1 (lines 371–383).
  - `supp_material.tex`, Supplementary Material Section II, Eq. (20) (lines 105–116).
- **Note**:
  The paper defines $\mathcal{Z} := [-\bar{a}, \bar{a}] \subseteq \mathbb{R}$ (where $\bar{a} := (\bar{d} - \underline{d})(N + 1)$), states that the augmented state space is $S \times \mathcal{Z}$ with transition $(x_t, s_t, u_t) \mapsto (f(x_t, u_t, w_t), s_t - c'(x_t, u_t))$, defines Algorithm 2 iterates $J_N, \dots, J_0$ on $S \times \mathcal{Z}$ via
  $$v_{t+1}(x, s, u) := \int_D J_{t+1}(f(x, u, w), s - c'(x, u))\, p(\mathrm{d}w \mid x, u),$$
  and defines $P_{x}^\pi$ on $\Omega = (S \times \mathcal{Z} \times A)^N \times S \times \mathcal{Z}$ for arbitrary initial $(x, s) \in S \times \mathcal{Z}$. However, $\mathcal{Z} = [-\bar{a}, \bar{a}]$ is not forward invariant under $s \mapsto s - c'(x, u)$ across all $(x, s, u) \in S \times \mathcal{Z} \times A$: whenever $s \in [-\bar{a}, -\bar{a} + c'(x, u))$ (in particular at the endpoint $s = -\bar{a}$ when $c'(x, u) > 0$), $s - c'(x, u) < -\bar{a}$, so the recursive evaluation of $J_{t+1}$ and the Dirac transition $\delta_{s_t - c'(x_t, u_t)}$ leave $\mathcal{Z}$.
- **Lean Counterexample (`Papers/arxiv_2108_01771/CVaRVerification.lean`)**:
  - `cvarStateSetExitModel` constructs a horizon-$1$ control system on $S = \mathbb{R}$, compact action space $A = [0, 1]$, and $D = \mathbb{R}$ with constant dynamics $f(x, u, w) = x$, Dirac disturbance kernel at $0$, $c(x, u) = 1$, $c_N(x) = 0$, and $\underline{d} = 0$.
  - `cvarStateSetExitModel_hasUpperCostBound` and `cvarStateSetExitModel_assumption2` verify that `cvarStateSetExitModel` satisfies $\bar{d} = 1$, $\bar{a} = 2$ ($\mathcal{Z} = [-2, 2]$), and Assumption 2 with continuous $c$ and $c_N$.
  - `cvarStateSetExitModel_next_not_mem` proves that for every $x \in \mathbb{R}$, every $s < -1$ (including $s = -\bar{a} = -2 \in \mathcal{Z}$), and every $u \in [0, 1]$, $s - c'(x, u) \notin [-2, 2]$.
  - `cvarStateSetExitModel_augTrajMeasure_exit` proves that for every measurable augmented policy $\pi \in \Pi$ and every initial $(x, s)$ with $s < -1$, the terminal coordinate $\omega.2.2$ exits $\mathcal{Z} = [-2, 2]$ almost surely under `augTrajMeasure`.
- **Amended Formulation and Formalization**:
  - Formulate `AugTrajectory`, `AugPolicy`, `augTrajMeasure` (`Papers/arxiv_2108_01771/AugmentedPolicy.lean`), and Algorithm 2 (`cvarDPFromEnd`, `cvarDPValue`, `cvarDPActionValue` in `Papers/arxiv_2108_01771/CVaROptimalControl.lean`) on the ambient augmented space $S \times \mathbb{R}$.
  - Prove Theorem 1 (`cvarTheorem1`) over $S \times \mathbb{R}$ (with boundedness on $S \times \mathcal{Z}$), and prove almost-sure invariance $S_t \in \mathcal{Z} = [-\bar{a}, \bar{a}]$ for all $t \le N$ whenever the augmented state is initialized at $s_0 \in [0, \bar{a}]$ — which covers every outer threshold minimizer $s_{\alpha, x}^* \in [0, \bar{a}]$ in Step 4 and Remark 4 (`ae_mem_cvarStateSet_augTrajMeasure` and `exists_cvarThresholdMinimizer_and_remark4_optimal` in `Papers/arxiv_2108_01771/CVaRVerification.lean`).

## Source & Attribution

- **Title**: *On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria*
- **Author(s)**: Kevin M. Smith, Margaret P. Chapman
- **Copyright**: Copyright © 2021 Kevin M. Smith, Margaret P. Chapman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01771 (`arXiv:2108.01771v2`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are formalized inside `namespace Papers.arxiv_2108_01771` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

### Exact Formalized Scope and Boundary Disclosures

1. **Exact analytical and dynamic programming theory**: All analytical definitions, assumptions, dynamic programming algorithms, measurable-selection existence and optimality theorems, safe-set monotonicity/contraction properties, uniform risk-neutral convergence bounds, and theoretical counterexamples from the compiled `arXiv:2108.01771v2` text (`main.tex` and `supp_material.tex`) are formalized unconditionally under standard Lean axioms on Borel/Polish state, action, and disturbance spaces (`PaperLib` probability and selection primitives alongside `Mathlib` measure/topology libraries).
2. **Augmented CVaR state-space domain repair (see `## Formalization Notes`)**: In `arXiv:2108.01771v2` (`main.tex` lines 348, 371–383; `supp_material.tex` lines 105–116), Algorithm 2 and `P_{x,s}^π` are stated with augmented state space `S × Z` where `Z = [-ā, ā]`, which is not closed under `s ↦ s - c'(x, u)` near `-ā`. The formalization constructs Algorithm 2 and `augTrajMeasure` on the ambient space `S × ℝ` and proves almost-sure forward invariance in `S × [-ā, ā]` whenever `s₀ ∈ [0, ā]` (`ae_mem_cvarStateSet_augTrajMeasure`, `exists_cvarThresholdMinimizer_and_remark4_optimal`).
3. **Physical benchmark modeling (`SystemModels.lean`, `ModelBenchmarks.lean`)**: Section IV defines the thermostatic regulator on `S = ℝ`, `A = [0, 1]` and the two-tank stormwater system on `[0, kBar₁] × [0, kBar₂]`, `A = [-1, 1]`, while Table II discretizes temperature onto `S_G = {18, 18.1, ..., 23}`. Because `thermostaticCost(x) = max(x - 21, 20 - x)` is unbounded on `ℝ` whereas Assumption 2 requires globally bounded costs, `thermostaticCompactModel` clamps cost outside `[xMin, xMax]` (agreeing identically on `[xMin, xMax]`), and `stormwaterCompactModel` evaluates CSO cost via capacity clamping and `[0, kBar_i]` box dynamics on `ℝ × ℝ`.
4. **Empirical simulations and heuristics excluded**: Monte Carlo `10^7`-trajectory simulation plots, PCSWMM empirical runoff samples, MATLAB runtime measurements (Table IV), and the unproved heuristic LP approximation of Chow et al. (Section III-B4) are empirical or expository numerical material outside the formal theorem scope.

## Module-to-Section Mapping

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| [`RiskAversion.lean`](Papers/arxiv_2108_01771/RiskAversion.lean) | Sec. II-A, II-C, II-D; Supp. Sec. I-A/I-B | `pedagogicalCost`, `certaintyEquivalent`, `expUtility`, `paperVaR`, `paperCVaR`, bridges to `PaperLib.Probability.Decision.RiskMeasure`, risk-neutral limit (`θ → 0`), mean-variance `o(θ)` expansion and derivative, continuous-CDF conditional expectation & quantile-average identities for CVaR |
| [`ControlModel.lean`](Papers/arxiv_2108_01771/ControlModel.lean) | Sec. II-B, III-A, Problem 1, Alg. 1, Remark 3 | `ControlSystemModel`, `Trajectory`, `cumulativeCost` (`Z`), `translatedCumulativeCost` (`Z'`), `MarkovPolicy`, `euDPValue`, `optimalEUValue`, `IsOptimalForEU`, Algorithm 1 verification and Remark 3 translated equivalence |
| [`SystemModels.lean`](Papers/arxiv_2108_01771/SystemModels.lean) | Sec. IV-A, IV-B, V-A1 (Fig. 9), VI | `ThermostaticParams`, `thermostaticControlModel`, LEQG shifted coordinates, `StormwaterParams`, `qLinRegulator`, `qPump`, `stormwaterDynamics`, `stormwaterCost`, `stormwaterControlModel` |
| [`ExpectedUtilityDP.lean`](Papers/arxiv_2108_01771/ExpectedUtilityDP.lean) | Sec. II-B, III, Assump. 1 & 2, Alg. 1, Remark 1 & 3 | `markovTrajMeasure` (`P_x^π`), `Assumption1EU`, Remark 1 `EReal` finiteness, `IsContinuousKernel`, Prokhorov & Yosida continuous/l.s.c. kernel integration, `Assumption2`, `exists_euOptimalPolicy_of_assumption2` |
| [`AugmentedPolicy.lean`](Papers/arxiv_2108_01771/AugmentedPolicy.lean) | Sec. II-B, III-B2 (Steps 1–2), Supp. Thm. 1 | `AugTrajectory`, `cvarStateSet` (`[-ā, ā]`), `AugPolicy`, `toAugPolicy`, `shiftAugPolicy`, `augTrajMeasure` (`P_{x,s}^π`) |
| [`CVaROptimalControl.lean`](Papers/arxiv_2108_01771/CVaROptimalControl.lean) | Sec. III, Problem 2, III-B2 (Steps 3–5, Alg. 2, Thm. 1 Pt. 1) | `Assumption1CVaR`, `optimalCVaRValueEReal` (`Remark 1`), `policyCVaRAt`, `optimalCVaRValue`, `[0, ā]` outer reduction, `cvarDPValue`, `cvarDPActionValue`, `exists_cvarDP_selector_of_assumption2` |
| [`CVaRVerification.lean`](Papers/arxiv_2108_01771/CVaRVerification.lean) | Sec. III-B2 (Thm. 1 Pt. 2, Remark 4), III-B3 (Eq. (14)) | `augPhiFromEnd`, `cvarTheorem1`, `ae_mem_cvarStateSet_augTrajMeasure`, `exists_cvarThresholdMinimizer_and_remark4_optimal`, `optimalCVaRValue_le_riskNeutral`, `cvarStateSetExitModel*` (`## Formalization Notes` counterexample) |
| [`ModelBenchmarks.lean`](Papers/arxiv_2108_01771/ModelBenchmarks.lean) | Sec. IV-A/B, V, Conclusions | `thermostaticCompactModel_assumption2` / `_optimal_policies`, `stormwaterCompactModel_assumption2` / `_optimal_policies`, `euCounterexampleModel_mean_and_var_strictly_increase` |
| [`SafetyAnalysis.lean`](Papers/arxiv_2108_01771/SafetyAnalysis.lean) | Sec. VI, II-C/D, III-B3 | `euSafeSet`, `cvarSafeSet`, `riskNeutralSafeSet`, `expUtility_antitoneOn_Iio`, `optimalEUValue_antitoneOn`, `optimalCVaRValue_antitoneOn`, `euSafeSet_mono_theta`, `cvarSafeSet_mono_alpha`, `optimalCVaRValue_one_eq`, `cvarSafeSet_subset_riskNeutralSafeSet`, `euSafeSet_subset_riskNeutralSafeSet`, `upperBoundSafeSet_subset_cvarSafeSet`, `tendsto_optimalEUValue_nhdsLT_zero`, `tendsto_optimalCVaRValue_nhdsWithin_one`, `safeSet_sandwich_and_eu_cvar_close`, benchmark constraint inclusions |
