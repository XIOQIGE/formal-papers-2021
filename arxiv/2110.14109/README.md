# Formalization of `arXiv:2110.14109v1`

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical theory in
Rui Pan, Haishan Ye, and Tong Zhang, *Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic
Objectives with Skewed Hessian Spectrums* (`arXiv:2110.14109v1`).

All formalized results reside in `namespace Papers.arxiv_2110_14109` and depend only on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical image-classification/regression
sections (`Section 4`, `Appendix A` tables/plots, `Appendix B` PyHessian estimation settings) and
qualitative discussion (`Section 5`, `Section 6`, `Appendix H`) contain no formal theorem statements
and are out of scope, except for the mathematical schedule formulas (`Elastic Step Decay`,
`Cosine-power Decay`, and `EMA` equivalence) which are formalized in full. Minor formalization
repairs to boundary/hypothesis omissions in the source text are documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed Hessian Spectrums*
- **Author(s)**: Rui Pan, Haishan Ye, Tong Zhang
- **Copyright**: Copyright © 2021 Rui Pan, Haishan Ye, Tong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.14109 (`arXiv:2110.14109v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Defs.lean](Papers/arxiv_2110_14109/Defs.lean) — Quadratic objectives, stochastic noise covariance, SGD/EMA iterates,
  Hessian spectral extremes (`hessianMinEig`, `hessianMaxEig`, `hessianCondNum`), dyadic spectral
  bins (`eigencurveIntervalCount`, `eigencurveBin`, `eigencurveBinCount`), and schedule definitions.
- [ScheduleProps.lean](Papers/arxiv_2110_14109/ScheduleProps.lean) — Disjoint-cover partition identities for the repaired
  dyadic bins, positivity and monotonicity of `eigencurveAlpha` and `eigencurveSchedule`, and the
  inverse-time upper bound `eq:eta_upper`.
- [CalculusAndSumBounds.lean](Papers/arxiv_2110_14109/CalculusAndSumBounds.lean) — Summation-integral comparisons
  (`prop:dec` and refutation of unguarded `eq:dec_int`), `lem:f_mono`, `eq:int`, `eq:ge_sum`,
  `eq:aa`, and `eq:alpha_cancel`.
- [StochasticDecomposition.lean](Papers/arxiv_2110_14109/StochasticDecomposition.lean) — Quadratic excess risk identity,
  contraction matrix spectral/trace formulas, Loewner trace monotonicity (via
  `TauCeti.Analysis.Matrix.Sqrt`), `L²` noise orthogonality, `lem:decomp`, `lem:var`, repaired
  `lem:bias`, and `lem_bias_counterexample`.
- [Motivation.lean](Papers/arxiv_2110_14109/Motivation.lean) — Coordinate-wise optimal SGD (`prop:sgd_opt_coord`,
  `eq:rate_coord`) and inverse time SGD (`prop:sgd_tinv`, `eq:rate_opt`) on diagonal Hessians.
- [EigencurveBounds.lean](Papers/arxiv_2110_14109/EigencurveBounds.lean) — Monotone variance recurrence (`lem:dec`),
  breakpoint variance bound (`eq:ti`), and finite-horizon bounds (`lem:done_var`, `lem:bound_bias`,
  `lem:inv_p`).
- [EigencurveMain.lean](Papers/arxiv_2110_14109/EigencurveMain.lean) — Main Eigencurve convergence theorem (`thm:main_1`,
  both ideal and ceiling-rounded integer breakpoint forms), power-law minimax optimality
  (`cor:optimal`), and worst-case Cauchy-Schwarz bound (`cor:main`).
- [SchedulesAndWitnesses.lean](Papers/arxiv_2110_14109/SchedulesAndWitnesses.lean) — Closed-form/recursive EMA
  equivalence, `Elastic Step Decay` and `Cosine-power Decay` properties, half-open bin
  counterexamples (`κ = 4` and `κ = 1`), and joint `2 × 2` / `3 × 3` Rademacher SGD witnesses.
- [StepDecayLowerBound.lean](Papers/arxiv_2110_14109/StepDecayLowerBound.lean) — Step-decay lower bound
  `Ω((d σ² / T) log_2 T)` (`thm:step_lower_bound`), remark variant replacing initial-bias bounds,
  and joint `2 × 2` Rademacher SGD witness.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2110_14109.*`) |
| :--- | :--- |
| §1 `eq:prob`, `eq:optima`, `eq:proc`, `eq:nt_labmda`, `eq:var_ass` | `sampleQuadraticObj`, `expectedQuadraticObj`, `expectedQuadraticObj_eq_integral`, `sgdIterate`, `noiseVec`, `noiseCov`, `hessianMinEig`, `hessianMaxEig`, `hessianCondNum` |
| §2 `eq:proc_j` | `sgdCoordIterate_diagonal_step_eq`, `sgdCoordIterate_diagonal_le` |
| §2 Proposition 1 (`prop:sgd_opt_coord`, `eq:diag`) & `eq:rate_coord` | `coordOptSchedule`, `sgdCoord_optimal_excessRisk_eq`, `sgdCoord_optimal_bound`, `sgdCoord_optimal_rate` |
| §2 Proposition 2 (`prop:sgd_tinv`) & `eq:rate_opt` | `inverseTimeSchedule₁`, `sgdInverseTime_excessRisk_eq`, `sgdInverseTime_bound`, `sgdInverseTime_rate` |
| §3 `eq:def_si`, `eq:eta_t`, `eq:delta_and_t`, `eq:delta` | `eigencurveIntervalCount`, `eigencurveBin`, `eigencurveBinCount`, `sum_eigencurveBinCount_eq`, `eigencurveSchedule`, `eigencurveIdealDelta` |
| §3.1 Lemma 1 (`lem:inv_p`, `eq:var1`) | `expectedExcessRisk_eigencurve_le` |
| §3.1 Theorem 1 (`thm:main_1`) & skewed example | `expectedExcessRisk_eigencurve_main_le`, `expectedExcessRisk_eigencurve_main_eq_le`, `expectedExcessRisk_eigencurve_ceil_le`, `skewed_example_lt_four` |
| §3.1 Corollary 2 (`cor:optimal`, `eq:power_law`) | `powerLawDensity`, `powerLawDensity_integral_eq`, `expectedExcessRisk_eigencurve_optimal_powerLaw` |
| §3.1 Corollary 3 (`cor:main`) | `sum_sqrt_eigencurveBinCount_sq_le`, `sum_sqrt_eigencurveBinCount_sq_eq_iff`, `expectedExcessRisk_eigencurve_worstCase_le`, `expectedExcessRisk_eigencurve_worstCase_logb_le` |
| §3.1 Theorem 4 (`thm:step_lower_bound`) & Appendix G Remark 3 (`main.tex:3720-3722`) | `geStepDecaySchedule`, `stepDecay_groupA_variance_lower`, `stepDecay_groupB_bias_lower`, `stepDecay_lower_bound`, `stepDecay_lower_bound_remark` |
| §4.3 `sec:eigencurve_derivatives` | `elasticStepDecaySchedule`, `elasticStepDecaySchedule_pos`, `elasticStepDecaySchedule_eq_of_mem`, `cosinePowerSchedule`, `cosinePowerSchedule_zero`, `cosinePowerSchedule_end`, `cosinePowerSchedule_mem_Icc` |
| Appendix A.4 EMA equivalence | `emaIterate`, `emaIterate_eq_sum`, `emaIterate_eq_sum_iff` |
| Appendix D `prop:dec` (`eq:inc_int`, `eq:dec_int`), `lem:f_mono`, `eq:int` | `sum_Ico_le_integral_of_monotoneOn`, `integral_le_sum_Ico_of_antitoneOn`, `sum_Ico_le_sum_Icc_of_nonneg`, `sum_Icc_le_add_integral_of_antitoneOn`, `exp_neg_mul_sq_monotoneOn`, `exp_neg_mul_sq_antitoneOn`, `integral_exp_neg_mul_self` |
| Appendix F `lem:decomp`, `lem:var`, `lem:bias` | `expected_quadraticError_decomp`, `varianceTerm_le_of_noiseCov_le`, `biasTerm_le`, `biasTerm_le_of_posDef` |
| Appendix G `eq:ge_sum`, `eq:aa`, `eq:alpha_cancel`, `lem:dec`, `eq:ti`, `lem:done_var`, `eq:eta_upper`, `lem:bound_bias` | `sum_eigencurveSchedule_ge`, `eigencurve_var_sum_le_diff_rpow`, `eigencurve_alpha_telescope_le`, `eigencurveVarTerm_le_max`, `eigencurveVarTerm_bp_le`, `expected_quadraticError_eigencurve_exp_le`, `eigencurveSchedule_le_inv_time`, `expected_quadraticError_eigencurve_le` |
| Joint intended-domain witnesses | `eigencurve_main_witness_two`, `eigencurve_optimal_witness_three`, `stepDecay_lower_bound_witness` |

## Indexing Convention Note

Following `main.tex:1928-1950` (Propositions 1 and 2) and `main.tex:3452`
(Theorem 4), schedules indexed from step `1` (`coordOptSchedule`,
`inverseTimeSchedule₁`, `geStepDecaySchedule`) set `η 0 = 0` so that iterate `1` equals the initial
point `w₁` (or `w₀` in `stepDecay_lower_bound`), whereas `eigencurveSchedule` starts at `t = 0`
and executes `T + 1` updates to produce `w_{T+1}` matching Lemma 4 and Lemma 1.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2110_14109
lake exe axioms --module Papers.arxiv_2110_14109
```

## Formalization Notes

All discrepancies listed below refer to compiled statements and proofs in
`main.tex` (`arXiv:2110.14109v1`). Where an unguarded source
statement admits a counterexample, we provide both a formal counterexample under standard Lean
axioms and the corresponding repaired theorem under `namespace Papers.arxiv_2110_14109`.

### Statement Discrepancies and Repairs

1. **Half-open top spectral bin and trivial condition number (`main.tex:544-565`, Section 3, Equations (3.1), (3.4), and (3.5))**
   - **Source text**: Defines $I_{\max} = \log_2 \kappa$ and $s_i = \# \lambda_j \in [\mu \cdot 2^i, \mu \cdot 2^{i+1})$.
   - **Discrepancy**: When $\kappa = 2^m$ ($m \ge 1$), the maximum eigenvalue $L = \mu \cdot 2^m$ lies outside every half-open bin $[\mu \cdot 2^i, \mu \cdot 2^{i+1})$ for $0 \le i < m$, so $\sum_{i=0}^{m-1} s_i < d$. When $\kappa = 1$ ($L = \mu$), $\lceil \log_2 \kappa \rceil_+ = 0$, giving zero intervals.
   - **Counterexamples**:
     - `Papers.arxiv_2110_14109.halfOpenBin_counterexample_kappa_four` (`SchedulesAndWitnesses.lean`): for $H = \mathrm{diag}(1, 4)$ ($\mu = 1, L = 4, \kappa = 4$), the two raw half-open bins $[1, 2)$ and $[2, 4)$ omit $\lambda = 4$, giving total count $\neq 2$.
     - `Papers.arxiv_2110_14109.halfOpenBin_counterexample_kappa_one` (`SchedulesAndWitnesses.lean`): for $H = (1)$ ($\kappa = 1$), $\lceil \log_2 1 \rceil_+ = 0$ gives an empty sum of bin counts $\neq 1$.
   - **Repair**: Define `eigencurveIntervalCount κ := max 1 ⌈Real.logb 2 κ⌉₊` and close the final bin $[\mu \cdot 2^{I_{\max}-1}, \mu \cdot 2^{I_{\max}}]$ on the right (`eigencurveBin` in `Defs.lean`). `sum_eigencurveBinCount_eq` and `eigencurveBinCount_zero_pos` (`ScheduleProps.lean`) then hold unconditionally for all `H.PosDef`, while preserving $\mu \cdot 2^i \le \lambda_j \le \mu \cdot 2^{i+1}$ throughout all downstream variance bounds.

2. **Missing nonnegativity condition in Proposition 3 (`main.tex:1875-1884`, Equation (D.2))**
   - **Source text**: States that if $f(x)$ is monotonically decreasing on $[t_0, \tilde{t}]$, then $\int_{t_0}^{\tilde{t}} f(x)\,dx \le \sum_{k=t_0}^{\tilde{t}-1} f(k) \le \sum_{k=t_0}^{\tilde{t}} f(k) \le f(t_0) + \int_{t_0}^{\tilde{t}} f(x)\,dx$.
   - **Discrepancy**: The middle inequality $\sum_{k=t_0}^{\tilde{t}-1} f(k) \le \sum_{k=t_0}^{\tilde{t}} f(k)$ requires $0 \le f(\tilde{t})$.
   - **Counterexample**: `Papers.arxiv_2110_14109.prop_dec_middle_counterexample` (`CalculusAndSumBounds.lean`), using the constant decreasing function $f(x) = -1$ on $[0, 1]$.
   - **Repair**: `sum_Ico_le_sum_Icc_of_nonneg` (`CalculusAndSumBounds.lean`) adds the hypothesis `0 ≤ f b`. (Downstream applications in `main.tex` only invoke Equation (D.2) on positive learning rates.)

3. **Missing step-size upper bound in Lemma 6 (`main.tex:2206-2234`)**
   - **Source text**: States $(w_0 - w_*)^\top P_T \cdots P_0 H P_0 \cdots P_T (w_0 - w_*) \le (w_0 - w_*)^\top H (w_0 - w_*) \exp(-2\lambda_{\tilde{j}} \sum_{k=0}^T \eta_k)$ without bounding $\eta_k$.
   - **Discrepancy**: The proof uses $1 - \eta_k \lambda_j \le \exp(-\eta_k \lambda_j)$ before squaring, which requires $0 \le 1 - \eta_k \lambda_j$ (e.g. $0 \le \eta_k \le 1/L$ when $0 \le \lambda_j \le L$).
   - **Counterexample**: `Papers.arxiv_2110_14109.lem_bias_counterexample` (`StochasticDecomposition.lean`) instantiates $H = (1)$, $\eta_k = 2$, $v = (1)$, $T = 0$, where $(1 - 2)^2 = 1 > \exp(-4)$.
   - **Repair**: `biasTerm_le` and `biasTerm_le_of_posDef` (`StochasticDecomposition.lean`) assume `∀ k ≤ T, 0 ≤ η k ∧ η k ≤ 1 / L`, which holds for `eigencurveSchedule` by `eigencurveSchedule_pos` and `eigencurveSchedule_le_inv_max`.

### Minor Typographical and Indexing Notes

- **Typo and positive initial phase in Lemma 14 (`main.tex:3028`)**: In `main.tex:3028`, $\prod_{i=1}^{\tilde{i}+1} (\alpha_{i-1}/\alpha_i)^2 = (\alpha_1 / \alpha_{\tilde{i}+1})^2$ is a typographical misprint for $(\alpha_0 / \alpha_{\tilde{i}+1})^2 = L^2 \eta_{t_{\tilde{i}+1}}^2$ (matching $\alpha_0 = L$ and the next expression $L^2 \eta_{t_{\tilde{i}+1}}^2$ on line 3029). In addition, `expected_quadraticError_eigencurve_le` makes explicit `0 < bp 1` ($\Delta_1 > 0$), which follows from `0 = t_0 < t_1` in Equation (3.4) (`main.tex:564`).
- **Domain typo in Lemma 2 (`main.tex:1889`)**: The statement describes $f(x) = \exp(-\alpha x)x^2$ as having "$x \in (0, 1]$" while stating monotonicity on $[0, 2/\alpha]$ and $(2/\alpha, +\infty)$. The Lean lemmas `exp_neg_mul_sq_monotoneOn` and `exp_neg_mul_sq_antitoneOn` (`CalculusAndSumBounds.lean`) omit the extraneous restriction $x \in (0, 1]$.
- **Index range generalizations (`main.tex:2311`, `2444`, `2621`)**: Lemmas 8, 9, and 10 are stated in the paper for `1 ≤ ĩ` / `1 ≤ t ≤ t'`, whereas the Lean theorems `eigencurve_var_sum_le_diff_rpow`, `eigencurve_alpha_telescope_le`, and `eigencurveVarTerm_le_max` hold starting from index `0`.
- **Discrete realization for Theorem 1 (`eigencurveCeilBreakpoints`)**: Alongside the exact integer-allocation (`expectedExcessRisk_eigencurve_main_eq_le`) and general dominating-breakpoint (`expectedExcessRisk_eigencurve_main_le`) forms of Theorem 1, `expectedExcessRisk_eigencurve_ceil_le` formalizes the ceiling-rounded discrete realization `eigencurveCeilBreakpoints` over `T + I_max` iterations while preserving `T` in the denominators.
