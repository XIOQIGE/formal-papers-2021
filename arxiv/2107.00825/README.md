# Stochastic Modeling of Stratospheric Temperature (`arXiv:2107.00825v1`)

Lean 4 formalization of the mathematical framework, theorems, sharp repairs, and disproofs in
*Stochastic modeling of stratospheric temperature* by Mari Dahl Eggen, Kristina Rognlien Dahl,
Sven Peter Näsholm, and Steffen Mæland (`arXiv:2107.00825v1`, DOI
`10.1007/s11004-021-09990-6`, *Math Geosci* (2022)).

All declarations in `Papers/arxiv_2107_00825/` reside inside `namespace Papers.arxiv_2107_00825`,
and all proofs are verified with zero `sorry`s strictly under standard Lean axioms.

> **Key formalization note:** The literal closed-form matrix-exponential formula in Theorem 1
> (``, Eq. `\eqref{eq:solution_OU_4}`, `aip_style_main.tex:389-458`)
> assumes that the time-dependent CAR(4) companion drift matrix `A(t)` commutes with
> `∫₀ᵗ A(s) ds`. Because two `p × p` (`p ≥ 2`) CAR companion matrices commute if and only if their
> coefficient vectors coincide (`Papers.arxiv_2107_00825.commute_carMatrix_iff`), literal
> Eq. `\eqref{eq:solution_OU_4}` fails for non-constant drifts. This formalization proves
> unconditional counterexamples refuting the literal formula for both piecewise-constant and
> `C^∞` smooth Hurwitz-stable CAR(4) drifts
> (`Papers.arxiv_2107_00825.disproof_theorem_vectorial_OU_4_piecewiseConst`,
> `Papers.arxiv_2107_00825.disproof_theorem_vectorial_OU_4_smooth`), establishes the exact
> variation-of-constants repair using the Dyson two-parameter linear propagator
> `TauCeti.linearPropagator` (`Papers.arxiv_2107_00825.theorem_vectorial_OU_4_repaired`,
> `Papers.arxiv_2107_00825.theorem_vectorial_OU_4_repaired_itoLevy`) and its recovery of literal
> Eq. `\eqref{eq:solution_OU_4}` in commuting/constant regimes, and proves all Section 4
> 12-month piecewise-constant CAR(4) results using the ordered piecewise-constant propagator
> (`Papers.arxiv_2107_00825.annual_piecewiseConst_solution`). See `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Stochastic modeling of stratospheric temperature*
- **Author(s)**: Mari Dahl Eggen, Kristina Rognlien Dahl, Sven Peter Näsholm, Steffen Mæland
- **Copyright**: Copyright © 2021 Mari Dahl Eggen, Kristina Rognlien Dahl, Sven Peter Näsholm, Steffen Mæland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00825 (`arXiv:2107.00825v1`); DOI: https://doi.org/10.1007/s11004-021-09990-6; Math Geosci (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.Probability.Distributions.NormalInverseGaussian`: four-parameter normal inverse
  Gaussian (NIG) probability measures constructed as inverse-Gaussian normal variance–mean
  mixtures, modified-Bessel `K₁` density, exact moments/variance, MGF/CGF, characteristic function,
  convolution closure (infinite divisibility), and affine/scaling laws.
- `PaperLib.Probability.LevyProcess.ItoLevyIntegral`: pathwise `C¹` Itô–Lévy Stieltjes
  integrals (`itoLevyC1Integral`), matrix-valued `C¹` Stieltjes integrals
  (`matrixC1StieltjesIntegral`), pure-jump and càdlàg integrability, zero-mean expectation,
  Volterra Fubini identity, and associativity.
- `PaperLib.Probability.LevyProcess.LinearLevyOU`: non-autonomous linear Lévy-driven
  Ornstein–Uhlenbeck integral equations (`IsLinearLevyOUSol`, `linearLevyOUSol`) via the Dyson
  propagator `TauCeti.linearPropagator`, existence/uniqueness/flow, commuting-generator
  exponential recovery, multi-step piecewise-constant concatenation (`piecewiseConstPropagator`,
  `piecewiseConstLevyOUSol`), and expectation evolution.

### Paper Modules (`Papers/arxiv_2107_00825/`)

- `Papers.arxiv_2107_00825.Defs`: shared definitions and `@[simp]` API for the additive
  temperature model, CARMA/CAR companion matrices (`Matrix.kostantCompanion`), AR(`p`) predictors
  and lag polynomials, the AR(4)–CAR(4) affine equivalence, OU/CAR half-life expressions,
  seasonality and Table 2/3/4 empirical constants, local variance windows, sigmoid-connected
  seasonal variance blends, variation coefficients, and the 365-day 12-month step CAR(4) drift.
- `Papers.arxiv_2107_00825.CarArConnection`: Section 2.1–2.2 measurability/integrability/mean of
  `S(t) = Λ(t) + Y(t)`, componentwise CAR(`p`)/CARMA(`p, q`) Lévy OU dynamics, constant-drift
  variation-of-constants solutions, AR(`p`) lag-filter identification via `polyLagFilter`, exact
  AR(4)–CAR(4) unit-step forward-Euler correspondence (`eulerState4_step_iff_isARProcess_car4ToAr4`,
  `isARProcess_iff_eulerState4_step`) and shifted characteristic polynomial, and 1D/CAR(`p`)
  half-life theory (`ouHalfLife_*`, `exists_pos_carHalfLifeFunctional_eq_zero_of_isHurwitzStable`,
  `table3Ar4_car4_euler_and_halfLife_witness`).
- `Papers.arxiv_2107_00825.TimeDependentOU`: Section 2.2 Theorem 1 (``):
  companion-matrix commutator equivalence (`commute_carMatrix_iff`, `pairwise_commute_carMatrix_iff`),
  repaired Dyson variation-of-constants characterization (`theorem_vectorial_OU_4_repaired`,
  `theorem_vectorial_OU_4_repaired_itoLevy`), commuting and constant-drift recovery of literal
  Eq. `\eqref{eq:solution_OU_4}` (`theorem_vectorial_OU_4_commuting_recovery`,
  `theorem_vectorial_OU_4_const_recovery`), unconditional counterexamples refuting literal
  Eq. `\eqref{eq:solution_OU_4}` (`disproof_theorem_vectorial_OU_4_piecewiseConst`,
  `disproof_theorem_vectorial_OU_4_smooth`), and a joint standing-hypothesis non-vacuity witness on
  the unit Poisson process (`standing_hypotheses_nonvacuous`).
- `Papers.arxiv_2107_00825.SeasonalityAndResiduals`: Section 3.1–3.4 seasonality smoothness,
  compact boundedness, 730-day Fourier periodicity and exact 40-year cooling (`-1.0512 K`), Table 3
  AR(4)-to-CAR(4) comparison and quartic Routh–Hurwitz stability (`isHurwitzStable_carMatrix_table3Car4`,
  `isHurwitzStable_carMatrix_ar4ToCar4_table3Ar4`), exponential long-run mean convergence
  `E[S(t)] - Λ(t) → 0` (`tendsto_integral_stratosphericTemp_sub_seasonality`), residual variance
  and local-variance properties, smooth positive sigmoid-Fourier volatility blending
  (`contDiff_sqrt_threeSeasonConnect_of_pos`, `contDiff_sqrt_threeSeasonConnect`), and NIG residual
  scaling, centering, normal variance–mean mixture, and convolution closure.
- `Papers.arxiv_2107_00825.MeanReversionStability`: Section 4.1–4.2 variation coefficient and
  uniform counting measure correspondence (`variationCoeff_uniformCount_eq`), exact 12-month ×
  40-year ANOVA decomposition (`pooledMonthlyVar_eq_within_add_between`) and strict seasonal
  inflation of `|Δ|` (`abs_empiricalVariationCoeff_seasonal_inflation`), 365-day calendar partition,
  intra-month forward-Euler AR(4) equivalence (`intra_month_eulerState4_step_iff`,
  `intra_month_step_of_mem_Ico`), 12-month piecewise-constant propagator solution
  (`annual_piecewiseConst_solution`) and Liouville determinant decay
  (`det_annual_piecewiseConstPropagator_lt_one`), month-by-month Hurwitz stability
  (`isHurwitzStable_monthlyStepCar4Matrix_iff_routhHurwitz`), and an unconditional seasonally
  modulated joint witness (`seasonal_mean_reversion_nonvacuous_witness`).
- `Papers.arxiv_2107_00825`: top-level re-export umbrella.

## Paper-to-Lean Mapping

| Source item (`aip_style_main.tex`) | Lean declaration(s) in `Papers.arxiv_2107_00825` |
| --- | --- |
| §2.1 Eq. `\eqref{eq:general_temp_model}` (L229–232) | `stratosphericTemp`, `deseasonalizedTemp`, `integral_stratosphericTemp` |
| §2.2 Eqs. `\eqref{eq:car(p)-model}`–`\eqref{eq:strat_temp_model}` (L260–289) | `carMatrix`, `carmaProcess`, `carProcess`, `carState_sol_const_of_itoLevyC1Integral` |
| §2.2 Eqs. `\eqref{eq:ar(p)-process}`–`\eqref{eq:CAR_AR}` (L296–310) | `IsARProcess`, `isARProcess_iff_polyLagFilter`, `isLinearLevyOUSol_car_unitLast_iff_components` |
| §2.2 Eq. `\eqref{eq:ar_car_connection}` (L359–365) | `ar4ToCar4Equiv`, `eulerState4_step_iff_isARProcess_car4ToAr4`, `charpoly_carMatrix_ar4ToCar4_comp_sub_one` |
| §2.2 Eqs. `\eqref{eq: formula}`–`\eqref{eq:CAR_speed}` (L372–383) | `ouHalfLife`, `exp_neg_mul_eq_half_iff`, `carHalfLifeFunctional_carMatrix_fin_one_eq_zero_iff`, `exists_pos_carHalfLifeFunctional_eq_zero_of_isHurwitzStable` |
| §2.2 Theorem 1 ``, Eqs. `\eqref{eq:CAR_t_dep_speed}`–`\eqref{eq:solution_OU_4}` (L389–458) | `commute_carMatrix_iff`, `theorem_vectorial_OU_4_repaired`, `theorem_vectorial_OU_4_repaired_itoLevy`, `theorem_vectorial_OU_4_commuting_recovery`, `disproof_theorem_vectorial_OU_4_piecewiseConst`, `disproof_theorem_vectorial_OU_4_smooth`, `standing_hypotheses_nonvacuous` |
| §3.1 Eqs. `\eqref{eq:ds_strat_temp_formula}`–`\eqref{eq:daily_variance_estimate}` (L496–528) | `scaledResidual_mul_cancel`, `variance_eq_second_moment_sub_sq`, `variance_arResidual_eq_second_moment_sub_sq`, `variance_le_second_moment`, `variance_scaledResidual_eq_one` |
| §3.2 Eq. `\eqref{eq:lambda_def}` & Table 2 (L613–644) | `seasonalityFunc`, `contDiff_seasonalityFunc`, `bddOn_seasonalityFunc_Icc`, `seasonalityFunc_add_730`, `table2Seasonality_cooling_40yr` |
| §3.3 Eq. `\eqref{eq:eigenvalueeq_ar(4)}` & Table 3 (L658–682) | `ar4ToCar4_table3Ar4`, `ar4ToCar4_table3Ar4_vs_table3Car4`, `isHurwitzStable_carMatrix_table3Car4`, `tendsto_integral_stratosphericTemp_sub_seasonality` |
| §3.4 Local variance, Eq. `\eqref{eq:wf_2sum}`, Table 4, sigmoid blend, NIG residuals (L739–816) | `localVariance_ge_empiricalVar`, `localVarianceWindow_eq_of_bounds`, `contDiff_sqrt_threeSeasonConnect_of_pos`, `hasLaw_scaled_nig_residual`, `nig_residual_mean_zero_centered`, `nig_normal_variance_mean_mixture`, `nig_convolution_closure` |
| §4.1–4.2 Eq. `\eqref{eq:var_coeff}`, ANOVA inflation, 12-month step CAR(4) (L854–985) | `variationCoeff_uniformCount_eq`, `pooledMonthlyVar_eq_within_add_between`, `abs_empiricalVariationCoeff_seasonal_inflation`, `intra_month_eulerState4_step_iff`, `annual_piecewiseConst_solution`, `det_annual_piecewiseConstPropagator_lt_one`, `isHurwitzStable_monthlyStepCar4Matrix_iff_routhHurwitz`, `seasonal_mean_reversion_nonvacuous_witness` |

## Formalization Notes

1. **Theorem 1 (``, Eq. `\eqref{eq:solution_OU_4}`, `aip_style_main.tex:389-458`, `arXiv:2107.00825v1`) — non-commuting matrix exponential obstruction and Dyson-propagator repair:**
   - The proof at `aip_style_main.tex:431-433` differentiates `exp(-∫₀ᵗ A(s) ds)` term-by-term as
     `-exp(-∫₀ᵗ A(s) ds) A(t)`, which requires `A(t)` to commute with `∫₀ᵗ A(s) ds`.
   - For CAR(`p`) companion matrices (`p ≥ 2`), `Papers.arxiv_2107_00825.commute_carMatrix_iff`
     shows `Commute (carMatrix α) (carMatrix β) ↔ α = β`, so `t ↦ carMatrix (α t)` commutes
     pairwise if and only if `α` is constant (`pairwise_commute_carMatrix_iff`).
   - Literal Eq. `\eqref{eq:solution_OU_4}` (`claimedEq12Formula`) is formally refuted under all
     standing hypotheses of the paper (strictly positive Hurwitz-stable CAR(4) coefficients,
     smooth positive volatility, Lévy process driver, nonzero initial state) in both the 2-step
     piecewise-constant regime (`Papers.arxiv_2107_00825.disproof_theorem_vectorial_OU_4_piecewiseConst`)
     and the `C^∞` smooth regime (`Papers.arxiv_2107_00825.disproof_theorem_vectorial_OU_4_smooth`),
     with standing-hypothesis inhabitance verified by
     `Papers.arxiv_2107_00825.standing_hypotheses_nonvacuous`.
   - Replacing `exp(±∫ A)` with the two-parameter Dyson propagator `TauCeti.linearPropagator`
     repairs Theorem 1 sharply (`theorem_vectorial_OU_4_repaired`,
     `theorem_vectorial_OU_4_repaired_itoLevy`), recovers literal Eq. `\eqref{eq:solution_OU_4}`
     when `A(t)` commutes with `∫₀ᵗ A(s) ds` (`theorem_vectorial_OU_4_commuting_recovery`,
     `theorem_vectorial_OU_4_const_recovery`), and supports all Section 4 12-month piecewise-constant
     results via ordered matrix-exponential propagation (`annual_piecewiseConst_solution`).

2. **Table 3 rounding discrepancy (``, `aip_style_main.tex:667-682`, `arXiv:2107.00825v1`):**
   - Applying Eq. `\eqref{eq:ar_car_connection}` directly to the two-decimal rounded Table 3 AR(4)
     values `β = (1.55, -0.75, 0.28, -0.11)` produces `α = (2.45, 2.10, 0.57, 0.03)`
     (`ar4ToCar4_table3Ar4`), differing by `0.01` in `α₃` from the rounded Table 3 entry `0.56`
     (`ar4ToCar4_table3Ar4_vs_table3Car4`). Both `carMatrix table3Car4` and
     `carMatrix (ar4ToCar4 table3Ar4)` are proved Hurwitz stable
     (`isHurwitzStable_carMatrix_table3Car4`, `isHurwitzStable_carMatrix_ar4ToCar4_table3Ar4`).

3. **Local variance index limit (`aip_style_main.tex:739-743`, `arXiv:2107.00825v1`):**
   - The display on line 740 writes `v(n) ≜ (1/(2n-1)) ∑_{i=0}^{2n-1} (x_i - μ)^2` (`2n` indices
     from `0` to `2n-1`), whereas line 743 explicitly specifies an odd symmetric window of `2n - 1`
     elements centered at each day. `localVarianceWindow` formalizes the symmetric `2n - 1` window
     and `localVarianceWindow_eq_of_bounds` verifies the interior window bounds.

4. **Seasonality Fourier period (``, `aip_style_main.tex:607, 615`, `arXiv:2107.00825v1`):**
   - While line 607 refers to a `365`-day period, the explicit formula `cos(kπt/365)`, `sin(kπt/365)`
     in Eq. `\eqref{eq:lambda_def}` has fundamental period `730` days (`k = 1` gives the biennial
     harmonic and `k = 2` gives the dominant `365`-day annual harmonic `c₄ = -12.09`). This exact
     formula is formalized in `seasonalityFunc` and `seasonalityFunc_add_730`, with exact 40-year
     cooling `-1.0512 K` (`table2Seasonality_cooling_40yr`).

5. **Empirical data analysis and plots:**
   - The ERA-Interim reanalysis temperature dataset, empirical autocorrelation/QQ/NIG plots
     (Figs. 1–9), Kolmogorov–Smirnov test statistics, and unprinted numerical monthly AR(4) fit
     arrays are empirical data artifacts; the formalization covers the mathematical definitions,
     analytical properties, explicit Table 2/3/4 parameter checks, and non-vacuous witnesses.
