# Message Delivery in the Plane by Robots with Different Speeds

Lean 4 formalization of *Message Delivery in the Plane by Robots with Different Speeds* by Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce (`arXiv:2109.12185`).

## Source & Attribution

- **Title**: *Message Delivery in the Plane by Robots with Different Speeds*
- **Author(s)**: Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce
- **Copyright**: Copyright © 2021 Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12185 (`arXiv:2109.12185`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers Sections 1–5 of `arXiv:2109.12185` in Lean 4 (`v4.36.0`), proving all sound definitions, lemmas, theorems, remarks, and examples unconditionally under standard Lean axioms, providing compiling counterexamples and sharp repairs for four repairable statements in Sections 2–3, and formally refuting the lower-bound claim for Algorithm 4 at `main.tex:1267-1271` (together with its dependent logarithmic threshold in Remark 2 at `main.tex:1309`), replacing it with the exact tight competitive ratio `1 / (1 - (2 - 2^(1/n))^n)`.

Upstream shared-library reuse: Section 2 reuses `EuclideanGeometry.Sphere.apollonius`, `apolloniusCenter`, `apolloniusRadius`, `mem_apollonius_iff`, `mem_closedBall_apollonius_iff`, `exists_nonneg_ray_mem_closedBall_apollonius_iff`, `ray_apollonius_tangent_spec`, and `ray_mem_closedBall_apollonius_iff_mem_Icc` from `PaperLib.Geometry.Euclidean.ApolloniusCircle`.

## Refuted Key Results

- **Theorem 6 (main.tex:1267, `arXiv:2109.12185`)** — disproved by `Papers.arxiv_2109_12185.thm_alg4_lower_bound_refuted` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2109_12185.alg4_standing_hypotheses_nonvacuous`; exact tight bounds: `Papers.arxiv_2109_12185.alg4_competitive_ratio_exact_upper`, `Papers.arxiv_2109_12185.alg4_exact_lower_construction`): the source states that for every `n > 2` robots there exists a deployment on which Algorithm 4 has competitive ratio at least `2 - 2 / (2^n - 1)`. This claim does not hold for any `n > 2`: for every `n ≥ 1` and every solvable `n`-robot instance with `S ≠ D`, Algorithm 4's competitive ratio is at most `exactAlg4Ratio n = 1 / (1 - (2 - 2^(1/n))^n)` (attained tightly by `sharpAlg4Instance n`), which is strictly smaller than `2 - 2 / (2^n - 1)` for all `n > 2`.
- **Remark 2 (main.tex:1308, `arXiv:2109.12185`)** (quantitative threshold `n > log(1 + 2 / ε)`) — disproved by `Papers.arxiv_2109_12185.remark_alg4_log_threshold_refuted`. Downstream results not formalized (depend on refuted Theorem 6 at `main.tex:1267`): the quantitative logarithmic threshold in Remark 2 (`main.tex:1308-1312`). The qualitative statement of Remark 2 — that Algorithm 4's worst-case competitive ratio approaches `2` as `n → ∞` — holds and is formalized in `Papers.arxiv_2109_12185.remark_alg4_approaches_two`.

## Formalization Notes

1. **Algorithm 1 (`alg:two_robot_source_opt`, `main.tex:430`, `arXiv:2109.12185`) and Theorem 1 proof display (`main.tex:551-553`)**: Line 430 checks `sin(β) ≤ 1 / v` rather than `β ≤ arcsin(1 / v)` (equivalently `β ≤ π / 2 ∧ sin(β) ≤ 1 / v`), so obtuse angles `β = ∠SKD ∈ (π / 2, π)` with small `sin(β)` enter the straight-line branch and select a suboptimal point in the lower half-plane without triggering line 434. This is witnessed by `Papers.arxiv_2109_12185.alg1_literal_counterexample` (`S = (0,0), K = (1,0), D = (2, 1/10), v = 2`). In addition, lines 435/441 specify `M` only by the radial angle-bisector condition (which has multiple roots on the circle), and the collinearity equation on `main.tex:551-553` uses unscaled `|SK|` and `1` where the scaled Apollonius quantities `|CK|` and `R` belong. The repaired algorithm `Papers.arxiv_2109_12185.alg1Repaired` checks segment–Apollonius intersection (characterized via `∠SKD ≤ arcsin(1/v)` and entry distance in `Papers.arxiv_2109_12185.segIntersectsApollonius_iff_angle_and_entry`) and otherwise selects the minimizer over the Apollonius circle, yielding exact optimality (`Papers.arxiv_2109_12185.thm_source_repaired`), the radial angle-bisector property (`Papers.arxiv_2109_12185.optimal_handover_angle_bisector`), and Alhazen's degree-4 algebraic equation in `tan(α / 2)` (`Papers.arxiv_2109_12185.alhazen_collinearity_and_quartic`).
2. **Lemma 5 (`lm:trajectory1`, `main.tex:648-668`, `arXiv:2109.12185`)**: Squaring `(eq:par1)`–`(eq:par2)` to obtain `(eq:par3)` introduces a spurious negative-time branch `|KM| / v = ||SM| - a|`. On `S = (0,0), L = (1,0), K = (3,0), D = (1,0), v = 2`, the point `M = (5/3, 0)` satisfies `(eq:par3)` with objective `1 < 5/3 = optEucl`, witnessed by `Papers.arxiv_2109_12185.lm_trajectory1_unconstrained_counterexample`. Adding the nonnegative branch guard `Papers.arxiv_2109_12185.par3SignCond` restores exact equivalence with `handoverLocus` and Case-3 optimality (`Papers.arxiv_2109_12185.lm_trajectory1_repaired`).
3. **Algorithm 2 (`alg:two_robot_opt`, `main.tex:752-767`, `arXiv:2109.12185`)**: Line 756 returns `(|KS| + |KD|) / v` rather than `(|KS| + |SD|) / v` (`Papers.arxiv_2109_12185.alg2_literal_case1_counterexample`), and lines 757–758 test `|KD| / v ≥ |SD|` and return `|SD|`, omitting the initial travel term `|LS|` present in the Case 2 specification at `main.tex:261` (`Papers.arxiv_2109_12185.alg2_literal_case2_counterexample`; note `main.tex:590` also omits `/ v`). Restoring `(|KS| + |SD|) / v`, `|LS| + |SD| ≤ |KD| / v`, and the sign-constrained Case-3 locus yields `Papers.arxiv_2109_12185.alg2Repaired` and exact optimality (`Papers.arxiv_2109_12185.thm_optimal_trajectory_2_repaired`). Note also that while `(eq:par3a)` reduces to a quadratic in `x₂²` (`Papers.arxiv_2109_12185.par3a_biquadratic`), general-case `L ≠ S` minimization is formulated via the exact handover-locus infimum rather than claiming a radical closed form.
4. **Claim 1 (`main.tex:1035-1038`, `arXiv:2109.12185`)**: The literal inequality `Grid(p') ≤ Opt_Rect(p) + (n - 1) ε` omits the initial-position rounding term for the first carrier and the second endpoint shift on intermediate hops, failing for `n = 1` (`Papers.arxiv_2109_12185.claim1_literal_counterexample_one`) and `n = 2` (`Papers.arxiv_2109_12185.claim1_literal_counterexample_two`). The sharp bound `optGrid S ε I' ≤ optRect I + (2 * n - 1) * ε` is proved in `Papers.arxiv_2109_12185.claim1_repaired`. Choosing `ε ≤ ε' / (2 * n)` preserves Theorem 3 (`thm:grid`) and its asymptotic complexity `O(n³ (Δ / ε')² log(n Δ / ε'))` verbatim (`Papers.arxiv_2109_12185.thm_grid`, `Papers.arxiv_2109_12185.thm_grid_complexity`).
5. **Theorem 6 (`main.tex:1267-1271`, `arXiv:2109.12185`) and Remark 2 (`main.tex:1308-1312`)**: In the source's construction (`main.tex:1292-1304`), the recursively defined positions become negative before `n - 1` and the final simplification `4 / (2 + 2 / (2^n - 1)) = 2 - 2 / (2^n - 1)` is off by `2 / (2^n (2^n - 1))`; moreover, no deployment for any `n > 2` can reach `2 - 2 / (2^n - 1)` because the true supremum competitive ratio of Algorithm 4 is `1 / (1 - (2 - 2^(1/n))^n) = 2 - Θ(1 / n)` (`Papers.arxiv_2109_12185.alg4_competitive_ratio_exact_upper`, `Papers.arxiv_2109_12185.alg4_exact_lower_construction`). The literal lower-bound claim is disproved in `Papers.arxiv_2109_12185.thm_alg4_lower_bound_refuted` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2109_12185.alg4_standing_hypotheses_nonvacuous`), and the dependent logarithmic threshold `n > log(1 + 2 / ε)` in Remark 2 is disproved in `Papers.arxiv_2109_12185.remark_alg4_log_threshold_refuted`, while the qualitative approach to `2` is proved in `Papers.arxiv_2109_12185.remark_alg4_approaches_two`. See `## Refuted Key Results` above.

## Modules & Correspondence Table

| Source Item (`main.tex`) | Module | Lean Declaration (`Papers.arxiv_2109_12185.*`) |
| --- | --- | --- |
| Model & F2F schedules (`sec:model`, L134–176) | `Defs.lean` | `Plane`, `rectDist`, `Instance`, `IsValidTrajectory`, `DeliverySchedule`, `optEucl`, `optRect`, `OnlineAlgorithm`, `alg4Time`, `alg4Online` |
| Cases 1 & 2 (L257–265) | `TwoRobotSource.lean` | `twoRobot_opt_case1`, `twoRobot_opt_case2` |
| Lemma 1 (`lm:optimal_m`, L278–281) | `TwoRobotSource.lean` | `lm_optimal_m` |
| Lemma 2 & Def. Apollonius Circle (`lm:apollonius`, L362–385) | `TwoRobotSource.lean` | `apolloniusCircle`, `lm_apollonius` |
| Lemma 3 (`lm:on_apollonius`, L391–396) | `TwoRobotSource.lean` | `lm_on_apollonius` |
| Algorithm 1 & Theorem 1 (`alg:two_robot_source_opt`, `thm:source`, L422–555) | `TwoRobotSource.lean` | `alg1_literal_counterexample`, `segIntersectsApollonius_iff_angle_and_entry`, `alg1Repaired`, `thm_source_repaired`, `optimal_handover_angle_bisector`, `alhazen_collinearity_and_quartic` |
| Lemma 4 (`lm:similitude`, L608–619) | `TwoRobotGeneral.lean` | `lm_similitude` |
| Lemma 5 (`lm:trajectory1`, L648–668) & symmetries (`eq:par3a`, L725–749) | `TwoRobotGeneral.lean` | `lm_trajectory1_unconstrained_counterexample`, `lm_trajectory1_repaired`, `par3a_symm_horizontal`, `par3a_symm_vertical`, `par3a_biquadratic` |
| Algorithm 2 & Theorem 2 (`alg:two_robot_opt`, `thm:optimal_trajectory_2`, L752–774) | `TwoRobotGeneral.lean` | `alg2_literal_case1_counterexample`, `alg2_literal_case2_counterexample`, `alg2Repaired`, `thm_optimal_trajectory_2_repaired`, `twoRobot_case3_nonvacuous` |
| Lemma 6 (`lm:sqrt2`, L839–847) | `GridRounding.lean` | `lm_sqrt2` |
| Claim 1 (L1035–1054) | `GridRounding.lean` | `claim1_literal_counterexample_one`, `claim1_literal_counterexample_two`, `claim1_repaired` |
| Algorithm 3 & Theorem 3 (`alg:grid1`, `thm:grid`, L1011–1070) | `GridApproximation.lean` | `GridBox`, `gridDP`, `gridDP_eq_optGrid`, `exists_phase1_phase2_schedule`, `thm_grid_aligned`, `thm_grid`, `thm_grid_complexity` |
| Algorithm 4 & Theorem 4 (`alg:approx1`, `thm:approx-new2D`, L1092–1114) | `OnlineUpperBounds.lean` | `exactAlg4Ratio`, `alg4_competitive_ratio_exact_upper`, `thm_approx_new2D` |
| Example 1 (`ex:2`) & Remark 1 (L1165–1194) | `OnlineUpperBounds.lean` | `remark_two_robot_parametrized`, `example_two_robot_tight` |
| Theorem 5 (`thm:pony_online`, L1198–1201) | `OnlineUpperBounds.lean` | `thm_pony_online` |
| Theorem 6 (L1267–1271) & Remark 2 (L1308–1312) | `OnlineUpperBounds.lean` | `alg4_exact_lower_construction`, `thm_alg4_lower_bound_refuted`, `alg4_standing_hypotheses_nonvacuous`, `remark_alg4_approaches_two`, `remark_alg4_log_threshold_refuted` |
| Theorem 7 (`thm:lowerbound1`, L1327–1330) | `OnlineLowerBounds.lean` | `thm_lowerbound1` |
| Theorem 8 (`thm:lowerbound2`, L1413–1416) | `OnlineLowerBounds.lean` | `thm_lowerbound2` |

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2109_12185'
lake exe axioms --module 'Papers.arxiv_2109_12185'
lake exe runLinter --no-build
```
