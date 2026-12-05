# Learning to Play General-Sum Games Against Multiple Boundedly Rational Agents (`arXiv:2106.05492`)

Lean 4 formalization of the mathematical theory in Eric Zhao, Alexander R. Trott, Caiming Xiong,
and Stephan Zheng, *"Learning to Play General-Sum Games Against Multiple Boundedly Rational
Agents"* (`arXiv:2106.05492`), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of `Mathlib` and `CslibFrontier`.

## Scope and Summary

All well-posed game-theoretic definitions (Section 3, Section 4.1, Section 4.3, Appendix A.2,
Appendix A.4), **Lemma 1** (`lemma:blackwell`), the Section 4.4 / Algorithm 2 `ε₀`-CCE Blackwell
relaxation, the LP feasibility and Lagrangian weak duality foundations, **Definition A.1**
(`def:poa`) with upstream smoothness and weighted affine congestion Price-of-Anarchy bounds,
**Samuelson's game**, and the sharp repaired versions of **Proposition 1** (`prop:generalization`)
and the **Appendix Stackelberg Fragility Proposition** are formalized and proved under standard
Lean axioms.

During formalization, **Lemma 2** (`lemma:halfspace`, `main.tex:984-988`) and its auxiliary-game
smoothness reduction (`main.tex:1450-1500`) were found to admit unconditional counterexamples on a
non-degenerate two-player linear congestion game (`twoEdgeCongestionGame`) with a nonnegative
linear objective. Because **Theorem 1** (`thm:mainthm`), **Corollary 1** (`corollary:strongp`),
and **Corollary 2** (`corollary:inp`) depend directly on Lemma 2 (and additionally admit literal
negative-objective counterexamples), positive claims for those downstream results are omitted and
public standard-Lean-axioms disproofs are provided alongside a joint standing-hypothesis
non-vacuity witness (`Papers.arxiv_2106_05492.standing_hypotheses_nonvacuous`). The empirical
multi-agent reinforcement learning experiments (Sections 5.2, 6, and Appendix B) are simulation
studies rather than mathematical theorems and are not formalized.

## Source & Attribution

- **Title**: *Learning to Play General-Sum Games Against Multiple Boundedly Rational Agents*
- **Author(s)**: Eric Zhao, Alexander R. Trott, Caiming Xiong, Stephan Zheng
- **Copyright**: Copyright © 2021 Eric Zhao, Alexander R. Trott, Caiming Xiong, Stephan Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.05492 (`arXiv:2106.05492`); arXiv:2106.05492
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Lemma 2** (`lemma:halfspace`, `main.tex:984-988`, proof at `main.tex:1412-1501`, `arXiv:2106.05492`): disproved by `Papers.arxiv_2106_05492.lemma_halfspace_literal_false`, `Papers.arxiv_2106_05492.lemma_halfspace_auxiliary_game_not_smooth`, and `Papers.arxiv_2106_05492.lemma_halfspace_auxiliary_oracle_false` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2106_05492.standing_hypotheses_nonvacuous`). Downstream results not formalized (depend on refuted Lemma 2): **Theorem 1** (`thm:mainthm`, `main.tex:992-999`), **Corollary 1** (`corollary:strongp`, `main.tex:1005-1012`), and **Corollary 2** (`corollary:inp`, `main.tex:1015-1018`).
- **Theorem 1** (`thm:mainthm`, `main.tex:992-999`, `arXiv:2106.05492`): literal statement disproved by `Papers.arxiv_2106_05492.thm_mainthm_literal_false`. Downstream results not formalized (depend on refuted Theorem 1): **Corollary 1** (`corollary:strongp`, `main.tex:1005-1012`) and **Corollary 2** (`corollary:inp`, `main.tex:1015-1018`).
- **Corollary 1** (`corollary:strongp`, `main.tex:1005-1012`, `arXiv:2106.05492`): literal statement disproved by `Papers.arxiv_2106_05492.corollary_strongp_literal_false`.
- **Corollary 2** (`corollary:inp`, `main.tex:1015-1018`, `arXiv:2106.05492`): negative-objective promise counterexample `Papers.arxiv_2106_05492.corollary_inp_negative_objective_counterexample` and nonnegative-promise analysis `Papers.arxiv_2106_05492.corollary_inp_nonneg_promise_always_yes` (positive search claim omitted; depends on refuted Theorem 1).

## Formalization Notes

1. **Lemma 2 (`lemma:halfspace`, `main.tex:984-988`, `main.tex:1412-1501`, `arXiv:2106.05492`)**:
   - *Literal factor `ρ` vs. `1 / ρ`*: Because the robust price of anarchy of a cost-minimization game satisfies `ρ ≥ 1`, allowing `y ≤ ρ * max_{x ∈ CCE} ν̄(x)` permits target values strictly above `max_{x ∈ P(A)} ν̄(x)`. On the non-degenerate two-player linear congestion game `twoEdgeCongestionGame` (`(5/3, 1/3)`-smooth, robust PoA `≤ 5/2`) with nonnegative linear objective `indicatorObj` (`ν(a) = 1_{a_0 = true}`, whose shifted cost game `tildeGame indicatorObj 1` is `(1/2, 1/2)`-smooth with robust PoA `1`), taking `ρ = 5/2`, `y = 5/2`, `β = (0, 0, 0, 0, 1)`, and `ε = 1` gives `β · v(σ) ≥ 3/2 > 1` for every `σ ∈ P(A)` (`Papers.arxiv_2106_05492.lemma_halfspace_literal_false`).
   - *Irreparable breakdown of the auxiliary-game reduction*: Even after replacing `ρ` by `1 / ρ` and restricting to nonnegative `ν ∈ [0, 1]`, the auxiliary cost-minimization game `halfspaceAuxGame` defined at `main.tex:1452` fails to inherit smoothness from `G` and `G̃` because the player-independent term `c_i^{(3)}` carries coefficient `1` rather than `μ` in the smoothness sum (`main.tex:1489-1499`) and the player blocks carry unequal weights `‖β_i‖₁`. On `twoEdgeUtilityGame` with `indicatorObj` and normalized nonnegative weights `counterexampleBeta`, `halfspaceAuxGame` is not `(λ, μ)`-smooth for any `λ > 0` and any `μ ∈ ℝ` (`Papers.arxiv_2106_05492.lemma_halfspace_auxiliary_game_not_smooth`), and the profile `![false, true]` is a pure Nash equilibrium (hence a CCE and fixed point of no-regret dynamics) of `halfspaceAuxGame` attaining `β · v(![false, true]) = y / 21 > 0` for every `y > 0`, including `y = (1 / ρ) * max_{CCE} ν̄ = 2 / 5` (`Papers.arxiv_2106_05492.lemma_halfspace_auxiliary_oracle_false`).
2. **Theorem 1 (`thm:mainthm`, `main.tex:992-999`), Corollary 1 (`corollary:strongp`, `main.tex:1005-1012`), and Corollary 2 (`corollary:inp`, `main.tex:1015-1018`, `arXiv:2106.05492`)**:
   - The proof of Theorem 1 (`main.tex:1506`) relies directly on Lemma 2, and Corollaries 1 and 2 follow from Theorem 1. Accordingly, positive algorithmic claims for Theorem 1, Corollary 1, and Corollary 2 are omitted as downstream consequences of refuted Lemma 2 (see `## Refuted Key Results` above).
   - In addition, the literal statements omit any nonnegativity assumption on `ν` (indeed `main.tex:943` and `main.tex:1066` take `ν = -u_0`). When `max_{CCE} ν̄ < 0` and `ρ > 1`, scaling by `1 / ρ` (or `0.38`) raises the threshold above `max_{x ∈ P(A)} ν̄(x)`, making the target inequality unsatisfiable by any distribution `σ ∈ P(A)` (`Papers.arxiv_2106_05492.thm_mainthm_literal_false`, `Papers.arxiv_2106_05492.corollary_strongp_literal_false` with `ν = -socialCost` on `twoEdgeCongestionGame`, and `Papers.arxiv_2106_05492.corollary_inp_negative_objective_counterexample`).
   - For Corollary 1, the statement also drops any smoothness restriction on `G̃` ("for any linear function `ν`"), even though smoothness of `G` alone does not control an arbitrary polynomial-expectation nonnegative objective `ν`.
   - For Corollary 2, when `0 ≤ max_{CCE} ν̄` and `ρ ≥ 1`, the hypothesis `(1 / ρ) max_{CCE} ν̄ > min_{CCE} ν̄` already forces `max_{CCE} ν̄ > min_{CCE} ν̄`, making the literal decision question `Γ` (`main.tex:945-949`) identically true on that promise class (`Papers.arxiv_2106_05492.corollary_inp_nonneg_promise_always_yes`), while the intended search problem of computing a non-minimal CCE depends on Theorem 1.
3. **Proposition 1 (`prop:generalization`, `main.tex:1041-1055`, proof at `main.tex:1546-1579`, `arXiv:2106.05492`)**:
   - Under subjective rationality (`‖u_i - ũ_i‖_∞ ≤ γ_s`), perturbing payoffs shifts both `ū_i(σ)` and `ū_i(a_i, σ_{-i})`, producing regret up to `2 γ_s` rather than `γ_s` (`Papers.arxiv_2106_05492.prop_generalization_subjective_literal_false`).
   - When an agent simultaneously violates multiple assumptions (subjective rationality `γ_s`, procedural rationality `γ_p`, and non-myopia `γ_m`), the regret contributions add rather than combining by `max` (`Papers.arxiv_2106_05492.prop_generalization_combined_literal_false`).
   - The proof's remark (`main.tex:1562`) that `ε_i`-CCE coincides with the union of exact CCEs under `(ε_i / 2)`-perturbed utilities holds in the forward direction (`Papers.arxiv_2106_05492.subjectiveRationality_subset_approxCce`), while the reverse inclusion fails on mixed strategies (`Papers.arxiv_2106_05492.exists_approxCCE_not_perturbedCCE`).
   - The sharp repaired inclusions are proved in `Papers.arxiv_2106_05492.subjectiveRationality_subset_approxCce`, `Papers.arxiv_2106_05492.proceduralRationality_subset_approxCce`, `Papers.arxiv_2106_05492.nonMyopic_subset_approxCce`, `Papers.arxiv_2106_05492.nonMyopic_subset_approxCce_paper_bound`, and `Papers.arxiv_2106_05492.boundedlyRational_subset_approxCce`.
4. **Appendix Stackelberg Fragility Proposition (`main.tex:1521-1524`, `arXiv:2106.05492`)**:
   - For every finite single-follower Stackelberg game and every convergent sequence `x_0^{(t)} → x_0`, upper hemicontinuity of the best-response correspondence (`Papers.arxiv_2106_05492.eventually_followerBestResponse_subset`) gives `BR(x_0^{(t)}) ⊆ BR(x_0)` for all sufficiently large `t`, so the literal `min_{BR(x_0)} - max_{BR(x_0^{(t)})}` gap is eventually nonpositive (`Papers.arxiv_2106_05492.appendix_prop_stackelberg_literal_false`).
   - Replacing `min_{BR(x_0)}` by `max_{BR(x_0)}` (strong Stackelberg equilibrium) and requiring `|A_0| ≥ 2` yields the true fragility result with constant gap `1` for every fixed leader mixed strategy `x_0 ∈ P(A_0)` (`Papers.arxiv_2106_05492.appendix_prop_stackelberg_repaired`).
5. **Lemma 1 proof dimension factor & Equation (14) Lagrangian sign (`main.tex:1388-1409`, `main.tex:1103-1104`, `arXiv:2106.05492`)**:
   - In the proof of Lemma 1, the Euclidean norm bound on `v(x) ∈ ℝ^{1 + m}` scales with `√(m + 1)` rather than a dimension-free constant `4`; the statement itself (`Poly(1 / ε, n, m)`) holds verbatim and is proved with the explicit polynomial round count `blackwellRounds m (2 B) ε = max 1 ⌈4 (m + 1) B² / ε²⌉` (`Papers.arxiv_2106_05492.lemma_blackwell`, `Papers.arxiv_2106_05492.blackwellRounds_le`).
   - In the Lagrangian relaxation (`eq:lagdual`, `main.tex:1104`), penalizing positive regret violations `Reg_i(x) - ε > 0` in a minimization problem requires `+ ∑_i λ_i (Reg_i(x) - ε)` for `λ_i ≥ 0`, formalized in `Papers.arxiv_2106_05492.lagrangian_weak_duality`.

## Module Overview & Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_05492` | Status |
| :--- | :--- | :--- |
| Section 3, 4.1, 4.3 definitions (`L834-952`, `L1044-1053`) | `GeneralSumGame`, `LeaderFollowerGame`, `IsDominantStrategy`, `IsMNE`, `IsCCE`, `IsEpsCCE`, `blackwellVec`, `relaxedBlackwellVec`, `IsBoundedlyRationalCCE`, `DecisionProblemGamma` | Formalized |
| Lemma 1 (`lemma:blackwell`, `L959-975`, `L1325-1410`) | `lemma_blackwell`, `lemma_blackwell_approx_oracle`, `halfspace_satisfiable_of_isCCE`, `blackwellRounds_le` | Proved |
| Section 4.4 / Algorithm 2 relaxation (`L1057-1065`, `L1764-1808`) | `algorithm_theoryinner_blackwell_guarantee`, `relaxed_halfspace_satisfiable_of_isEpsCCE` | Proved |
| Eq. (14) & (15) LP / Lagrangian (`L1100-1107`, `L1329-1332`) | `isCCE_iff_lp_constraints`, `lagrangian_weak_duality`, `halfspace_dot_eq_cost_add` | Proved |
| Definition A.1 (`def:poa`, `L1413-1421`) | `IsSmoothCostGame`, `robustPoARatio`, `smooth_cce_expected_socialCost_le`, `weightedAffineCongestion_isSmooth`, `weightedAffineCongestion_cce_poa` | Formalized (reusing `CslibFrontier`) |
| Lemma 2 (`lemma:halfspace`, `L984-988`, `L1412-1501`) | `lemma_halfspace_literal_false`, `lemma_halfspace_auxiliary_game_not_smooth`, `lemma_halfspace_auxiliary_oracle_false` | Refuted |
| Theorem 1 (`thm:mainthm`, `L992-999`, `L1503-1508`) | `thm_mainthm_literal_false` (positive claim omitted; depends on Lemma 2) | Refuted / omitted |
| Corollary 1 (`corollary:strongp`, `L1005-1012`) | `corollary_strongp_literal_false` (positive claim omitted; depends on Theorem 1) | Refuted / omitted |
| Corollary 2 (`corollary:inp`, `L1015-1018`) | `corollary_inp_negative_objective_counterexample`, `corollary_inp_nonneg_promise_always_yes` (positive claim omitted; depends on Theorem 1) | Analyzed / omitted |
| Proposition 1 (`prop:generalization`, `L1041-1055`, `L1546-1579`) | `prop_generalization_subjective_literal_false`, `prop_generalization_combined_literal_false`, `exists_approxCCE_not_perturbedCCE`, `subjectiveRationality_subset_approxCce`, `proceduralRationality_subset_approxCce`, `nonMyopic_subset_approxCce`, `nonMyopic_subset_approxCce_paper_bound`, `boundedlyRational_subset_approxCce` | Counterexample + sharp repair proved |
| Appendix Stackelberg Proposition (`L1521-1524`) | `eventually_followerBestResponse_subset`, `appendix_prop_stackelberg_literal_false`, `appendix_prop_stackelberg_repaired` | Counterexample + sharp repair proved |
| Samuelson's game (`L1527-1544`) | `samuelsonGame`, `samuelsonGame_unique_pureNash`, `samuelsonGame_exact_br`, `samuelsonGame_eps_br_robust` | Proved |

## Upstream `CslibFrontier` Declarations Reused

* `Cslib.GameTheory.CostGame`, `CostGame.IsPureNash`, `CostGame.socialCost` (`CslibFrontier.GameTheory.Strategic.Basic`)
* `Cslib.GameTheory.IsMixedStrategy` (`CslibFrontier.GameTheory.MixedStrategy`)
* `Cslib.GameTheory.productWeight`, `productDist` (`CslibFrontier.GameTheory.Strategic.Mixed`)
* `Cslib.GameTheory.CostGame.IsMixedNash`, `exists_isMixedNash`, `IsMixedNash.isCoarseCorrelatedEquilibrium` (`CslibFrontier.GameTheory.Strategic.Nash`)
* `Cslib.GameTheory.CostGame.IsSmooth`, `IsCoarseCorrelatedEquilibrium`, `IsSmooth.expected_socialCost_le`, `IsPureNash.isCoarseCorrelatedEquilibrium` (`CslibFrontier.GameTheory.Strategic.Smooth`)
* `Cslib.GameTheory.timeAverage`, `timeAverage_sum` (`CslibFrontier.GameTheory.Strategic.NoRegret`)
* `Cslib.GameTheory.CostGame.IsApproxCoarseCorrelatedEquilibrium` (`CslibFrontier.GameTheory.Strategic.RegretMatching`)
* `Cslib.GameTheory.WeightedCongestionGame`, `HasAffineLatencies`, `toUniformCongestionGame`, `isSmooth_of_hasAffineLatencies`, `expected_socialCost_le` (`CslibFrontier.GameTheory.Congestion.{Weighted,Affine,WeightedAffine}`)
* `Cslib.MachineLearning.OnlineLearning.Experts.blackwell_orthant_coord_le` (`CslibFrontier.MachineLearning.OnlineLearning.RegretMatching`)
