# Value-Function-based Sequential Minimization for Bi-level Optimization

Lean 4 formalization of **arXiv:2110.04974v2** in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies present in Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin Zhang, and Yixuan Zhang, *"Value-Function-based Sequential Minimization for Bi-level Optimization"* (`arXiv:2110.04974v2`), together with compiling Euclidean counterexamples in `Papers/arxiv_2110_04974/Errata.lean` and `Papers/arxiv_2110_04974/PessimisticCounterexample.lean` and amended statements in `Papers/arxiv_2110_04974/ConvergenceBounds.lean` and `Papers/arxiv_2110_04974/Convergence.lean`, plus a historical note on a v1-only benchmark discrepancy already corrected in v2.

---

### 1. Multi-Constraint Lower-Level Strict Feasibility in Lemma 2 and Theorem 1

- **Source location**: `arXiv:2110.04974v2`, Section 4.1, Assumption 1 (condition (4)), the reduction remark for $J' \neq 1$, Lemma 2, and Theorem 1.
- **Note**: Assumption 1.(4) states that $0$ is not a local minimum of $y \mapsto h_{j'}(x, y)$ for each individual lower-level inequality constraint $j' \in \{1, \dots, J'\}$, and the subsequent remark states that the proofs for $J' \neq 1$ parallel the single-constraint case $J' = 1$. When $J' = 1$, Assumption 1.(4) guarantees that near any boundary point $\bar{y}$ with $h_1(\bar{x}, \bar{y}) = 0$ there exist points $\hat{y}$ with $h_1(\bar{x}, \hat{y}) < 0$. When $J' \ge 2$, however, Assumption 1.(4) applied componentwise does not ensure the existence of a single point $\hat{y}$ near $\bar{y}$ satisfying $h_{j'}(\bar{x}, \hat{y}) < 0$ simultaneously for all $j'$. Consequently, the strict barrier feasible set $\{z \mid \forall j',\, h_{j'}(x, z) < 0\}$ can be empty even when all four parts of Assumption 1 hold, causing the barrier-regularized lower-level value $f_k^*(x)$ to equal $+\infty > f^*(x)$ (counterexample to Lemma 2) and causing the BVFSM subproblems $\varphi_k(x)$ to drop the lower-level optimality penalty and converge below $\varphi(x)$ (counterexample to both epiconvergence and $\inf_{x \in X} \varphi(x) \le \liminf_{k \to \infty} \inf_{x \in X} \varphi_k(x)$ in Theorem 1).
- **Lean counterexample**: `Papers.arxiv_2110_04974.erratum_lemma2_theorem1_multiConstraint` in `Papers/arxiv_2110_04974/Errata.lean`, constructed on $E = \mathbb{R}$, $Y = \mathbb{R}^2$, $X = \{0\}$, $J = 0$, $J' = 2$ with $F(x, y) = (y_1 - 1)^2 + y_0^2$, $f(x, y) = y_1^2$, $h_0(x, y) = y_0$, and $h_1(x, y) = -y_0$.
- **Amended statements**: In `Papers/arxiv_2110_04974/ConvergenceBounds.lean` and `Papers/arxiv_2110_04974/Convergence.lean`:
  - For $J' = 1$, Lemma 2, Lemma 3, and Theorem 1 are proved unconditionally from `BilevelAssumptions` (`limsup_constrRegLowerVal_le_of_finOne`, `le_liminf_constrBvfsmApproxVal_of_finOne`, `epiconverges_constrBvfsmApproxVal_of_finOne`, `isMinOn_and_tendsto_constrOptBilevelVal_of_finOne`).
  - For general $J'$, Lemma 2, Lemma 3, and Theorem 1 are proved under `BilevelAssumptions` and the additional joint strict lower-level feasibility approximation hypothesis `∀ x ∈ X, ∀ y ∈ constrLowerFeasSet h x, ∀ ε > 0, ∃ z : Y, (∀ j' : Fin J', h j' (x, z) < 0) ∧ ‖z - y‖ < ε` (`limsup_constrRegLowerVal_le`, `le_liminf_constrBvfsmApproxVal`, `epiconverges_constrBvfsmApproxVal`, `limsup_iInf_constrBvfsmApproxVal_le`, `isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto`, `exists_subseq_tendsto_isMinOn_constrOptBilevelVal`).

---

### 2. Hypoconvergence vs. Epiconvergence and Minimizer Convergence in Corollary 1

- **Source location**: `arXiv:2110.04974v2`, Section 4.1, Corollary 1.
- **Note**: For pessimistic bilevel optimization $\varphi^p(x) = \max_{y \in S(x)} F(x, y) = -\min_{y \in S(x)} (-F(x, y))$, replacing $F$ by $-F$ in Theorem 1 yields epiconvergence of $-\varphi_k^p + \delta_X$ to $-\varphi^p + \delta_X$, which is *hypoconvergence* (not epiconvergence) of $\varphi_k^p$ to $\varphi^p$ on $X$. While the upper semicontinuity inequality $\limsup_{k \to \infty} \inf_{x \in X} \varphi_k^p(x) \le \inf_{x \in X} \varphi^p(x)$ holds unconditionally, the marginal supremum $\varphi^p$ need not be lower semicontinuous on $X$. Even when global minimizers $x_k \in \arg\min_{x \in X} \varphi_k^p(x)$ converge to $\tilde{x} \in X$ and $\inf_{x \in X} \varphi_k^p(x) \to \inf_{x \in X} \varphi^p(x)$, the limit $\tilde{x}$ can fail to minimize $\varphi^p$ on $X$.
- **Lean counterexample**: `Papers.arxiv_2110_04974.erratum_corollary1_pessimistic_minimizer` in `Papers/arxiv_2110_04974/PessimisticCounterexample.lean`, constructed on $E = \mathbb{R}$, $Y = \mathbb{R}$, $X = [-1, 1]$ with $C^\infty$ objectives $F(x, y) = x^2 + 5y^2 - y^4$ and $f(x, y) = y^2(y - 1)^2 - x y^2$, strictly positive schedules $\mu_k = \theta_k = (k + 1)^{-2}$, and $P_k(\omega) = \mathrm{quadPenalty}(\omega, (k + 1)^{-8})$. All stated hypotheses of Corollary 1 hold and global minimizers $x_k \in \arg\min_{x \in X} \varphi_k^p(x)$ satisfy $x_k \to 0$ with $\inf_{x \in X} \varphi_k^p(x) \to 0 = \inf_{x \in X} \varphi^p(x)$, yet $\varphi^p(0) = 4 > 1/4 = \varphi^p(-1/2)$, so $0 \notin \arg\min_{x \in X} \varphi^p(x)$.
- **Amended statements**: In `Papers/arxiv_2110_04974/Convergence.lean`, restricted hypoconvergence (`tendstoHypoOn_pessBvfsmApproxVal`) and the infimum upper bound (`limsup_iInf_pessBvfsmApproxVal_le`) are proved unconditionally; minimizer and optimal-value convergence are proved both under within-$X$ lower semicontinuity of $\varphi^p$ at $\tilde{x}$ (`isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc`) and when $S(\tilde{x})$ is a singleton and $f$ is locally uniformly level-bounded in $y$ on $X$ (`isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet`).

---

### 3. Section 5.1 Pessimistic Benchmark (Resolved in arXiv v2)

- **Source location**: `arXiv:2110.04974v1` Section 5.1; corrected in `arXiv:2110.04974v2`, Section 5.1 and Appendix B.3.
- **Note**: In `arXiv:2110.04974v1` (Section 5.1), when constructing a pessimistic numerical benchmark from the non-convex optimistic benchmark ($n = 2$, $a = 2$, $c = (2, 2)$) by replacing $+\|y - a - c\|^2$ with $-\|y - a - c\|^2$, the manuscript stated that the resulting pessimistic problem shared the optimal solution $x^* = -2/3 + \pi$ of the optimistic problem. This was a v1-only error: in `arXiv:2110.04974v2` (Section 5.1 and Appendix B.3), the authors already corrected the optimal solution to $(-2 + \pi/2, 4 \pm \pi, 4 \pm \pi)$. For completeness, `Papers.arxiv_2110_04974.erratum_sec4_pessimistic_example_optimal_solution` in `Papers/arxiv_2110_04974/Errata.lean` (retained under its original declaration name) formally confirms that the v1 optimistic minimizer $x^* = -2/3 + \pi$ is not optimal for $F_{\mathrm{pbo}}(x, y) = (x - 2)^2 - ((y_0 - 4)^2 + (y_1 - 4)^2)$ and $f_{\mathrm{pbo}}(x, y) = \sin(x + y_0 - 2) + \sin(x + y_1 - 2)$, showing $\varphi^p(2) \le 0 < \frac{1}{2}(\pi - 8/3)^2 \le \varphi^p(-2/3 + \pi)$.

## Source & Attribution

- **Title**: *Value-Function-based Sequential Minimization for Bi-level Optimization*
- **Author(s)**: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin Zhang, Yixuan Zhang
- **Copyright**: Copyright © 2021 Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin Zhang, Yixuan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04974 (`arXiv:2110.04974v2`, submitted 2021-10-10, updated 2023-05-06); arXiv cs.LG, math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, formulations, hypergradient differentiability propositions, sequential epiconvergence/hypoconvergence theorems, and analytical Section 5.1 benchmarks in `arXiv:2110.04974v2`:

- **Formalized**:
  - Section 1, Section 2 & Section 3.1: Optimistic bilevel problem, value-function single-level reformulation, regularized lower-level value function, BVFSM objective, extended-real barrier/penalty/modified-barrier classes, and all Table 1 concrete auxiliary functions (quadratic penalty, polynomial penalty, inverse barrier, truncated log barrier).
  - Section 3.2: Hypergradient differentiability and Hilbert-space gradient formulas (Proposition 1) and Algorithms 1–2.
  - Section 3.3 & Section 3.4: Constrained and pessimistic bilevel formulations, BVFSM approximations, and hypergradient formulas (Propositions 2 and 3).
  - Section 4.1: Epiconvergence, standing assumptions (Assumption 1), sequential penalty/barrier schedule properties (Lemma 1), lower-level and BVFSM value bounds (Lemmas 2–4), global optimistic convergence (Theorem 1), and pessimistic convergence (Corollary 1), including amended statements and compiling Euclidean counterexamples documented in `## Formalization Notes`.
  - Section 5.1: Constrained and non-convex Euclidean benchmark problems and concrete Euclidean instantiations of Propositions 1–3 and Corollary 1.
- **Outside formal scope**:
  - Section 4.2 (Table 3 asymptotic time/space big-$O$ complexity comparison) and Sections 5.2–5.4 (PyTorch empirical evaluations on data hyper-cleaning, few-shot learning, and generative adversarial networks).

## Module Map

| Module | Contents | Primary Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2110_04974.lean` | Umbrella module re-exporting all paper modules | — |
| `Papers/arxiv_2110_04974/AuxFunctions.lean` | Extended-real lift, `IsStdBarrier`, `IsStdPenalty`, `modifiedBarrier`, quadratic/polynomial/inverse auxiliary functions | `erealLift`, `IsStdBarrier`, `IsStdPenalty`, `quadPenalty`, `polyPenalty`, `invBarrier` |
| `Papers/arxiv_2110_04974/TruncLogBarrier.lean` | Table 1 truncated log barrier and `C^2` / barrier verification | `truncLogBarrier`, `truncLogDeriv1`, `hasDerivAt_truncLogBarrier_toReal`, `contDiffOn_truncLogBarrier_toReal`, `isStdBarrier_truncLogBarrier` |
| `Papers/arxiv_2110_04974/BilevelProblem.lean` | Optimistic, constrained, and pessimistic BLO & BVFSM objectives, Algorithms 1–2 | `optBilevelVal`, `optBilevelVal_eq_iInf_le_lowerVal`, `regLowerVal`, `bvfsmApproxVal`, `bvfsmAlg1OuterLoop`, `bvfsmAlg2Gradient`, `constrOptBilevelVal`, `pessBilevelVal` |
| `Papers/arxiv_2110_04974/PenalizedEnvelope.lean` | `IsRegularAuxFn`, general penalized Danskin differentiation, and finiteness lemmas | `IsRegularAuxFn`, `hasStrictFDerivAt_iInf_penalized_comp`, `regLowerVal_finite`, `bvfsmApproxVal_lt_top_of_coe` |
| `Papers/arxiv_2110_04974/Hypergradient.lean` | Optimistic and pessimistic hypergradient formulas (Propositions 1 and 3) | `hasStrictFDerivAt_regLowerVal`, `hasGradientAt_bvfsmApproxVal`, `hasStrictFDerivAt_pessBvfsmApproxVal`, `hasGradientAt_pessBvfsmApproxVal` |
| `Papers/arxiv_2110_04974/ConstrainedHypergradient.lean` | Constrained inner value and BVFSM hypergradient formulas (Proposition 2) | `hasStrictFDerivAt_constrRegLowerVal`, `hasStrictFDerivAt_constrBvfsmApproxVal`, `hasGradientAt_constrBvfsmApproxVal` |
| `Papers/arxiv_2110_04974/SequentialSchedules.lean` | Epiconvergence (Definition 2), Assumption 1, and sequential schedule properties (Lemma 1) | `Epiconverges`, `epiconverges_iff_tendstoGamma`, `BilevelAssumptions`, `IsSeqPenaltyOrModifiedBarrier`, `IsSeqBarrier` |
| `Papers/arxiv_2110_04974/ConvergenceBounds.lean` | Lower-level value and BVFSM liminf/limsup bounds (Lemmas 2–4) | `limsup_constrRegLowerVal_le`, `limsup_constrRegLowerVal_le_of_finOne`, `le_liminf_constrBvfsmApproxVal`, `limsup_constrBvfsmApproxVal_le` |
| `Papers/arxiv_2110_04974/Convergence.lean` | Global optimistic convergence (Theorem 1) and pessimistic convergence (Corollary 1) | `epiconverges_constrBvfsmApproxVal`, `isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto`, `tendstoHypoOn_pessBvfsmApproxVal`, `isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc`, `isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet` |
| `Papers/arxiv_2110_04974/Examples.lean` | Section 5.1 constrained and non-convex Euclidean benchmarks | `constrLowerSolSet_con_eq`, `isMinOn_con_opt`, `bilevelAssumptions_con`, `strictFeas_con`, `mem_lowerSolSet_ncObjf_iff`, `isMinOn_nc_opt` |
| `Papers/arxiv_2110_04974/Witnesses.lean` | Concrete Euclidean witnesses for Propositions 1–3 and Corollary 1 | `prop1_euclidean_witness`, `prop2_euclidean_witness`, `prop3_euclidean_witness`, `corollary1_euclidean_witness` |
| `Papers/arxiv_2110_04974/Errata.lean` | Compiling Euclidean counterexample for Note 1 (Lemma 2 / Theorem 1) and historical v1 benchmark check (Note 3) | `erratum_lemma2_theorem1_multiConstraint`, `erratum_sec4_pessimistic_example_optimal_solution` |
| `Papers/arxiv_2110_04974/PessimisticCounterexample.lean` | Compiling `C^∞` Euclidean counterexample for Note 2 (Corollary 1) | `erratum_corollary1_pessimistic_minimizer` |
| `PaperLib/Optimization/Bilevel/LevelBoundedness.lean` | Reusable subset local uniform level-boundedness and fiber attainment | `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn`, `Optimization.Bilevel.exists_isMin_of_isLevelBoundedLocallyUniformlyOn`, `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_add_quad` |
| `PaperLib/Optimization/Bilevel/SmoothEnvelope.lean` | Reusable Danskin strict envelope differentiability at singleton optima | `Optimization.Bilevel.hasStrictFDerivAt_iInf_of_unique`, `Optimization.Bilevel.hasStrictFDerivAt_iSup_of_unique`, `Optimization.Bilevel.hasStrictFDerivAt_iInf_comp` |
| `PaperLib/Optimization/Bilevel/SequentialConvergence.lean` | Reusable restricted epiconvergence and hypoconvergence stability theorems | `Optimization.Bilevel.indicatorExtend`, `Optimization.Bilevel.TendstoHypoOn`, `Optimization.Bilevel.isMinOn_of_subseq_tendsto_of_tendstoGamma_indicatorExtend`, `Optimization.Bilevel.isMinOn_of_subseq_tendsto_of_tendstoHypoOn_of_lsc` |

## Source Correspondence (`arXiv:2110.04974v2`)

| Paper Item | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Optimistic BLO & Value-Function Reformulation | Section 1, Eqs. (1)–(2); Section 2, Eq. (3); Section 3.1 | `lowerSolSet`, `lowerVal`, `optBilevelVal`, `optBilevelVal_eq_iInf_le_lowerVal` |
| Regularized Lower Value & BVFSM Objective | Section 3.1 | `regLowerVal`, `regLowerSolSet`, `bvfsmApproxVal`, `bvfsmApproxSolSet` |
| Penalty & Barrier Classes | Section 3.1, Definition 1 | `IsStdBarrier`, `IsStdPenalty`, `modifiedBarrier`, `penaltyOrBarrier` |
| Table 1 Auxiliary Functions | Section 3.1, Table 1 | `quadPenalty`, `polyPenalty`, `invBarrier`, `truncLogBarrier` |
| Optimistic Hypergradient Formula | Section 3.2, Proposition 1 | `hasStrictFDerivAt_regLowerVal`, `hasGradientAt_regLowerVal`, `hasStrictFDerivAt_bvfsmApproxVal`, `hasGradientAt_bvfsmApproxVal`, `gradient_bvfsmApproxVal_eq` |
| BVFSM Inner/Outer Algorithms | Section 3.2, Algorithms 1–2 | `bvfsmInnerZ`, `bvfsmInnerY`, `bvfsmHypergradApprox`, `bvfsmAlg2Gradient`, `bvfsmAlg1InnerLoop`, `bvfsmAlg1OuterLoop` |
| Constrained BLO & Hypergradient | Section 3.3, Proposition 2 | `constrLowerFeasSet`, `constrLowerSolSet`, `constrOptBilevelVal`, `constrRegLowerVal`, `constrBvfsmApproxVal`, `hasStrictFDerivAt_constrBvfsmApproxVal`, `hasGradientAt_constrBvfsmApproxVal` |
| Pessimistic BLO & Hypergradient | Section 3.4, Proposition 3 | `pessBilevelVal`, `pessBvfsmApproxVal`, `hasStrictFDerivAt_pessBvfsmApproxVal`, `hasGradientAt_pessBvfsmApproxVal` |
| Epiconvergence & Assumption 1 | Section 4.1, Definition 2 & Assumption 1 | `Epiconverges`, `epiconverges_iff_tendstoGamma`, `BilevelAssumptions` |
| Sequential Auxiliary Schedule Properties | Section 4.1, Lemma 1 | `IsSeqPenaltyOrModifiedBarrier`, `IsStdPenalty.isSeqPenaltyOrModifiedBarrier`, `IsStdBarrier.modifiedBarrier_isSeqPenaltyOrModifiedBarrier`, `IsSeqBarrier`, `IsStdBarrier.isSeqBarrier` |
| Lower-Level & BVFSM Value Bounds | Section 4.1, Lemmas 2–4 | `limsup_constrRegLowerVal_le_of_finOne`, `limsup_constrRegLowerVal_le`, `le_liminf_constrBvfsmApproxVal_of_finOne`, `le_liminf_constrBvfsmApproxVal`, `limsup_constrBvfsmApproxVal_le` |
| Global Convergence for Optimistic BLO | Section 4.1, Theorem 1 | `epiconverges_constrBvfsmApproxVal_of_finOne`, `epiconverges_constrBvfsmApproxVal`, `limsup_iInf_constrBvfsmApproxVal_le`, `isMinOn_and_tendsto_constrOptBilevelVal_of_subseq_tendsto`, `exists_subseq_tendsto_isMinOn_constrOptBilevelVal`, `epiconverges_bvfsmApproxVal` |
| Convergence for Pessimistic BLO | Section 4.1, Corollary 1 | `tendstoHypoOn_pessBvfsmApproxVal`, `limsup_iInf_pessBvfsmApproxVal_le`, `isMinOn_and_tendsto_pessBilevelVal_of_subseq_tendsto_of_lsc`, `isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet` |
| Section 5.1 Benchmarks | Section 5.1 (and Appendix B.3) | `constrLowerSolSet_con_eq`, `constrOptBilevelVal_con_eq`, `isMinOn_con_opt`, `bilevelAssumptions_con`, `strictFeas_con`, `mem_lowerSolSet_ncObjf_iff`, `optBilevelVal_nc_ge`, `isMinOn_nc_opt` |
