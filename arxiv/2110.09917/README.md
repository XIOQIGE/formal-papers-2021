# Planning for Package Deliveries in Risky Environments Over Multiple Epochs (`arXiv:2110.09917v1`)

Lean 4 formalization of the compiled theorems, algorithms, and Markov decision process isomorphism
in *Planning for Package Deliveries in Risky Environments Over Multiple Epochs* by Blake Wilson,
Jeffrey Hudack, and Shreyas Sundaram (`arXiv:2110.09917v1`).

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing the compiled text of
Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram, *Planning for Package Deliveries in Risky
Environments Over Multiple Epochs* (`arXiv:2110.09917v1`, 2021-10-19). Every entry cites the
compiled LaTeX location, exhibits a Lean counterexample satisfying all standing assumptions of the
paper, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Lemma 4 (`lem:IHRSPD_finite_expected_reward`, `variants.tex` lines 121–140)

- **Source statement (`arXiv:2110.09917v1`)**: Claims unconditionally that *"Every instance of
  IHRSPD has a finite expected reward."*
- **Note**: Section II (`1_package_delivery_formulation.tex` line 3) defines each package
  reward $r_i \in \mathbb{R}_+$ ($r_i > 0$) and each single-leg survival probability
  $\rho_i \in [0, 1]$, allowing $\rho_i = 1$. The proof of Lemma 4 on line 134 of `variants.tex`
  assumes that the maximum epoch survival probability $\rho'$ satisfies $\rho' < 1$, omitting the
  risk-free boundary case $\rho_i = 1$. When any package satisfies $\rho_i = 1$, repeating that
  singleton plan every epoch keeps $P(\alpha_h = 1) = 1$ forever and yields constant positive epoch
  expected reward $r_i > 0$, so the infinite-horizon expected reward series diverges to $+\infty$.
- **Lean counterexample**: `ProbabilityTheory.PackageDelivery.ihrExpectedReward_not_summable_of_survProb_one`
  in [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean), constructed on `Fin 1`
  with $r_0 = 1$, $\rho_0 = 1$, $\theta = 0$, and stationary singleton plan `fun _ ↦ singletonEpochPlan 0`.
- **Amended formalization**: `ProbabilityTheory.PackageDelivery.ihrExpectedReward_summable` and
  `ProbabilityTheory.PackageDelivery.ihrExpectedReward_le_bound` in
  [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean), adding the strict riskiness
  hypothesis `P.IsStrictlyRisky` ($\forall i,\, \rho_i < 1$). Downstream Lemma 5
  (`mihrspd_optimal_stationary_policy`) and Corollary 4 (`exists_stationary_optimal_ihrPlan`) inherit
  this condition for uniform stage-reward summability.

---

### 2. Theorem 1 (`thm:stationary_policy`, `variants.tex` lines 213–222)

- **Source statement (`arXiv:2110.09917v1`)**: Citing Cavazos-Cadena, Feinberg, and
  Montes-De-Oca (*Mathematics of Operations Research* 25(4), 2000, pp. 657–666) after Definition 3
  (which allows a denumerable state space $S$ at most bijective to $\mathbb{N}$), states that any
  MDP with continuous transition probabilities $a \mapsto p_{xy}(a)$, upper semicontinuous rewards
  $a \mapsto R(x, a) \in [-\infty, \infty)$, and continuous number of positive recurrent classes
  $\mathbf{N}^\tau$ admits an optimal stationary policy maximizing the expected total reward.
- **Note**: Theorem 1 omits both a **finite state space** requirement and a **stage-reward
  summability** requirement. (Indeed, the cited paper by Cavazos-Cadena et al. establishes its
  existence theorem for finite state spaces and itself provides a counterexample showing failure on
  denumerable state spaces.) Even when all total rewards are summable and uniformly bounded
  strictly below $1$, a denumerable-state unichain MDP with compact metric action space `Bool`,
  continuous transition probabilities and rewards, and constant $\mathbf{N}^\tau \equiv 1$ can
  have no optimal stationary policy.
- **Lean counterexample**:
  `ProbabilityTheory.PackageDelivery.exists_countable_unichain_no_optimal_stationary_policy` in
  [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean), on denumerable state space
  `Option ℕ` and compact discrete action space `Bool`, where `none` is absorbing (`N^τ ≡ 1` and
  every `some n` has return probability $0$ at all $t \ge 1$ under all policies), stopping from
  `some n` earns $1 - 2^{-(n+1)}$, and stationary policies achieve $1 - 2^{-(m+1)} \to 1$ while
  every policy has total reward strictly less than $1$.
- **Downstream formalization substitute**:
  `ProbabilityTheory.PackageDelivery.finite_action_stationary_optimal_totalReward` in
  [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean), proved on finite state and
  nonempty finite uniform action spaces (`[Fintype S] [Fintype A] [Nonempty A]`) under uniform
  stage-reward summability via Blackwell optimality from
  [`TotalRewardMdp.lean`](Papers/arxiv_2110_09917/TotalRewardMdp.lean). While the general
  compact-metric, state-dependent $A(x) \subset A$, $[-\infty, \infty)$ upper-semicontinuous
  reward, and $\mathbf{N}^\tau$-continuity generality of Cavazos-Cadena et al. (2000) is outside the
  scope of this formalization, `MIHRSPDState ι` and action space `Finset ι` are both finite and
  nonempty, so this finite-action Blackwell substitute suffices directly for Lemma 5 and Corollary 4.

---

### 3. Corollary 5 (`cor:optimal_IHRSPD`, `variants.tex` lines 284–289)

- **Source statement (`arXiv:2110.09917v1`)**: Claims unconditionally that the optimal stationary
  package delivery plan solving `IHRSPD` is $\mathcal{C}_h = \{W_{\max}\}$ for every epoch $h$,
  where $W_{\max}$ maximizes the single-package reward-to-risk ratio $\gamma_i$.
- **Note**: Lemma 7 (`lem:optimal_package_delivery_horizon`) shows that $[W_{\max}]$ maximizes
  the epoch risk ratio $\epsilon(C) = E(C \mid \alpha = 1) / (1 - \bar{\rho}(C))$ over all
  **nonempty** epoch plans, where $\epsilon([W_{\max}]) = \gamma_{\max} - \theta$. When
  $\gamma_{\max} < \theta$, this value is strictly negative, whereas the empty stationary plan
  (delivering no packages in each epoch) achieves expected total reward $0 > \gamma_{\max} - \theta$.
- **Lean counterexample**:
  `ProbabilityTheory.PackageDelivery.not_optimal_singleton_of_maxR2R_lt_failureCost` in
  [`InfiniteHorizonOptimal.lean`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean), constructed on `Fin 1` with
  $r_0 = 1$, $\rho_0 = 1/2$, and $\theta = 2$ ($\gamma_{\max} = 2/3 < 2$), where repeating `[0]`
  yields $-4/3 < 0$ (and complemented on `Fin 3` by `finThree_idle_ihr_optimal`).
- **Amended formalization**: `ProbabilityTheory.PackageDelivery.solveIHRSPD`,
  `ProbabilityTheory.PackageDelivery.ihrExpectedReward_solveIHRSPD`, and
  `ProbabilityTheory.PackageDelivery.solveIHRSPD_optimal` in
  [`InfiniteHorizonOptimal.lean`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean), selecting `singletonEpochPlan
  (maxR2RPackage P)` when $\gamma_{\max} > \theta$ and `emptyEpochPlan ι` when
  $\gamma_{\max} \le \theta$, and proving global optimality with value $\max(0, \gamma_{\max} -
  \theta)$ across all (possibly non-stationary) infinite-horizon plans.

---

### Proof-Step Note on Lemma 5 (`lem:MIHRSPD_optimal_stationary_policy`, `variants.tex` lines 163–179 and 224–231)

- In Definition 5 (`variants.tex` lines 163–179), $x_d \in S$ is treated as an absorbing failure
  state (`variants.tex` line 230), tacitly setting $p_{x_d, x_d}(\mathbf{a}) = 1$ (formalized as
  `mihrspdKernel_dead` and `mihrspd_historyPMF_dead` in
  [`MarkovIsomorphism.lean`](Papers/arxiv_2110_09917/MarkovIsomorphism.lean)).
- In the proof of Lemma 5 (`variants.tex` lines 224 and 230), the source writes that
  $\mathbf{N}^\tau = 1$ for every stationary policy $\tau$. However, under the stationary policy
  $\mathbf{a} = \mathbf{0}$ (and likewise under any nonempty $\mathbf{a}$ selecting only packages
  with $\rho_i = 1$), the chain stays forever inside $\{x_s, x_{1,\mathbf{a}}\}$ when started at
  $x_s$ and inside $\{x_d\}$ when started at $x_d$, giving two positive recurrent classes
  ($\mathbf{N}^\tau = 2$ rather than $1$). Lemma 5's conclusion remains valid under
  `P.IsStrictlyRisky`, and Lean's proof (`mihrspd_optimal_stationary_policy`) establishes it via
  finite-action Blackwell optimality without appealing to $\mathbf{N}^\tau$.

## Source & Attribution

- **Title**: Planning for Package Deliveries in Risky Environments Over Multiple Epochs
- **Authors / Creators**: Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram
- **Copyright Notice**: Copyright © 2021 Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2110.09917](https://arxiv.org/abs/2110.09917)
  (`arXiv:2110.09917v1`, 2021-10-19)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work is provided as-is
  without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and the accompanying `README.md`
  are an AI-generated adapted work derived from the source preprint, including explicit hypotheses
  and repaired theorem statements documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original authors nor arXiv endorse this adapted work.

## Formalization Scope

- **Compiled TeX scope**: Formalizes the single-agent RSPD and IHRSPD theory (Problems 1–2,
  Definitions 1–2 and 4–8, Lemmas 1–7, Corollaries 1–5, Algorithm 1, and `MIHRSPD`
  continuity/isomorphism) in the compiled LaTeX source reachable from
  `main.tex` prior to `\end{document}` (`0_introduction.tex`,
  `1_package_delivery_formulation.tex`, `2_single_agent_optimal_walks.tex`, `variants.tex`).
  Commented-out and un-`\input`ed multi-agent draft files are excluded.
- **MDP scope boundary (Definition 3 & cited external Theorem 1)**: Definition 3 (`variants.tex`
  lines 143–145) defines MDPs with a metric action space $A$, compact state-dependent action subsets
  $A(x) \subset A$, extended-real rewards $R \in [-\infty, \infty)$, and positive-recurrent-class
  count $\mathbf{N}^\tau$; cited external Theorem 1 (`\cite{10.2307/3690506}`) states stationary
  optimality in that setting. Our formalization models trajectory total rewards over uniform action
  types `A : Type*` (specializing Definition 4 with stage indexing from `t = 0`), disproves the
  paper's unguarded denumerable-state statement of Theorem 1 on `Option ℕ × Bool`, and proves
  **finite-state, finite-action Blackwell deterministic stationary optimality**
  (`finite_action_stationary_optimal_totalReward`) in place of the unformalized compact-metric
  state-dependent $A(x)$ and $\mathbf{N}^\tau$-continuity generality. Because `MIHRSPDState ι` and
  `Finset ι` are finite and nonempty, this suffices completely without loss for Lemma 5 and
  Corollary 4.
- **Model & runtime remarks**: Formulated over `noncomputable ℝ`. The solvers `solveRSPD`,
  `solveHetRSPD`, and `solveIHRSPD` establish exact feasibility, ordering, threshold structure, and
  global optimality; the paper's asymptotic time-complexity bounds ($O(n \log n)$ / $O(K n \log n)$
  for Algorithm 1, $Kn + O(n \log n)$ for Corollary 3, and $O(n)$ for `IHRSPD`) are informal
  remarks and are not formalized.
- **Axioms**: Verified in **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound` only), with zero `sorry`s and no custom axioms.
- **Formalization notes**: Three statement discrepancies in `arXiv:2110.09917v1` (Lemma 4 at $\rho_i = 1$,
  Theorem 1 on denumerable state spaces without summability, and Corollary 5 when $\gamma_{\max} <
  \theta$) are disproved by compiling Lean counterexamples in `## Formalization Notes`, alongside a
  proof-step note on Lemma 5's $\mathbf{N}^\tau = 1$ remark.

## Module Structure

| Module | Paper section | Key formalizations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2110_09917.ProblemFormulation`](Papers/arxiv_2110_09917/ProblemFormulation.lean) | Section II (`1_package_delivery_formulation.tex`) | `PackageDeliveryProblem`, `EpochPlan`, `epochExecPMF`, `planExecPMF`, `totalExpectedReward`, `inductiveExpectedReward`, `remainingBellmanValue`, `epochBellmanValue` |
| [`Papers.arxiv_2110_09917.FiniteHorizonOptimal`](Papers/arxiv_2110_09917/FiniteHorizonOptimal.lean) | Section III & Subsection III-A (`2_single_agent_optimal_walks.tex`, `variants.tex`) | `rewardToRiskRatio` (`WithTop ℝ`), `ordering_of_cycles` (Lemma 1), threshold lemmas (Lemmas 2–3, Corollary 1), subset monotonicity (Corollary 2), `solveRSPD` (Algorithm 1), `solveHetRSPD` (Corollary 3) |
| [`Papers.arxiv_2110_09917.TotalRewardMdp`](Papers/arxiv_2110_09917/TotalRewardMdp.lean) | Subsection III-B (`variants.tex` lines 143–157, 211–222) | `historyPMF`, `stageExpectedReward`, `discountedTotalReward`, `totalReward`, `discountedTotalReward_le_optValue`, `exists_detStationary_optimal_totalReward` (finite-action Blackwell optimality) |
| [`Papers.arxiv_2110_09917.InfiniteHorizonFormulation`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean) | Subsection III-B (`variants.tex` lines 104–157, 211–222) | `ihrReachProb`, `ihrExpectedReward`, Lemma 4 counterexample & repair, `countableTotalReward`, countable unichain counterexample & finite-action Blackwell substitute `finite_action_stationary_optimal_totalReward` |
| [`Papers.arxiv_2110_09917.MarkovIsomorphism`](Papers/arxiv_2110_09917/MarkovIsomorphism.lean) | Subsection III-B (`variants.tex` lines 158–210, 223–239) | `MIHRSPDState`, `mihrspdKernel`, `mihrspdReward`, uniform stage-reward summability, exact total-reward correspondence, Lemma 5, dead absorption, Corollary 4 |
| [`Papers.arxiv_2110_09917.InfiniteHorizonOptimal`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean) | Subsection III-B (`variants.tex` lines 240–289) | `epochRiskRatio` (Definition 8), Lemma 6, `maxR2RPackage` & Lemma 7, Corollary 5 counterexample & threshold-gated solver `solveIHRSPD`, `Fin 3` benchmark checks |
| [`Papers.arxiv_2110_09917`](Papers/arxiv_2110_09917/) | Full compiled paper | Umbrella re-exporting all six modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2110_09917'
```
