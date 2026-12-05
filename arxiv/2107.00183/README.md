# Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in Blockchain

Formalization in Lean 4 of Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, and Yan-Xia Chang, *Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in Blockchain* (`arXiv:2107.00183v1`).

## Formalization Notes

The following discrepancies in the compiled LaTeX source (`LiQL-PBFT-2021-0701.tex`, `arXiv:2107.00183v1`) were identified and resolved during formalization:

1. **Level-0 State Space Set-Builder Notation (Section 3, line 347)**:
   - **Note**: Line 347 defines $\text{Level } k = \{(k, 0), (k, 1), \dots, (k, 2f)\}$ uniformly for all $k = 0, 1, 2, \dots$, which would give Level $0$ cardinality $2f + 1$. However, Figure 2, Equation `(1)` (``, where $B_1 = -\lambda$ is $1 \times 1$, $B_0$ is $1 \times (2f+1)$, and $B_2$ is $(2f+1) \times 1$), and Theorem 2 (where $\pi_0 = (\pi_{0,0})$ is $1$-dimensional) restrict Level $0$ to the single idle state $(0, 0)$ (when $K(t) = 0$ packages are present, no active consensus round is underway).
   - **Formalization**: `PBFTState` and `pbftLevel` in [`ModelAndGenerator.lean`](Papers/arxiv_2107_00183/ModelAndGenerator.lean) formalize $\text{Level } 0 = \{(0, 0)\}$ and $\text{Level } k = \{(k, 0), \dots, (k, 2f)\}$ for $k \ge 1$, matching Figure 2, Equation `(1)`, and Theorem 2.

2. **Prose Sign / Parameter Typos in Numerical Interpretation (Section 4, lines 683 & 717–721)**:
   - **Note**: In Group one (line 683) and Group two (lines 720–721), the prose states that the per-node stationary reward rate $\Upsilon$ "decreases as $f$ (or $N$) increases" (consistent with Figure 4 right, Figure 6 right, and $\Upsilon = \frac{\lambda c}{3f + 1}$), but the concluding clause of the same sentence states "this shows that a bigger number $N$ can increase the profit of each node". Additionally, lines 717–720 in Group two refer to increasing $\mu$ where the varied parameter in Group two is $\lambda$.
   - **Counterexample and formalization**: [`pbftMajorNodeRewardRate_strictAnti_f`](Papers/arxiv_2107_00183/PerformanceMeasures.lean) proves $\Upsilon(f_2) < \Upsilon(f_1)$ whenever $f_1 < f_2$ (with $\lambda > 0$, $\mu > 0$, $c > 0$, $\rho < 1$), including at the numerical parameters of Section 4 ($f_1 = 50 < f_2 = 100$).

## Source & Attribution

- **Title**: *Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in Blockchain*
- **Author(s)**: Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia Chang
- **Copyright**: Copyright © 2021 Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00183 (`arXiv:2107.00183v1`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, proofs, and performance measures in `arXiv:2107.00183v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **PBFT Queueing Model & Level-Independent QBD Generator (Sections 2 & 3)**:
   - Network size $N = 3f + 1$, quorum threshold $2f + 1$, major-node selection probability $1/N$, phase-dependent verification rates $\mu_m = (N - m)\mu$ ($0 \le m \le 2f$), and traffic intensity $\rho = \frac{\lambda}{\mu}\sum_{k=0}^{2f} \frac{1}{N - k}$.
   - **Remark 1**: Order-3 generalized Erlang (hypoexponential) distribution for heterogeneous *prepare*, *commit*, and *reply* rates $(\mu_1, \mu_2, \mu_3)$, with exact first and second raw moments and specialization to Erlang-3 when $\mu_1 = \mu_2 = \mu_3 = \mu$.
   - **Equation `(1)` & Figure 2**: QBD state space $\Omega = \{(0,0)\} \cup \bigcup_{k=1}^\infty \{(k,0), \dots, (k,2f)\}$, generator blocks $B_1, B_0, B_2, A_0, A_1, A_2$, row-sum conservativity, and full infinitesimal generator $Q$.

2. **Stability Condition, Matrix-Geometric Stationary Distribution & Neuts' Iteration (Section 3)**:
   - **Theorem 1**: Necessary and sufficient stability condition $\rho < 1$, established both via the cyclic phase generator $\mathbf{A} = A_0 + A_1 + A_2$, its stationary vector $\theta \mathbf{A} = 0$, and Neuts' mean-drift condition $\theta A_0 e < \theta A_2 e$, and via positive recurrence of the uniformized Markov kernel of $Q$.
   - **Theorem 2**: Matrix-geometric stationary probability vector $\pi_k = \pi_1 R^{k-1}$ ($k \ge 1$) with rate matrix $R$ solving $R^2 A_2 + R A_1 + A_0 = 0$ and $\mathrm{sp}(R) < 1$, boundary equations $\pi_0 B_1 + \pi_1 B_2 = 0$ and $\pi_0 B_0 + \pi_1(A_1 + R A_2) = 0$, normalization $\pi_0 + \pi_1(I - R)^{-1}e = 1$, and uniqueness.
   - **Neuts' Iterative Algorithm**: Monotone entrywise convergence $R_n \uparrow R$ for $R_0 = 0$, $R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$, and finite-step $\varepsilon$-stopping guarantee $\|R_{n+1} - R_n\|_\infty < \varepsilon$.

3. **Four Stationary Performance Measures & Parameter Regimes (Sections 3 & 4)**:
   - **(a) Mean number of transaction packages**: $E[K] = \sum_{k=1}^\infty k\pi_k e = \pi_1(I - R)^{-2}e$, together with its closed-form Pollaczek–Khinchine evaluation.
   - **(b) Mean number of verified nodes**: $E[M] = \sum_{k=1}^\infty \sum_{m=0}^{2f} m\pi_{k,m} = \pi_1(I - R)^{-1}\mathbf{\phi} = \frac{\lambda}{\mu}\sum_{m=0}^{2f} \frac{m}{N - m}$.
   - **(c) Stationary block-pegged rate**: MAP $(C, D)$ decomposition $Q = C + D$ and rate-conservation identity $\gamma = \pi_1 B_2 e + \pi_1 R(I - R)^{-1} A_2 e = \lambda$.
   - **(d) Stationary major-node reward rate**: $\Upsilon = \frac{1}{N}\gamma c = \frac{\lambda c}{3f + 1}$.
   - **Section 4 Parameter Regimes & Comparative Statics**: Uniform stability ($\rho < 1$) across both numerical regimes ($\lambda = 1, \mu > 3$ and $\mu = 9, 0 < \lambda < 3$, for all $f \in \mathbb{N}$ including $f = 50, 100, 320$) and exact strict monotonicity properties of $E[K]$, $E[M]$, and $\Upsilon$ in $(\lambda, \mu, f)$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2107_00183.ModelAndGenerator`](Papers/arxiv_2107_00183/ModelAndGenerator.lean) | Section 2 parameters, Remark 1 generalized Erlang order-3 measure and moments, Section 3 state space $\Omega$, Equation `(1)` generator blocks $B_1, B_0, B_2, A_0, A_1, A_2$, row-sum conservativity, and generator $Q$. |
| [`Papers.arxiv_2107_00183.StabilityAndStationary`](Papers/arxiv_2107_00183/StabilityAndStationary.lean) | Theorem 1 stability ($\rho < 1$), phase stationary vector $\theta$, mean-drift condition $\theta A_0 e < \theta A_2 e$, Theorem 2 matrix-geometric stationary distribution $\pi_k = \pi_1 R^{k-1}$, boundary equations, and Neuts' iteration $R_n \uparrow R$. |
| [`Papers.arxiv_2107_00183.PerformanceMeasures`](Papers/arxiv_2107_00183/PerformanceMeasures.lean) | Performance measures $E[K]$, $E[M]$, MAP $(C, D)$ decomposition $Q = C + D$, $\gamma = \lambda$, $\Upsilon = \frac{\lambda c}{3f + 1}$, and Section 4 parameter-regime stability and monotonicity theorems. |
| [`Papers.arxiv_2107_00183`](Papers/arxiv_2107_00183/) | Root module importing and re-exporting all formalization modules. |

## Source Correspondence

| Source Reference (`LiQL-PBFT-2021-0701.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, network parameters & Figure 1 | `pbftNodeCount`, `pbftQuorumCount`, `pbftMajorNodeProb`, `pbftServiceRates`, `pbftTrafficIntensity` |
| Section 2, Remark 1 (generalized Erlang order 3) | `pbftThreeStageMeasure`, `integral_id_pbftThreeStageMeasure`, `integral_sq_pbftThreeStageMeasure`, `integral_id_pbftThreeStageMeasure_const` |
| Section 3, Figure 2 & Equation `(1)` (``) | `PBFTState`, `pbftLevel`, `pbftBlockB1`, `pbftBlockB0`, `pbftBlockB2`, `pbftBlockA0`, `pbftBlockA1`, `pbftBlockA2`, `pbftGenerator`, `pbftBlockB1_add_B0_row_sum`, `pbftBlockB2_add_A1_add_A0_row_sum`, `pbftBlockA2_add_A1_add_A0_row_sum` |
| Section 3, Theorem 1 (stability iff $\rho < 1$) | `pbftPhaseGenerator`, `pbftPhaseStationary`, `pbftPhaseStationary_vecMul_phaseGenerator`, `pbftPhaseStationary_sum_one`, `pbftUpwardDrift_lt_downwardDrift_iff`, `pbft_stable_iff`, `pbft_positiveRecurrent_iff` |
| Section 3, Theorem 2 (matrix-geometric stationary vector) | `pbftRateMatrix`, `pbftRateMatrix_quadratic`, `pbftStationary`, `pbftStationaryIdleProb`, `pbftStationaryLevelVec`, `pbftStationaryLevelVec_eq_vecMul_pow`, `pbftStationary_boundary_zero`, `pbftStationary_boundary_one`, `pbftStationary_norm_eq_one`, `existsUnique_pbftStationary` |
| Section 3, Neuts' iteration $R_n \uparrow R$ | `pbftRateIter`, `pbftRateIter_zero`, `pbftRateIter_succ`, `pbftRateIter_mono`, `pbftRateIter_le_rateMatrix`, `tendsto_pbftRateIter`, `exists_linftyOpNorm_pbftRateIter_sub_lt` |
| Section 3(a), average packages $E[K]$ | `pbftMeanPackages`, `pbftMeanPackages_eq_tsum`, `pbftMeanPackages_eq_pollaczek_khinchine` |
| Section 3(b), average verified nodes $E[M]$ | `pbftPhaseWeightVec`, `pbftMeanVerifiedNodes`, `pbftMeanVerifiedNodes_eq_tsum`, `pbftMeanVerifiedNodes_eq_closed_form` |
| Section 3(c), MAP $(C, D)$ & block-pegged rate $\gamma$ | `pbftMapC`, `pbftMapD`, `pbftGenerator_eq_mapC_add_mapD`, `pbftBlockPeggedRate`, `pbftBlockPeggedRate_eq_arrival_rate` |
| Section 3(d), major-node reward rate $\Upsilon$ | `pbftMajorNodeRewardRate`, `pbftMajorNodeRewardRate_eq` |
| Section 4, Groups one & two (Figures 3–6) | `pbft_group_one_stable`, `pbft_group_two_stable`, `pbftMeanPackages_strictAntiOn_mu`, `pbftMeanVerifiedNodes_strictAntiOn_mu`, `pbftMeanVerifiedNodes_strictMonoOn_lam`, `pbftMajorNodeRewardRate_strictMonoOn_lam`, `pbftMajorNodeRewardRate_strictAnti_f` |
