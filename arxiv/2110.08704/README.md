# A Q-Learning-based Approach for Distributed Beam Scheduling in mmWave Networks (`arXiv:2110.08704v1`)

Lean 4 formalization of the mathematical models, probability and quantization properties,
game-theoretic best-response analysis, tabular Q-learning operators and convergence guarantees, and
stochastic Lyapunov optimization decomposition from **Xiang Zhang, Shamik Sarkar, Arupjyoti Bhuyan,
Sneha Kumar Kasera, and Mingyue Ji**, *"A Q-Learning-based Approach for Distributed Beam Scheduling
in mmWave Networks"*, `arXiv:2110.08704v1`.

## Formalization Notes

- **Percentile-based interference quantization (Section III-C)**: The source text introduces $I_q$
  percentiles $\{I_1, \dots, I_{I_q}\}$ and writes the quantized bins as $(I_j, I_{j+1}]$ for
  $j \in \{1, \dots, I_q - 1\}$ (which gives $I_q - 1$ intervals rather than $I_q$), without
  explicitly stating an atomlessness hypothesis on the interference distribution $\mathcal{D}_{j_i, i}$.
  In `Papers/arxiv_2110_08704/QLearning.lean`, the formalization uses $I_q + 1$ threshold endpoints
  indexed by `Fin (I_q + 1)` (`percentileThreshold`) to define $I_q$ quantization bins
  (`quantizeInterference`) and assumes an atomless probability measure
  (`[MeasureTheory.NullSingletonClass μ]`), proving exact equiprobability $1 / I_q$ in
  `measureReal_preimage_quantizeInterference_eq_inv`.
- **Lyapunov Sub-problem 2 constant-offset equivalence (Section V-A, Eq. (14a))**: In Eq. (14a),
  the average-power term $-T_f p_i^{\mathrm{avg}}$ appears inside the inner sum over associated UEs
  $\sum_{j \in \mathcal{K}_i}$, whereas the quadratic Lyapunov drift upper bound includes
  $-T_f p_i^{\mathrm{avg}} Z_i(k)$ once per base station $i$. The two objectives differ only by the
  decision-independent constant $\sum_{i \in \mathcal{M}} (|\mathcal{K}_i| - 1) T_f p_i^{\mathrm{avg}} Z_i(k)$.
  In `Papers/arxiv_2110_08704/LyapunovOptimization.lean`, both forms are formalized and proved to
  agree up to this constant offset (`subproblem2Obj_eq_drift_sub_const`), giving exact minimizer
  equivalence (`isMinOn_subproblem2Obj_iff`).
- **Q-learning convergence scope (Section III-A)**: Section III-A cites Watkins' classical
  almost-sure convergence of asynchronous stochastic tabular Q-learning under Robbins–Monro step
  sizes. The formalization in `Papers/arxiv_2110_08704/QLearning.lean` models the single-entry
  update (Eq. (6)) directly as `qLearningUpdate` and proves convergence to the unique optimal
  Q-table (`optimalQTable`) for deterministic synchronous expected Q-iteration (`syncQIter`,
  `tendsto_syncQIter_optimalQTable`) under Robbins–Monro step sizes with $l_r(t) \le 1$, together
  with greedy policy optimality (`policyValue_greedyAction_optimalQTable_eq_optValue`).
- **Representative coordinates for the 4-BS/12-UE benchmark (Section IV-A, Fig. 4)**: Because
  Fig. 4 illustrates the 4-BS, 12-UE layout on $[0, 100]^2\,\mathrm{m}^2$ graphically without
  tabulating explicit coordinates, `ExperimentNetwork` in
  `Papers/arxiv_2110_08704/LyapunovOptimization.lean` instantiates representative planar coordinates
  in $[0, 100]^2$ consistent with Fig. 4 and Table I for the benchmark verification
  (`expNetwork_joint_lyapunov_benchmark`).

## Source & Attribution

- **Title**: *A Q-Learning-based Approach for Distributed Beam Scheduling in mmWave Networks*
- **Author(s)**: Xiang Zhang, Shamik Sarkar, Arupjyoti Bhuyan, Sneha Kumar Kasera, Mingyue Ji
- **Copyright**: Copyright © 2021 Xiang Zhang, Shamik Sarkar, Arupjyoti Bhuyan, Sneha Kumar Kasera, Mingyue Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08704 (`arXiv:2110.08704v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized declarations are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorem
assumptions.

- **Formalized mathematical content (Sections II, III, IV-A, IV-B, and V-A)**:
  - **Cellular system, antenna pattern, SINR, Nakagami-$m$ fading, and payoff model (Section II)**:
    base-station-to-user association partition $\mathcal{K} = \bigsqcup_{i \in \mathcal{M}}
    \mathcal{K}_i$, single-UE per-block scheduling and peak transmit-power reduction, frame/block/slot
    timing $T_f = N_f N_b T_s$ and $T_b = N_b T_s$, keyhole directional antenna gain $G(\theta)$,
    angular radiation conservation $\int_{-180^\circ}^{180^\circ} G(\theta)\,d\theta =
    \Theta G^{\max} + (360^\circ - \Theta) G^{\min}$, main-to-side-lobe gain ratio
    $\mathrm{MSR} = 10 \log_{10}(G^{\max}/G^{\min})$, downlink SINR and equivalent channel gain
    $g_{j, i_j}$, Nakagami-$m$ density normalization and exact moment identities
    $\mathbb{E}[h^2] = \Omega$, $\mathrm{Var}(h^2) = \Omega^2 / \mu$, and
    $\mathbb{E}[h^2]^2 / \mathrm{Var}(h^2) = \mu$, instantaneous per-BS and network sum payoffs,
    finite-horizon average payoffs, and unique boundary maximizers at $\alpha_i = 0$ and
    $\beta_i = 0$.
  - **Distributed Q-learning power allocation and complexity (Section III)**:
    uniform transmit-power quantization $\mathcal{P}_q$ and $O(1 / (P_q - 1))$ Lipschitz payoff
    discretization error bounds, quantile/percentile-based interference quantization over atomless
    probability distributions with exact state visit probability $1 / I_q$, slot-reward scaling
    $r_i^{(t)} = T_s R_i(\bm{p}^{(t)})$ and $\gamma \to 1^-$ Abelian Cesàro return consistency,
    optimistic all-ones Q-table initialization, $\epsilon$-greedy action distributions (`PMF`),
    tabular Q-learning block updates (Algorithm 1), stationary finite-MDP Q-Bellman contraction,
    Robbins–Monro synchronous Q-iteration convergence to the optimal Q-table, and per-BS storage
    $K P_q I_q / M$ and per-slot execution $\mathcal{O}(\max\{P_q, I_q\})$ complexity bounds
    (Remarks 1–2).
  - **3D cellular experiment geometry and game-theoretic baseline analysis (Sections IV-A & IV-B)**:
    three-dimensional Euclidean site-to-UE distance $d_{j,i} = \sqrt{l^2 + \bar{d}_{j,i}^2}$,
    calibrated receiver thermal noise in dBm and Watts, Euclidean interval projection $[x]_a^b$,
    strict concavity of unilateral BS payoff slices and unique constrained optimality of the
    water-filling best-response update, fixed-point equivalence with pure Nash equilibria, Banach
    contraction convergence of parallel GT updates under weak inter-cell interference, greedy
    full-power dominance at zero or small power penalty, and strict social-payoff suboptimality of
    the unique continuous GT Nash equilibrium relative to quantized $\{0, p^{\max}\}$ discrete
    allocations under overlapping beams above the golden-ratio SNR threshold $(1 + \sqrt{5}) / 2$.
  - **Lyapunov stochastic optimization and 4-BS/12-UE benchmark (Section V-A & Section IV-A)**:
    throughput and power virtual queues $H_{j,i}(k)$ and $Z_i(k)$, mean-rate stability implying
    asymptotic satisfaction of the average power constraint and concave Jensen utility dominance,
    quadratic Lyapunov drift-plus-penalty decomposition into Sub-problems 1 and 2, constant-offset
    argmin equivalence of Sub-problem 2, exact reduction of block Sub-problem 2 under full-block
    transmission to slot rewards with automatic virtual-queue weights $\alpha_i = H_{j_i,i}(k) N_b$
    and $\beta_i = Z_i(k) N_b$, Neely $O(1/V)$ utility optimality gap bound, closed-form concave
    maximizer of Sub-problem 1 for the $\alpha$-fair utility $U(x) = x^{3/5}$, and joint
    instantiation on the concrete 4-BS, 12-UE cellular network on $[0, 100]^2\,\mathrm{m}^2$.
- **Empirical simulations and qualitative remarks outside formal scope**:
  The Monte Carlo random-trial reward curves in Section IV-C (Figs. 6–7), the empirical 50-frame
  utility curves and sample queue-value table in Section V-A (Fig. 8, Table II), and the qualitative
  5G uplink feedback / mobility discussion in Section V-B are numerical simulations and engineering
  commentary rather than deductive mathematical theorems.

## Module Overview & Section Mapping

| Paper section (`DySPAN2021_v2.tex`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Sections II-A, II-B, IV-A | `Papers/arxiv_2110_08704/Defs.lean` | `associatedUEs`, `IsBlockSchedule`, `blockDuration`, `frameDuration`, `keyholeGain`, `setIntegral_keyholeGain_Icc`, `msrDB`, `ueSINR`, `equivChannelGain`, `nakagami_shape_eq_sq_secondMoment_div_variance_sq`, `bsPayoff`, `networkPayoff`, `isUniqueMaxOn_bsPayoff_zero_of_alpha_eq_zero`, `isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero`, `dist_bsPos3D_uePos3D`, `thermalNoiseDBm` |
| Sections III-A, III-C, Algorithm 1, Remarks 1–2 | `Papers/arxiv_2110_08704/QLearning.lean` | `quantizedPower`, `exists_quantizedPower_bsPayoff_abs_sub_le`, `percentileThreshold`, `measureReal_Ioc_percentileThreshold_eq_inv`, `quantizeInterference`, `measureReal_preimage_quantizeInterference_eq_inv`, `slotReward`, `tendsto_one_sub_mul_discountedReturn_nhdsLT_one`, `epsGreedyPMF`, `qLearningUpdate`, `runBlockQLearning`, `contractingWith_qBellmanOp`, `optimalQTable`, `tendsto_syncQIter_optimalQTable`, `bsStorageEntries_eq_div`, `slotExecOps_le_three_mul_max` |
| Sections III-B, IV-B | `Papers/arxiv_2110_08704/GameBaseline.lean` | `euclidProj`, `gtBestResponsePower`, `gtParallelStep`, `strictConcaveOn_bsPayoff_slice`, `isUniqueMaxOn_gtBestResponsePower`, `isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq`, `existsUnique_nashEquilibrium_and_tendsto_gtParallelStep`, `unique_nashEquilibrium_and_suboptimal_iff_of_beta_eq_zero_colocated`, `unique_nashEquilibrium_and_suboptimal_of_small_beta_overlapping` |
| Section V-A & Section IV-A benchmark | `Papers/arxiv_2110_08704/LyapunovOptimization.lean` | `throughputQueueSeq`, `powerQueueSeq`, `sum_avgPower_le_of_meanRateStable_powerQueue`, `avgUtility_le_utility_avgThroughput`, `lyapunov_drift_plus_penalty_le`, `subproblem2Obj_eq_drift_sub_const`, `neely_avg_utility_ge_sub_div_V`, `lyapunovAlphaWeight`, `lyapunovBetaWeight`, `blockSubproblem2Obj_eq_slotReward`, `paperAlphaFairUtility`, `isUniqueMaxOn_subproblem1OptGamma`, `exists_quantizedPower_gt_nashEquilibrium_overlapping`, `expNetwork_joint_lyapunov_benchmark` |
