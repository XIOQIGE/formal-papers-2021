# Two-Level Monotonic Multistage Recommender Systems (`arXiv:2110.06116v1`)

Lean 4 formalization of Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage
recommender systems* (`arXiv:2110.06116v1`, DOI `10.1214/21-EJS1924`).

## Source & Attribution

- **Title**: *Two-level monotonic multistage recommender systems*
- **Author(s)**: Ben Dai, Xiaotong Shen, Wei Pan
- **Copyright**: Copyright © 2021 Ben Dai, Xiaotong Shen, Wei Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06116 (`arXiv:2110.06116v1`); DOI: https://doi.org/10.1214/21-EJS1924; 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv_sub.tex` (`arXiv:2110.06116v1`), the
following source discrepancies and missing standing hypotheses were identified, proved via
counterexamples where applicable, and sharply resolved:

1. **Lemma 1 (`arXiv_sub.tex:199-223`, Appendix lines 702–739, `arXiv:2110.06116v1`)**:
   - Line 209 asserts an "iff" equivalence between the two-level monotonic property
     Eq. (3) of the centered Bayes score $\bar{f}^{t't}_{ij}$ and the monotonic
     behavior chain property Eq. (1). Under `SupportsMonotonicChain` (and positive
     stage probabilities `∀ r, 0 < μij.real (obsStagePosEvent r)` so backward conditional ratios
     avoid `0/0`), `bayesPairScore` indeed satisfies `IsTwoLevelMonotonic`
     (`isTwoLevelMonotonic_bayesPairScore`). However, the converse fails:
     `exists_twoLevelMonotonic_not_supportsMonotonicChain` constructs a probability measure on
     `PairObservation 2` with strictly positive stage probabilities whose `bayesPairScore` satisfies
     `IsTwoLevelMonotonic` while violating `SupportsMonotonicChain` with probability $1/4$.
   - Exact equality $\bar{f}^{t't}_{ij} = \bar{h}^0_{ij} - \sum_{r=t'+1}^t \bar{h}^r_{ij}$
     (Eq. (4), line 217) does not hold on `bayesPairScore` itself in general even
     under `SupportsMonotonicChain` and positive stage probabilities
     (`exists_supportsMonotonicChain_not_exact_additive_bayesPairScore`). The Appendix logarithmic
     representation (`arXiv_sub.tex:730-739`) agrees with `bayesPairScore` up to `binarySign`
     (`binarySign_additiveScore_bayesLog_eq`) once line 735's base hypothesis $\alpha > 0$ is
     strengthened to $\alpha > 1$ (since $0 < \alpha < 1$ gives $\bar{h}^0 = c\log_\alpha 2 < 0$),
     strict positivity $\bar{h}^r > 0$ is relaxed to $\bar{h}^r \ge 0$ (`bayesLogAdditiveIncrements_nonneg`),
     and stage probabilities satisfy $0 < \mathbb{P}_{ij}(Y^r_{ij}=1, \Delta_{ij}=1)$. Appendix
     line 719 also writes "nondecreasing" (and reverses monotonicity prose at lines 724–726) for
     the antitone stage probabilities proved in `measureReal_obsStagePosEvent_antitone`.
2. **Algorithm 1 subproblems (`arXiv_sub.tex:380-426`) and Lemma 3 (`arXiv_sub.tex:459-469`, `arXiv:2110.06116v1`)**:
   - Minor index notation slips appear in Eq. (13) (`arXiv_sub.tex:382`, stray
     `\sum_{h=1}^{n_l}` before `\|\mathrm{vec}(\bm{A})\|_2^2`), Eq. (16)
     (`arXiv_sub.tex:407-408`, stray `\sum_{h=1}^{n_l}`, `\bm{s}_j` for `\bm{s}_i`, and
     `\bm{b}_{l s_{il}}` with $d_1$ for `\bm{b}_{l o_{jl}}` with $d_2`), and Eq. (18)
     (`arXiv_sub.tex:424`, `\bm{q}_r` instead of `\bm{q}_{r'}` inside the inner sum). All blocks
     in `AlgorithmSubproblems.lean` and `AlgorithmItemStage.lean` implement the exact
     decompositions of Eq. (9) (`arXiv_sub.tex:315-328`) with $\lambda_1, \lambda_2,
     \lambda_3 > 0$ and coordinatewise nonnegativity on every block including $\bm{q}_r$.
   - Step 5 of Algorithm 1 terminates in finitely many iterations under any positive stopping
     tolerance (`exists_algorithm1_termination`), which need not be an exact stationary point
     (`exists_algorithm1_pos_tol_not_exact_stationary`). Exact blockwise stationarity holds at
     every cluster point of the iterate sequence (`exists_clusterPt_algorithm1Iter`,
     `isStationaryPoint_of_clusterPt_algorithm1Iter`) and whenever an iterate has zero objective
     decrement (`isStationaryPoint_of_zero_decrement`).
3. **Lemma 5 (`arXiv_sub.tex:793-803`, `808-855`, `866-872`, `arXiv:2110.06116v1`)**:
   - Inequality Eq. (27) omits the stage-pair weights, loss Lipschitz constant, and
     sample-averaging factors, and the shell entropy condition omits the full metric-entropy rate
     scaling. These exact factors are restored in `EntropyBound.lean`, `ShellEntropy.lean`, and
     `SharpRate.lean` (`SharpRateCondition`), and `RateSpecializations.lean`
     (`sharpRateCondition_of_thmRate`, `lemma_entropy_of_thmRate`) verifies that the paper's
     explicit asymptotic rate Eq. (19) discharges `SharpRateCondition` and Lemma 5 for
     sufficiently large sample size $nm$.
4. **Theorem 4 (and Eq. (19), `arXiv_sub.tex:508-521`, `746-791`, `arXiv:2110.06116v1`)**:
   - Line 512 writes $\mathbb{P}(e(\hat{\mathbf{f}}) - e(\bar{\mathbf{f}}) \ge \epsilon_{nm}^{2\alpha})$
     without the conversion constant $c_1$ from Assumption A (`arXiv_sub.tex:493`), while the
     Appendix proof at lines 752 and 787 writes $c_2 \epsilon_{nm}^{2\alpha}$ (using Assumption B's
     variance constant $c_2$ in place of $c_1$, and reversing $\ge$ to $\le$ at line 787). The
     Lean bounds (`theorem1_generalization_bound`, `theorem1_generalization_bound_explicit`, and
     for $\alpha > 0$ `theorem1_generalization_bound_le`,
     `theorem1_generalization_bound_le_explicit`, as well as `theorem1_of_thmRate`) use the exact
     Assumption A threshold $c_1 (\epsilon_{nm}^2)^\alpha$ with uniform constants $c_3 = 6$ and
     $c_4 = \mathrm{theorem1DecayRate}(B, w, \mu_{\mathrm{var}}, c_2) > 0$.
   - Line 514 and Appendix line 760 state $J_\lambda(\bar{\mathbf{f}}) \sim \epsilon_{nm}^2 / 2$,
     whereas the $v = 0$ dyadic peeling lower bound $2^{u-1} \epsilon_{nm}^2 - \lambda \bar{J}
     \ge 2^{u-2} \epsilon_{nm}^2$ holds under the hypothesis $\lambda \bar{J} \le \epsilon_{nm}^2 / 4$.

## Modules & Source Correspondence

### `Papers/arxiv_2110_06116/`
- `Defs.lean`: Core covariates, observations, monotonic chains (Eq. (1)),
  misclassification error (Eq. (2)), two-level monotonicity (Eq. (3)),
  additive scores (Eqs. (4)–(5)), and multistage surrogate loss
  (Eq. (7)).
- `LatentModel.lean`: Nonnegative additive latent factor parameterization
  (Eq. (8)), regularized empirical objective (Eq. (9)), Euclidean
  parameter vectorization (`paramEuclideanEquiv`), and zero-padding (`embedRank`).
- `BayesConsistency.lean`: Lemma 1, reduced misclassification risk
  (Eq. (6)), Lemma 2 (Fisher consistency for hinge and $\psi$
  losses), and Section 2.3 / Table 1 comparisons (Eqs. (11)–(12)).
- `AlgorithmSubproblems.lean`, `AlgorithmItemStage.lean`, `AlgorithmBlocks.lean`,
  `AlgorithmConvergence.lean`: Slack-variable hinge-loss reformulation, blockwise strong convexity
  of Algorithm 1 subproblems (Eqs. (13)–(18)), cyclic block coordinate descent mapping, coercivity,
  cluster-point stationarity, finite-tolerance termination, and Lemma 3.
- `EntropyBound.lean`, `ShellEntropy.lean`, `SharpRate.lean`: Truncated surrogate loss $L_B$,
  Assumptions A and B, empirical $L^2$ latent-factor bounds (Eq. (27) and the Appendix $I_1$/$I_2$
  decomposition), dyadic excess-complexity shells, Lemma 5, and global
  minimizer existence (`exists_globalMinimizer_empiricalRegLoss`).
- `GeneralizationRate.lean`: Theorem 4 exponential concentration bounds with
  uniform constants (`theorem1_generalization_bound`, `theorem1_generalization_bound_le`,
  `theorem1_generalization_bound_explicit`, `theorem1_generalization_bound_le_explicit`).
- `RateSpecializations.lean`: Rate formula verification (Eq. (19),
  `sharpRateCondition_of_thmRate`, `lemma_entropy_of_thmRate`, `theorem1_of_thmRate`), minimax
  specialization at $\alpha = \mu_{\mathrm{var}} = 1$ (`theorem1_minimax_rate`,
  `theorem1_minimax_rate_explicit`), and unconditional non-degenerate joint witness
  (`theorem1_nonvacuity_witness`).

### Reusable `PaperLib/` Modules
- `PaperLib/Statistics/Classification/MarginLoss.lean`: Binary conditional risk, Fisher
  consistency, truncated margin loss, hinge loss, and $\psi$-loss.
- `PaperLib/Optimization/FirstOrder/CyclicBlockDescent.lean`: Cyclic block coordinate descent
  and cluster-point blockwise stationarity.
- `PaperLib/Probability/EmpiricalProcess/PointwiseSeparableBousquet.lean`: Non-i.i.d. Bousquet
  concentration inequality for pointwise separable empirical processes.
- `PaperLib/Probability/EmpiricalProcess/LocalRademacher.lean`: Local Rademacher complexity
  entropy integral bound for Lipschitz-indexed bounded classes.
