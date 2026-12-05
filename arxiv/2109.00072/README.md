# Quasi-Newton Methods for Minimizing a Quadratic Function Subject to Uncertainty

Formalization in Lean 4 of Shen Peng, Gianpiero Canessa, David Ek, and Anders Forsgren, *Quasi-Newton methods for minimizing a quadratic function subject to uncertainty* (`arXiv:2109.00072v2`, DOI: `10.1007/s10589-025-00661-4`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: `sqn.tex` (compiled lines 1--1569, `arXiv:2109.00072v2`).

1. **Summation subscript in expanded BFGS formula `(2.2)` (`sqn.tex` line 326)**
   - **Source text**: Prints $\sum_{i=0}^{k-1} \frac{1}{\alpha_l (g_{i+1} - g_i)^{\mathsf{T}} p_i} (g_{i+1} - g_i)(g_{i+1} - g_i)^{\mathsf{T}}$ with subscript $\alpha_l$ instead of $\alpha_i$ (compare line 315, where the $(k-1)$-st step uses $\alpha_{k-1}$).
   - **Formalization**: `Papers.arxiv_2109_00072.bfgsFullMatrix` (`BFGSQuadratic.lean`) uses $\alpha_i$ for each summand $i \in \{0, \dots, k - 1\}$, matching the recursion `(2.1)` (`bfgsFullMatrix_succ`).

2. **Nonsingularity and positive definiteness of the memoryless BFGS matrix `(2.7)` (`sqn.tex` lines 403--405)**
   - **Source text**: States that $B_k = I - \frac{1}{p_{k-1}^{\mathsf{T}} p_{k-1}} p_{k-1} p_{k-1}^{\mathsf{T}} + \rho_{k-1} (g_k - g_{k-1})(g_k - g_{k-1})^{\mathsf{T}}$ is nonsingular "as $\rho_{k-1} > 0$ and $(g_k - g_{k-1})^{\mathsf{T}} p_{k-1} \ne 0$."
   - **Formalization**: For $p_{k-1} \ne 0$ and $\rho_{k-1} > 0$, $B_k$ is symmetric positive definite (and invertible) if and only if $\langle g_k - g_{k-1}, p_{k-1} \rangle \ne 0$ (`posDef_memorylessBFGSMatrix_iff` in `LowRankMatrices.lean`). When $\langle g_k - g_{k-1}, p_{k-1} \rangle = 0$, the nonzero vector $p_{k-1}$ lies in $\ker(B_k)$ regardless of $\rho_{k-1} > 0$; `exists_finTwo_memorylessBFGS_singular_witness` (`LowRankMatrices.lean`) provides an explicit compiling counterexample in $\mathbb{R}^2$.

3. **Lower summation limit in quality measure `(3.3)` (`sqn.tex` line 627)**
   - **Source text**: Displays $r_k(p_k) = \sum_{i=1}^{k-1} ((g_{i+1} - g_i)^{\mathsf{T}} p_k)^2$ starting at $i = 1$, whereas line 624 specifies $(g_{i+1} - g_i)^{\mathsf{T}} p_k = 0$ for $i = 0, \dots, k - 1$, lines 629--630 identify $r_k(p_k) = 0$ with orthogonality to the affine span of $\{g_0, \dots, g_k\}$, and models `(D)`, `(C)`, and `(DS)` (`lines 648, 681, 779`) all sum over $i = 0, \dots, k - 1$.
   - **Formalization**: `gradDiffQuality` (`LowRankReformulation.lean`) sums over $i \in \{0, \dots, k - 1\}$ so that `gradDiffQuality_eq_zero_iff_orthog_affineSpan` holds unconditionally, while `tailGradDiffQuality` supports arbitrary starting indices $k_0$.

4. **Parameter notation $\bar{\rho}$ vs $\hat{\rho}_{k-1}$ (`sqn.tex` line 769) and shift term in `(4.8)` (`sqn.tex` line 1180)**
   - **Source text**: Line 769 writes $\rho - \bar{\rho} > -\frac{1}{(g_k - g_{k-1})^{\mathsf{T}} \hat{B}_k^{-1} (g_k - g_{k-1})}$ where lines 722, 726, 748, and 760 denote the base scalar by $\hat{\rho}_{k-1}$. In Subsection 4.1, equation `(4.8)` (line 1180) writes $\rho_{k-1} = \frac{\gamma}{1 + \gamma (\bar{g}_k - g_{k-1})^{\mathsf{T}} \bar{B}_k^{-1} (\bar{g}_k - g_{k-1})}$, omitting the $\hat{\rho}_{k-1} -$ shift from `(4.5)` (line 760: $\rho - \hat{\rho}_{k-1} = -\frac{\gamma}{1 + \gamma (\dots)}$).
   - **Formalization**: Under $B_k = \bar{B}_k + (\rho_{k-1} - \hat{\rho}_{k-1})(\bar{g}_k - g_{k-1})(\bar{g}_k - g_{k-1})^{\mathsf{T}}$, the averaged-gradient search-direction identity `(4.9)` (line 1187: $B_k p_k = -\bar{g}_k$) holds for general $\hat{\rho}_{k-1}$ with $\rho_{k-1} = \mathrm{lowRankRho}\ \bar{B}_k\ (\bar{g}_k - g_{k-1})\ \hat{\rho}_{k-1}\ \gamma$ (`toEuclideanLin_shiftedRankOneMatrix_avg_lowRankDir` in `ChanceConstrainedSAA.lean`), whereas omitting $\hat{\rho}_{k-1} -$ fails when $\hat{\rho}_{k-1} \ne 0$, as demonstrated by the compiling counterexample `exists_finTwo_csa_rho_mismatch_witness` (`ChanceConstrainedSAA.lean`).

5. **Explicit regularity hypotheses in `Remark 2` (`sqn.tex` lines 550--557)**
   - **Source text**: `Remark 2` states informally that even when $x_k$ is close to the optimal solution and $\|\tilde{g}_k\|$ is small, there still exists $0 < \bar{\alpha} < 1$ such that $\mathbb{P}\{\|\tilde{\epsilon}\| < \frac{1}{\|B_k^{-1}\tilde{g}_k\|} \tilde{g}_k^{\mathsf{T}} B_k^{-1} \tilde{g}_k\} \ge 1 - \bar{\alpha}$, so the chance-constrained problem `(3.2)` can always provide a descent direction $p_k$ with positive probability.
   - **Formalization**: To formalize this claim (`exists_delta_norm_lt_quasiNewtonNoiseBound`, `exists_alpha_prob_norm_lt_quasiNewtonNoiseBound`, and `exists_alpha_prob_isDescentDir_pos` in `NoisyDescent.lean`), three necessary hypotheses are made explicit: (i) nonzero true gradient $\bar{g}_k \ne 0$, (ii) positive noise mass in every neighborhood of $0$ ($\forall r > 0,\ 0 < \mu\{\omega \mid \|\tilde{\epsilon}(\omega)\| < r\}$), and (iii) $\beta < 1 - \bar{\alpha}$ for the positive-probability conclusion. Without positive small-ball mass near $0$, even symmetric zero-mean noise can have zero probability of satisfying the `Proposition 3.1` descent bound.

## Source & Attribution

- **Title**: *Quasi-Newton methods for minimizing a quadratic function subject to uncertainty*
- **Author(s)**: Shen Peng, Gianpiero Canessa, David Ek, Anders Forsgren
- **Copyright**: Copyright © 2021 Shen Peng, Gianpiero Canessa, David Ek, Anders Forsgren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00072 (`arXiv:2109.00072v2`); DOI: https://doi.org/10.1007/s10589-025-00661-4; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, remarks, optimization reformulations, and algorithmic properties in Sections 1--5 of `sqn.tex` (compiled lines 1--1569) under standard Lean axioms:

- **Section 1 (`QuadraticKrylov.lean`, `ConjugateGradient.lean`)**: Strictly convex quadratic objective $q(x) = \frac{1}{2} x^{\mathsf{T}} H x + c^{\mathsf{T}} x + d$, exact line search `(1.1)`, affine Krylov subspace Petrov--Galerkin characterization, Krylov-correct search directions `(1.2a)`--`(1.2b)`, finite termination in at most $n$ iterations, and the Fletcher--Reeves Conjugate Gradient recursion `(1.3)`.
- **Section 2 (`BFGSQuadratic.lean`, `LowRankMatrices.lean`)**: Full BFGS recursion `(2.1)`--`(2.3)`, $n$-step quadratic Hessian recovery $B_n = H$ `(2.4)`, the $\rho_i$-invariant stabilized quasi-Newton matrix family `(2.5)`, memoryless BFGS `(2.6)`--`(2.8)` with rank-at-most-2 perturbation and sharp positive-definiteness equivalence, symmetric CG quasi-Newton matrices `(2.9)`, and exact-arithmetic trajectory equivalence with Conjugate Gradients.
- **Section 3 (`NoisyDescent.lean`, `LowRankReformulation.lean`, `ChanceConstrainedSAA.lean`)**: Sufficient noisy descent condition (`Proposition 3.1`), stopping-criterion limitation (`Remark 1`), deterministic and chance-constrained search-direction feasibility `(3.1)`--`(3.2)`, Fréchet lower bound and probabilistic descent guarantee (`Proposition 3.2`), near-stationary positive-probability descent (`Remark 2`), gradient-difference quality measure `(3.3)` and affine-span orthogonality, deterministic model `(D)`, and chance-constrained model `(C)`.
- **Section 4 (`LowRankReformulation.lean`, `ChanceConstrainedSAA.lean`)**: Shifted rank-one parametrization `(4.1)`--`(4.2)`, Sherman–Morrison inverse `(4.3)` and $\rho \leftrightarrow \gamma$ involution `(4.4)`--`(4.5)`, simplified deterministic model `(DS)` and 1D quadratic convexity/solvability, low-rank chance-constrained model `(CS)`, Sample Average Approximation `(CSA)` with big-$M$ active-scenario reduction and empirical chance-constraint satisfaction under `uniformOn`, scenario-approach ($\beta = 0$) collapse, and averaged-gradient search-direction recovery.
- **Section 5 (`ChanceConstrainedSAA.lean`)**: Exact-linesearch descent step for the general solving algorithm (`Algorithm 1`) using the averaged noisy gradient and positive definiteness of the random test-problem Hessian $H = Q^{\mathsf{T}} Q + \epsilon \operatorname{diag}(u)$. Empirical solver benchmarks and performance profiles on synthetic and CUTEst test sets (Subsections 5.1--5.2 and Appendix A) are computational experiments rather than mathematical theorems and are outside the scope of the Lean formalization.

## Module Map

All declarations live in `namespace Papers.arxiv_2109_00072`:

- `Papers/arxiv_2109_00072.lean` — Root module re-exporting all seven formalization modules.
- `Papers/arxiv_2109_00072/QuadraticKrylov.lean` — Quadratic objective/gradient, exact line search `(1.1)`, and affine Krylov orthogonality.
- `Papers/arxiv_2109_00072/ConjugateGradient.lean` — Krylov-correct search directions `(1.2a)`--`(1.2b)`, finite termination, and Conjugate Gradients `(1.3)`.
- `Papers/arxiv_2109_00072/BFGSQuadratic.lean` — BFGS updates `(2.1)`--`(2.3)` and $n$-step Hessian recovery `(2.4)`.
- `Papers/arxiv_2109_00072/LowRankMatrices.lean` — Stabilized family `(2.5)`, memoryless BFGS `(2.6)`--`(2.8)`, symmetric CG `(2.9)`, and `Fin 2` witnesses.
- `Papers/arxiv_2109_00072/NoisyDescent.lean` — `Proposition 3.1`, `Remark 1`, `Proposition 3.2`, `Remark 2`, and `Fin 2` probability witness.
- `Papers/arxiv_2109_00072/LowRankReformulation.lean` — Quality measure `(3.3)`, Sherman–Morrison $\rho \leftrightarrow \gamma$ equivalence `(4.1)`--`(4.5)`, and deterministic model `(DS)`.
- `Papers/arxiv_2109_00072/ChanceConstrainedSAA.lean` — Chance-constrained models `(C)` and `(CS)`, Sample Average Approximation `(CSA)`, averaged-gradient recovery, and `Algorithm 1` / test-problem Hessian properties.
