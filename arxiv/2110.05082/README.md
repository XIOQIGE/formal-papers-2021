# Computational aspects of finding a solution asymptotics for a singularly perturbed system of differential equations (`arXiv:2110.05082v1`)

Lean 4 formalization of the mathematical definitions, asymptotic matching identities, parabolicity properties, rank theorems, and two-equation spectral calculations in V. A. Krasikov and A. V. Nesterov, *Computational aspects of finding a solution asymptotics for a singularly perturbed system of differential equations* (`arXiv:2110.05082v1`).

## Formalization Notes

The following three statement discrepancies were identified while formalizing V. A. Krasikov and A. V. Nesterov, *Computational aspects of finding a solution asymptotics for a singularly perturbed system of differential equations* (`arXiv:2110.05082v1`, `210111_CMMF_LLNCS_eng_preprint.tex`). Each item is documented with a compiling counterexample on genuine matrix carriers and a sharp amended theorem.

### 1. Two-Equation Dispersion Prefactor $P$ (Section 3, lines 176–179)

- **Source location**: `210111_CMMF_LLNCS_eng_preprint.tex`, Section 3, lines 176–179 (``–``).
- **Note**: For $A = \begin{pmatrix} -a & b \\ k a & -k b \end{pmatrix}$ with $a, b, k > 0$, the right nullvector $h_1 = (b, a)^{\mathsf{T}}$ and biorthogonal left nullvector $h_1^* = \bigl(\frac{k}{a + b k}, \frac{1}{a + b k}\bigr)^{\mathsf{T}}$ satisfying $(h_1, h_1^*) = 1$ (equation ``) yield drift velocities $v_i = \frac{b k d_{i1} + a d_{i2}}{a + b k}$ and shifted vectors $\Psi_i h_1 = \frac{a b \Delta_i}{a + b k} \begin{pmatrix} 1 \\ -k \end{pmatrix}$, where $\Delta_i = d_{i1} - d_{i2}$. Evaluating the dispersion formulas ``–`` with any hyperplane pseudo-inverse $G$ of $A$ gives
  $$M_{ij} = -\frac{a b k}{(a + b k)^3} \Delta_i \Delta_j,$$
  whereas line 176 defines $P = a b (a + b k)^{-2}$ and writes $M_1 = -P \Delta_x^2$, $M_2 = -P \Delta_x \Delta_y$, $M_3 = -P \Delta_y^2$. The two prefactors agree if and only if $a + b k = k$ (`twoEqScaleFactor_eq_printed_iff`).
- **Counterexample and formalization**: `Papers.arxiv_2110_05082.errata_twoEq_scaleFactor_discrepancy` (`TwoEqDispersion.lean`) evaluates both formulas at $a = b = k = 1$, $V_1 = (1, 0)$, $V_2 = (0, 0)$, obtaining exact entry $-1/8$ versus printed entry $-1/4$. Both the exact dispersion matrix (`twoEqDispersionMatrix`) and the printed rescaled matrix (`printedTwoEqDispersionMatrix`) are formalized with full spectral and rank theorems (`twoEq_dispersion_entry_eq`, `twoEqDispersionMatrix_spectrum_and_rank`, `printedTwoEqDispersionMatrix_spectrum_and_rank`).

### 2. Omitted Distinct-Velocity Condition $V_1 \neq V_2$ in the $K = 2$ Example (Section 3, lines 160–192)

- **Source location**: `210111_CMMF_LLNCS_eng_preprint.tex`, Section 3, lines 160–192 (``).
- **Note**: For $K = 3$ (line 197), the paper explicitly requires $V_1 \neq V_2$ (i.e., $(\Delta_x, \Delta_y, \Delta_z) \neq 0$), whereas for $K = 2$ (lines 160–192) it assumes only $a, b, k > 0$ while concluding $\Lambda_2 = -P(\Delta_x^2 + \Delta_y^2) < 0$ and $\mathrm{rank}(M) = 1$. When $(d_{x1}, d_{y1}) = (d_{x2}, d_{y2})$, the dispersion matrix vanishes identically so $\Lambda_2 = 0$ and $\mathrm{rank}(M) = 0$.
- **Counterexample and formalization**: `Papers.arxiv_2110_05082.errata_twoEq_fin_two_equalVelocities` (`TwoEqDispersion.lean`) proves at $a = b = k = 1$ and $V_1 = V_2 = (1, 1)$ that $\Lambda_2 = 0$ and $\mathrm{rank}(M) = 0$. Adding $V_1 \neq V_2$ restores $\Lambda_2 < 0$ and $\mathrm{rank}(M) = 1$ (`twoEqDispersionMatrix_fin_two_spectrum_and_rank`).

### 3. Omitted Shifted-Velocity Non-Degeneracy Condition in Theorem 1 and Hypothesis 2 (Section 2, lines 138–151)

- **Source location**: `210111_CMMF_LLNCS_eng_preprint.tex`, Section 2, Theorem 1 (``, lines 138–146) and Hypothesis 2 (lines 150–151).
- **Note**: Theorem 1 and Hypothesis 2 state unconditionally that $\mathrm{rank}(M) = \min(n - 1, K)$ (written piecewise as $n - 1$ if $n \le K$ and $K$ otherwise) for any matrix $M$ defined by ``–``. While $\mathrm{rank}(M) \le \min(n - 1, K)$ holds universally for detailed-balance systems (`rank_dispersionMatrix_le_min`), equality requires the shifted velocity vectors $\{\Psi_i h_1\}_{i=1}^K \subset (h_1^*)^\perp$ to span a subspace of maximum dimension $\min(n - 1, K)$. If all transport matrices coincide with scalar multiples of the identity (e.g., $D_i = 0$), then $\Psi_i h_1 = 0$ for all $i$ and $\mathrm{rank}(M) = 0$.
- **Counterexample and formalization**: `Papers.arxiv_2110_05082.errata_general_equalTransport_rank_zero` (`RankRealizations.lean`) constructs for every $n \ge 2$ and $K \ge 2$ a detailed-balance reaction matrix `pathReactionMatrix n` with $D_i = 0$ for which $M = 0$ and $\mathrm{rank}(M) = 0 \neq \min(n - 1, K)$. Adding the full-rank hypothesis `(shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) K` yields the sharp rank theorems `rank_dispersionMatrix_eq_min`, `rank_dispersionMatrix_piecewise`, and `theorem_one_th_main`, and `rank_dispersionMatrix_pathReaction_eq_min` proves this hypothesis is satisfied for all $n, K \ge 2$.

## Source & Attribution

- **Title**: *Computational aspects of finding a solution asymptotics for a singularly perturbed system of differential equations*
- **Author(s)**: Vitaly A. Krasikov, Andrey V. Nesterov
- **Copyright**: Copyright © 2021 Vitaly A. Krasikov, Andrey V. Nesterov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05082 (`arXiv:2110.05082v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2110_05082` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 1 (Singularly perturbed hyperbolic-to-parabolic asymptotics, lines 75–122)**: Formalizes the hyperbolic differential operator (``), splash initial condition (``), moving self-similar coordinates (``), limit parabolic operator (``), two-term multiscale ansatz (``), exact vanishing of the $O(1)$ and $O(\varepsilon)$ terms, $h_1^*$-projected $O(\varepsilon^2)$ parabolic matching, biorthogonal null pairs, hyperplane pseudo-inverse solution parametrization (`line 121`), canonical Drazin and Moore–Penrose bridges, symmetry and $G$-independence of the dispersion matrix $M$ (``–``), and nonpositivity $\vartheta(\bar\zeta) \le 0$ (`line 122`). (Full PDE well-posedness and $L^\infty$ remainder estimates cited from `[b1]` are outside the scope of the target preprint.)
- **Section 2 (General rank formula, lines 128–151)**: Formalizes the universal upper bound $\mathrm{rank}(M) \le \min(n - 1, K)$, exact rank identity $\mathrm{rank}(M) = \min(n - 1, K)$ (equivalently $n - 1$ for $n \le K$ and $K$ otherwise) under detailed balance and shifted-velocity non-degeneracy (`Theorem 1` `` for $n, K \in \{2, 3, 4, 5\}$, `Hypothesis 2` for general $n, K \ge 2$, and the $K = 2$ dichotomy cited from `[b2]`), constructive realizations for all $n, K \ge 2$, and a sharpness witness showing necessity of shifted-velocity non-degeneracy.
- **Section 3 (Two-equation system $n = 2$, $K = 2, 3, 4, 5$, lines 160–204)**: Formalizes the $2 \times 2$ reaction matrix ``, its spectrum, rank, nullvectors, and closed-form Drazin and Moore–Penrose hyperplane pseudo-inverses, the exact dispersion matrix entries $-a b k (a + b k)^{-3} \Delta_i \Delta_j$, comparison with the printed prefactor $P = a b (a + b k)^{-2}$ (``), spectra and ranks for general $K$ and $K = 2, 3, 4, 5$, and counterexamples documenting three statement discrepancies in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2110_05082.lean`: Root export module importing all six development files.
- `Papers/arxiv_2110_05082/DispersionMatrix.lean`: Biorthogonal null pairs (`IsBiorthogonalNullPair`), hyperplane pseudo-inverses (`IsHyperplaneInverse`), Drazin/Moore–Penrose bridges, general dispersion matrix (`dispersionMatrix`), $G$-independence (`dispersionMatrix_eq_of_isHyperplaneInverse`), and quadratic form (`dispersionForm`).
- `Papers/arxiv_2110_05082/MultiscalePDE.lean`: Differential operators (`hyperbolicOperator`, `parabolicOperator`), splash initial profile (`splashInitial`), moving coordinates (`movingCoord`), two-term ansatz (`twoTermAnsatz`), and multiscale matching (`hyperbolicOperator_twoTermAnsatz_eq`, `dotProduct_hyperbolicOperator_twoTermAnsatz`).
- `Papers/arxiv_2110_05082/RankAndParabolicity.lean`: Detailed-balance systems (`IsDetailedBalanceSystem`), quadratic-form Drazin representation, parabolicity (`posSemidef_neg_dispersionMatrix`), universal rank upper bound (`rank_dispersionMatrix_le_min`), general rank theorem (`rank_dispersionMatrix_eq_min`, `rank_dispersionMatrix_piecewise`), `Theorem 1` (`theorem_one_th_main`), and $K = 2$ dichotomy (`rank_dispersionMatrix_fin_two_spatial`).
- `Papers/arxiv_2110_05082/RankRealizations.lean`: Path-graph Laplacian (`pathLaplacian`), reaction matrix (`pathReactionMatrix`), basis transport matrices (`basisTransportMatrix`), constructive realization (`rank_dispersionMatrix_pathReaction_eq_min`), two-equation detailed-balance bridge (`isDetailedBalanceSystem_twoEqReactionMatrix`), and non-degeneracy sharpness witness (`errata_general_equalTransport_rank_zero`).
- `Papers/arxiv_2110_05082/TwoEqReaction.lean`: Two-equation reaction matrix (`twoEqReactionMatrix`), characteristic polynomial (`charpoly_twoEqReactionMatrix`), spectrum and rank (`twoEqReactionMatrix_spectrum_and_rank`), nullvectors (`twoEqRightNullvec`, `twoEqLeftNullvec`), and closed-form generalized inverses (`twoEqGroupInverse`, `twoEqMoorePenrose`).
- `Papers/arxiv_2110_05082/TwoEqDispersion.lean`: Exact vs. printed two-equation dispersion matrices (`twoEqDispersionMatrix`, `printedTwoEqDispersionMatrix`), general-$K$ and $K = 2, 3, 4, 5$ spectra and ranks, and Section 3 discrepancy witnesses (`errata_twoEq_scaleFactor_discrepancy`, `errata_twoEq_fin_two_equalVelocities`).
