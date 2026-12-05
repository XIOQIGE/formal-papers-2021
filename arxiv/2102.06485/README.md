# A Space-Time Discretization of a Nonlinear Peridynamic Model on a 2D Lamina

Formalization in Lean 4 of:

> Luciano Lopez and Sabrina Francesca Pellegrino,
> *A space-time discretization of a nonlinear peridynamic model on a 2D lamina*,
> `arXiv:2102.06485v1` (`math.NA`, 2021-02-12),
> staged LaTeX source in `A_2D_peridynamic_model-20-01-21_-Arxiv.tex`.

## Formalization Notes

The notes below record six mathematical discrepancies in the compiled text of Luciano Lopez and
Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic model on a
2D lamina"*, `arXiv:2102.06485v1` (`A_2D_peridynamic_model-20-01-21_-Arxiv.tex`),
together with the corresponding Lean counterexamples and sharp amended statements.

1. **Operator duality relation $P_N \mathcal{L}_N = \mathcal{L}$ (Section 2.1, Eq. (23))**:
   - *Discrepancy*: Eq. (23) states both $P_N \mathcal{L} = \mathcal{L}_N$ and
     $P_N \mathcal{L}_N = \mathcal{L}$. While $\mathcal{L}_N = P_N \mathcal{L}$ holds by definition,
     $P_N \mathcal{L}_N = \mathcal{L}$ fails on $H^m_p(V)$ because $P_N \mathcal{L}_N = \mathcal{L}_N$
     annihilates all Fourier modes outside `[-N, N]^2`, whereas $\mathcal{L}$ acts nontrivially on
     high-frequency modes for genuine horizon-supported micromoduli such as `tentMicromodulus L δ`.
   - *Lean counterexample*: `Papers.arxiv_2102_06485.exists_projSNSobolev_discretePeridynamicCLM_ne`
     (in `Papers/arxiv-2102.06485/SpectralProjection.lean`).
   - *Repaired relations*: $P_N \mathcal{L}_N = \mathcal{L}_N$
     (`projSNSobolev_discretePeridynamicCLM`), $\mathcal{L}_N P_N = P_N \mathcal{L}$
     (`discretePeridynamicCLM_projSNSobolev`), and $\mathcal{L}_N u = \mathcal{L} u$ for $u \in S_N$
     (`discretePeridynamicCLM_eq_linearPeridynamicCLM_of_memTrigPoly`).

2. **Unprojected external force $b$ in the semi-discrete scheme (Section 2.1, Eq. (24))**:
   - *Discrepancy*: The printed semi-discrete equation
     $\partial_{tt}^2 u^N = P_N \mathcal{L}(u^N) + b$ omits the spectral projection $P_N$ on the
     external load $b$. Since $u^N(\cdot, t) \in S_N$ and $P_N \mathcal{L}(u^N) \in S_N$, any
     external forcing $b(t) \notin S_N$ (such as $b(x, t) = \cos(2\pi (N + 1) x_1 / L)$) renders the
     equation inconsistent.
   - *Lean counterexample*: `Papers.arxiv_2102_06485.exists_no_unprojected_spectral_solution`
     (in `Papers/arxiv-2102.06485/SemiDiscreteScheme.lean`).
   - *Amended formulation*: Projecting the external load as
     $\partial_{tt}^2 u^N = P_N \mathcal{L}(u^N) + P_N b$
     (`IsProjectedSpectralSemiDiscreteSolution`).

3. **Spectrum inclusion for $-\mathcal{L}_N$ on periodic domains (Section 2.1, Lemma 2)**:
   - *Discrepancy*: Lemma 2 states $\mathrm{sp}(-\mathcal{L}_N) \subseteq [\lambda_*, \lambda^* (\Delta x)^2]$
     with $\lambda_*, \lambda^* > 0$. Under periodic boundary conditions on $V = [a, b]^2$, constant
     displacements belong to $\ker(-\mathcal{L}_N)$, so $0 \in \sigma(-\mathcal{L}_N)$ and no positive
     lower bound $\lambda_* > 0$ holds on $H^m_p(V)$ or $S_N$. Moreover, for any fixed nonzero
     wavevector such as $(1, 0)$ and genuine horizon-supported micromodulus `tentMicromodulus L δ`,
     $-\mathcal{L}_N$ has a strictly positive eigenvalue independent of $N$, so the upper spectral
     bound cannot scale as $\lambda^* (\Delta x)^2$ as $\Delta x = L / N \to 0$.
   - *Lean counterexamples*: `Papers.arxiv_2102_06485.zero_mem_spectrum_neg_discretePeridynamicCLM`,
     `Papers.arxiv_2102_06485.not_exists_pos_lower_bound_spectrum_neg_discretePeridynamicCLM`, and
     `Papers.arxiv_2102_06485.not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM`
     (in `Papers/arxiv-2102.06485/SpectralProjection.lean`).
   - *Amended statements*: For every even nonnegative integrable micromodulus $C$, $-\mathcal{L}_N$
     is self-adjoint and positive semi-definite with $\sigma(-\mathcal{L}_N) \subseteq [0, 2\gamma]$
     where $\gamma = \int_V C(z)\,dz$ (`spectrum_neg_discretePeridynamicCLM_subset_Icc`), and
     $-\mathcal{L}_N$ is strictly coercive on the zero-mean subspace of $S_N$
     (`exists_coercive_neg_discretePeridynamicCLM_zeroMean`).

4. **Sobolev norm interpretation and nonlinear 2D adjustments in Theorem 1 (Section 2.1, Theorem 1, Eq. (27))**:
   - *Discrepancy*: The definition of $X_s$ in Section 2.1 writes
     $\|u\|_{X_s}^2 = \max_{t \in [0, T]} (\|u(\cdot, t)\|^2 + \|\partial_t u(\cdot, t)\|^2)$
     using the unsubscripted symbol $\|\cdot\|$ previously introduced as the $L^2(V)$ norm.
     If $\|u\|_{X_s}$ on the right-hand side of Eq. (27) were evaluated with the
     $L^2(V)$ norm, stationary high-frequency modes $u_k(x, t) = \cos(2\pi k x_1 / L)$ ($k \ge 2$)
     at fixed $N = 1$ have $u^1 \equiv 0$, $\|u_k\|_{X_0} = \sqrt{2}(b - a)$, and
     $\|u_k - u^1\|_{X_1} \ge 2\pi k \to \infty$, giving a counterexample to any mode-independent constant $M(T)$.
     In addition, for the nonlinear odd-power model ($r \ge 1$ odd) in two spatial dimensions, $H^1_p(V)$ is
     critical and fails to embed into $L^\infty(V)$; closing the nonlinear energy estimate via the 2D
     discrete Brézis–Gallouët inequality requires $s > 1$, an a priori amplitude bound $\|u\|_{X_s} \le R$,
     and an asymptotic threshold $N \ge N_0$ (with $M, N_0$ depending on $R$), yielding convergence at
     rate $(\Delta x)^{s' - 1}$ for every $1 \le s' < s$.
   - *Lean counterexample*: `Papers.arxiv_2102_06485.exists_not_theorem1_L2_rhs_norm`
     (in `Papers/arxiv-2102.06485/SemiDiscreteScheme.lean`).
   - *Amended theorems*: Interpreting $\|\cdot\|_{X_s}$ as the $C^1([0, T]; H^s_p(V))$ norm
     (`evolutionNorm`), the linear model ($r = 1$, $s \ge 1$) satisfies
     $\|u - u^N\|_{X_1} \le M(T) (\Delta x)^{s - 1} \|u\|_{X_s}$ (`theorem1_semiDiscrete_convergence_linear`),
     while the nonlinear odd-power 2D model ($r \ge 1$ odd, $s > 1$) satisfies
     $\|u - u^N\|_{X_1} \le M (\Delta x)^{s' - 1} \|u\|_{X_s}$ for all $1 \le s' < s$ and $N \ge N_0$
     whenever $\|u\|_{X_s} \le R$, with $M, N_0$ depending on $T, R, s, s', r, C, a, b$
     (`theorem1_semiDiscrete_convergence_nonlinear`, in `Papers/arxiv-2102.06485/SemiDiscreteConvergence.lean`).

5. **Temporal remainder coupling in the one-step projection estimate (Section 3.1, Lemma 3, Eq. (33))**:
   - *Discrepancy*: The proof of Lemma 3 bounds the $\mathcal{O}((\Delta t)^3)$ Newmark one-step truncation
     remainder by $M (\Delta x)^2$, which implicitly requires a CFL coupling
     $(\Delta t)^3 \le C (\Delta x)^2$. For any fixed $\Delta t > 0$, on `tentMicromodulus L δ` with
     $u_0(x) = \cos(2\pi x_1 / L)$ and $v_0 = 0$, $\|u_1^N - P_N u(\Delta t)\|_{H^2_p(V)}$ is
     strictly positive and independent of $N \ge 1$, giving a counterexample to a pure
     $M (\Delta x)^2 (\|u_0\|_{H^2_p(V)} + \|v_0\|_{H^2_p(V)})$ upper bound without a
     $(\Delta t)^3$ term.
   - *Lean counterexample*: `Papers.arxiv_2102_06485.exists_not_lemma3_fixed_dt`
     (in `Papers/arxiv-2102.06485/LinearEvolutionRegularity.lean`).
   - *Amended theorem*: $\|u_1^N - P_N u(\Delta t)\|_{H^2_p(V)} \le M (\Delta t)^3 (\|u_0\|_{H^2_p(V)} + \|v_0\|_{H^2_p(V)}) \le M ((\Delta x)^2 + (\Delta t)^3) (\|u_0\|_{H^2_p(V)} + \|v_0\|_{H^2_p(V)})$
     (`lemma3_oneStep_projection_error`, in `Papers/arxiv-2102.06485/LinearEvolutionRegularity.lean`).

6. **Initial-data regularity for $H^2_p(V)$ convergence of the fully discrete scheme (Section 3.1, Theorem 2, Eq. (52) and Eq. (54))**:
   - *Discrepancy*: Eq. (54) applies Lemma 1 to obtain
     $\|u(t_s) - P_N u(t_s)\|_{H^2_p(V)} \le M (\Delta x)^2 \|u(t_s)\|_{H^2_p(V)}$, which
     requires $u(t_s) \in H^4_p(V)$ (i.e. $u_0, v_0 \in H^4_p(V)$) rather than $u_0, v_0 \in H^2_p(V)$
     alone. Taking $C = 0$, $v_0 = 0$, and $u_0(x) = \cos(2\pi (N + 1) x_1 / L) \in H^2_p(V)$ gives
     $u(t) \equiv u_0$ and $u_s^N \equiv 0$, so $\|u(0) - u_0^N\|_{H^2_p(V)} = \|u_0\|_{H^2_p(V)} > 0$.
     For any fixed $u_0$-independent constant $M > 0$ (as in Eq. (54)), taking $N$ sufficiently large
     makes $M (L / N)^2 < 1$ so that $M (L / N)^2 \|u_0\|_{H^2_p(V)} < \|u_0\|_{H^2_p(V)}$, refuting
     a uniform constant $M > 0$ in the $H^2_p(V)$ estimate from $H^2_p(V)$ data alone.
   - *Lean counterexample*: `Papers.arxiv_2102_06485.exists_not_theorem2_H2_of_H2_data`
     (in `Papers/arxiv-2102.06485/FullyDiscreteConvergence.lean`).
   - *Amended theorems*: For $u_0, v_0 \in H^2_p(V)$, the $O((\Delta x)^2 + (\Delta t)^2)$ estimate
     holds in $L^2(V)$ (`theorem2_fullyDiscrete_convergence_L2`); for $u_0, v_0 \in H^4_p(V)$, it
     holds in $H^2_p(V)$ (`theorem2_fullyDiscrete_convergence_H2`, in
     `Papers/arxiv-2102.06485/FullyDiscreteConvergence.lean`).

## Source & Attribution

- **Title**: *A space-time discretization of a nonlinear peridynamic model on a 2D lamina*
- **Author(s)**: Luciano Lopez, Sabrina Francesca Pellegrino
- **Copyright**: Copyright © 2021 Luciano Lopez, Sabrina Francesca Pellegrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06485 (`arXiv:2102.06485v1`); arXiv `math.NA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, and theorems in Sections 1–3 of `arXiv:2102.06485v1`
(`A_2D_peridynamic_model-20-01-21_-Arxiv.tex`), together with the
discrete relative $\ell^2$ error formula and concrete 2D parameter witness from Section 4.1, are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and no additional axioms. Six mathematical discrepancies in the preprint's statements
(concerning $P_N \mathcal{L}_N = \mathcal{L}$, unprojected forcing $b \notin S_N$, zero-mode and
mesh-independent eigenvalues of $-\mathcal{L}_N$, the $H^s_p(V)$ norm in Theorem 1, the
$(\Delta t)^3$ CFL coupling in Lemma 3, and $H^4_p(V)$ data regularity for $H^2_p(V)$ convergence
in Theorem 2) are accompanied by compiling Lean counterexamples and sharp amended theorems
detailed in `## Formalization Notes`. Empirical floating-point simulation tables and
figures in Section 4 (`Tables 1–5`, `Figures 3–5`) are outside the scope of symbolic proof.

Shared mathematical carriers and prerequisites used by this formalization include:

- `PaperLib.Analysis.Fourier.PeriodicSobolev.Basic` & `PaperLib.Analysis.Fourier.PeriodicSobolev`
  (periodic box measure on `UnitAddTorus (Fin d)`, integer-order periodic Sobolev Hilbert spaces
  $H^m_p([0, L]^d)$, Fourier multipliers, and real-order Sobolev embeddings)
- `PaperLib.Analysis.Fourier.DiscreteTorus` (multidimensional discrete Fourier transform on
  `Fin d → ZMod M` and circular convolution theorem)
- `PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha`,
  `PaperLib.NumericalAnalysis.TimeIntegration.Newmark`,
  `PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall`,
  `PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion`, and
  `PaperLib.NumericalAnalysis.Approximation.RelativeL2Error`

## Module Overview

Entry point: `Papers.arxiv_2102_06485` (`Papers/arxiv-2102.06485.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2102.06485/PeridynamicModel.lean` | Sections 1, 2.0, 4.1 | Continuum 2D bond-based peridynamics (`pairwisePeridynamicOp`, Newton's third law momentum balance, horizon ball reduction), periodic lamina $[a, b]^2$ via `UnitAddTorus (Fin 2)`, binomial convolution expansion (Eq. (11)), 2D Fourier convolution/inversion identities (Eq. (14)–Eq. (17)), equidistant DFT collocation (Eq. (20)), and discrete relative $\ell^2$ error (`peridynamicRelL2ErrorSq`). |
| `Papers/arxiv-2102.06485/RealPeriodicSobolev.lean` | Section 2.1 | Real-order periodic Sobolev Hilbert spaces `PeriodicSobolevReal d L s` ($H^s_p([0, L]^d)$), isometric equivalence with `PeriodicSobolev d L m`, Agmon supercritical $C^0$ embedding ($s > d / 2$), evolution norm `evolutionNorm` on $X_s = C^1([0, T]; H^s_p(V))$, trigonometric polynomial space $S_N$, and 2D discrete Brézis–Gallouët logarithmic $L^\infty$-by-$H^1$ bound. |
| `Papers/arxiv-2102.06485/SpectralProjection.lean` | Section 2.1 | Orthogonal Fourier projection $P_N$ (`projSNL2`, `projSNSobolev`, `projSNReal`), $L^2$-orthogonality (Eq. (22)), Laplacian commutation, duality counterexample and repairs (Eq. (23)), Lemma 1, and Lemma 2 counterexamples, `[0, 2γ]` spectral containment, and zero-mean coercivity. |
| `Papers/arxiv-2102.06485/SemiDiscreteScheme.lean` | Section 2.1 | $L^2$-realized periodic peridynamic operator `periodicPeridynamicL2`, continuous and spectral semi-discrete evolution predicates (Eq. (9), Eq. (24)–Eq. (25)), inconsistency counterexample for unprojected forcing $b \notin S_N$, $X_1$ projection bound, and $L^2$-norm counterexample for Theorem 1 (Eq. (27)). |
| `Papers/arxiv-2102.06485/SobolevNonlinearOp.lean` | Section 2.1 | $H^1_p(V)$ Banach-algebra multiplication (`exists_mul_periodicSobolev1_of_linf`) and locally Lipschitz $H^1_p(V)$ difference estimates for the odd-power nonlinear peridynamic operator (`exists_periodicPeridynamicOp_diff_periodicSobolev1`). |
| `Papers/arxiv-2102.06485/SemiDiscreteConvergence.lean` | Section 2.1 | Phase-space Grönwall inequality in $H^1_p \times H^1_p$ and Theorem 1 (Eq. (27)) convergence in $X_1$: $O((\Delta x)^{s - 1})$ for linear 2D peridynamics ($r = 1$, $s \ge 1$) and $O((\Delta x)^{s' - 1})$ for any $1 \le s' < s$ in the nonlinear odd-power 2D case ($r \ge 1$ odd, $s > 1$) via the 2D discrete Brézis–Gallouët bootstrap. |
| `Papers/arxiv-2102.06485/NewmarkStability.lean` | Sections 3.0, 3.2 | Newmark-$\beta$ time-stepping recurrence (Eq. (28)–Eq. (31)), velocity-eliminated trinomial recurrence (Eq. (32)), explicit Störmer–Verlet limit ($\beta = 0$), spectral resolvent $(I - \beta \Delta t^2 \mathcal{L}_N)^{-1}$ and unique trajectory existence ($\beta \ge 0$), exact discrete energy conservation, and Theorem 3. |
| `Papers/arxiv-2102.06485/LinearEvolutionRegularity.lean` | Section 3.1 | Operator norm bound `norm_linearPeridynamicCLM_le`, linear periodic peridynamic evolution `IsLinearPeridynamicEvolution`, automatic $\mathcal{C}^4$ time regularity induced by boundedness of $\mathcal{L}$, operator-exponential existence and uniqueness, Banach-space Taylor remainder estimates, and Lemma 3 fixed-$\Delta t$ counterexample and $O((\Delta t)^3)$ one-step estimate. |
| `Papers/arxiv-2102.06485/FullyDiscreteConvergence.lean` | Sections 3.1, 4.1 | Lemma 4 discrete energy Grönwall error bound, Theorem 2 $H^2_p$ data counterexample and repaired $O((\Delta x)^2 + (\Delta t)^2)$ convergence in $L^2(V)$ (for $H^2_p$ data) and $H^2_p(V)$ (for $H^4_p$ data), and concrete 2D joint non-vacuity witness on $[0, 1]^2$. |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1)–Eq. (2) | `pairwisePeridynamicOp`, `IsPeridynamicCauchySolution` |
| Section 1, Eq. (3) & horizon cutoff | `IsAntisymmetricForce`, `HasHorizonCutoff`, `integral_pairwisePeridynamicOp_eq_zero`, `pairwisePeridynamicOp_eq_setIntegral_inter_closedBall` |
| Section 1, Eq. (4), Eq. (7), Eq. (8), Eq. (9) | `separableForce`, `IsMicromodulus`, `oddPowerResponse`, `nonlinearPeridynamicOp`, `isAntisymmetricForce_separableForce_oddPowerResponse`, `hasHorizonCutoff_separableForce` |
| Section 2.0, Periodic square $V = [a, b]^2$ | `laminaSquare`, `laminaTorusChart`, `setIntegral_laminaSquare_eq_periodicBoxMeasure`, `setIntegral_laminaSquare_of_continuous` |
| Section 2.0, Eq. (10), Eq. (11) | `periodicBoxConv`, `micromodulusMass`, `periodicPeridynamicOp`, `periodicPeridynamicOp_eq_binomial_conv`, `periodicPeridynamicOp_one_eq`, `periodicPeridynamicOp_three_eq` |
| Section 2.0, Eq. (13)–Eq. (17) | `periodicBoxFourier`, `periodicBoxFourier_periodicBoxConv`, `hasSum_periodicBoxFourier_pow_mul_conv`, `periodicBoxFourier_periodicPeridynamicOp`, `torusCosCoeff_periodicPeridynamicOp_one`, `torusSinCoeff_periodicPeridynamicOp_one` |
| Section 2.0, Eq. (20), Eq. (21) | `collocationPoint`, `discreteCircConv2D`, `piIDFT_piDFT_mul_eq_discreteCircConv2D`, `discreteCollocPeridynamicOp`, `discreteCollocPeridynamicOp_eq_binomial_conv`, `discreteCollocPeridynamicOp_eq_sum`, `IsCollocSemiDiscreteSolution` |
| Section 2.1, Spaces $S_N$, $H^s_p(V)$, $X_s$ & Eq. (22) | `freqBox`, `MemTrigPoly`, `PeriodicSobolevReal`, `PeriodicSobolevReal.equivNat`, `MemEvolutionC1`, `evolutionNorm`, `projSNL2`, `projSNSobolev`, `projSNReal`, `inner_sub_projSNL2_eq_zero`, `periodicLaplacianL_projSNSobolev` |
| Section 2.1, Eq. (23) | `projSNSobolev_discretePeridynamicCLM`, `discretePeridynamicCLM_projSNSobolev`, `discretePeridynamicCLM_eq_linearPeridynamicCLM_of_memTrigPoly`, `exists_projSNSobolev_discretePeridynamicCLM_ne` |
| Section 2.1, Eq. (24)–Eq. (25) | `IsPeriodicPeridynamicSolution`, `IsUnprojectedSpectralSemiDiscreteSolution`, `IsProjectedSpectralSemiDiscreteSolution`, `exists_no_unprojected_spectral_solution` |
| Section 2.1, Lemma 1 (Eq. (26)) | `exists_norm_sub_projSNReal_le`, `exists_norm_sub_projSNReal_mesh_le`, `exists_norm_sub_projSNSobolev_le` |
| Section 2.1, Lemma 2 | `zero_mem_spectrum_neg_discretePeridynamicCLM`, `not_exists_pos_lower_bound_spectrum_neg_discretePeridynamicCLM`, `not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM`, `spectrum_neg_discretePeridynamicCLM_subset_Icc`, `exists_coercive_neg_discretePeridynamicCLM_zeroMean` |
| Section 2.1, Theorem 1 (Eq. (27)) | `exists_not_theorem1_L2_rhs_norm`, `theorem1_semiDiscrete_convergence_linear`, `theorem1_semiDiscrete_convergence_nonlinear` |
| Section 3.0, Eq. (28)–Eq. (32) & Störmer–Verlet | `IsNewmarkPeridynamicSeq`, `isForwardNewmarkStep_of_isNewmarkPeridynamicSeq`, `newmarkPeridynamic_trinomial`, `isSymmetricWaveStep_of_isNewmarkPeridynamicSeq`, `newmarkPeridynamic_stormerVerlet`, `newmarkResolventCLM`, `existsUnique_newmarkPeridynamicSeq` |
| Section 3.1, Lemma 3 (Eq. (33)) | `contDiffOn_four_of_isLinearPeridynamicEvolution`, `exists_not_lemma3_fixed_dt`, `lemma3_oneStep_projection_error` |
| Section 3.1, Lemma 4 (Eq. (39)) | `lemma4_projection_error_L2`, `lemma4_projection_error_H2` |
| Section 3.1, Theorem 2 (Eq. (52)) | `exists_not_theorem2_H2_of_H2_data`, `theorem2_fullyDiscrete_convergence_L2`, `theorem2_fullyDiscrete_convergence_H2` |
| Section 3.2, Theorem 3 (Eq. (58)) | `newmarkDiscreteEnergy`, `newmarkDiscreteEnergy_eq`, `newmarkDiscreteEnergy_nonneg`, `norm_le_of_isNewmarkPeridynamicSeq`, `theorem3_newmark_stability` |
| Section 4.1, Relative $L^2$ error & benchmark parameters | `peridynamicRelL2ErrorSq`, `peridynamicRelL2ErrorSq_eq_sq_relativeL2Error`, `joint_nonvacuity_witness_2d` |
