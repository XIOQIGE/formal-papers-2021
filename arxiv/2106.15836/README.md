# MIMO Transmission Under Discrete Input Signal Constraints (`arXiv:2106.15836v1`)

Lean 4 formalization of the mathematical definitions, channel equivalences, optimization geometry,
gradient identities, Maxwell–Boltzmann input-shaping analysis, and convergence theorems in Jie
Feng, Biqian Feng, Yongpeng Wu, Li Shen, and Wenjun Zhang, *"MIMO Transmission Under Discrete
Input Signal Constraints"* (`arXiv:2106.15836v1`, `ICCC210629.tex`). All theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `ICCC210629.tex`
(`arXiv:2106.15836v1`). Each typographical discrepancy is accompanied by a machine-checked
counterexample in `Papers/arxiv_2106_15836/ErrataCounterexamples.lean` (or `PowerProjection.lean`
/ `UnitaryManifold.lean`).

### 1. Missing Minus Sign in Conditional Channel Density Eq. (4) (`ICCC210629.tex:119`)

- **Source text**: Equation (4) (`ICCC210629.tex:119`) writes
  $$p(\bar{\mathbf{y}} \mid \mathbf{x}) = \frac{1}{(\pi\sigma^2)^{N_r}}\mathrm{exp}\left(\frac{\|\bar{\mathbf{y}} - \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}\mathbf{x}\|^2}{\sigma^2}\right)$$
  without a minus sign inside the exponential.
- **Note**: With a positive exponent, $p(\bar{\mathbf{y}} \mid \mathbf{x}) \ge
  (\pi\sigma^2)^{-N_r} > 0$ for all $\bar{\mathbf{y}} \in \mathbb{C}^{N_r}$, so the function is
  unbounded and fails to be integrable on $\mathbb{C}^{N_r}$.
- **Formalization & witness**: `condChannelPDF` (`SystemModel.lean`) uses the normalized negative
  exponent $-\|\bar{\mathbf{y}} - \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}
  \mathbf{x}\|^2 / \sigma^2$, matching the noise density $p(\mathbf{v})$ in Eq. (6)
  (`ICCC210629.tex:129`) and the pairwise exponent $a_{i,p}$ in Eq. (5b) (`ICCC210629.tex:66`).
  `printedUnnegatedCondPDF_ge_const` and `not_integrable_printedUnnegatedCondPDF`
  (`ErrataCounterexamples.lean`) verify that the un-negated expression is non-integrable on
  $\mathbb{C}^1$.

### 2. Strict Inequality and Omitted Positivity in Proposition 1 (`ICCC210629.tex:182`)

- **Source text**: Proposition 1 (`ICCC210629.tex:182`) defines the target constraint set as
  $$\mathcal{Z} \triangleq \left\{\mathbf{\Sigma}_G : \operatorname{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^h) < P\right\}$$
  with strict inequality $< P$ and without explicitly stating $\mathbf{\Sigma}_G \succeq 0$.
- **Note**: In both the subproblem (9b) (`ICCC210629.tex:177`) and the proof/closed-form
  formula (10) (`ICCC210629.tex:186, 210–213`, Eqs. (11)–(14)), the projection enforces positive
  semidefiniteness via $[\hat{\mathbf{\Sigma}}_G]^+$ and exact trace equality
  $\operatorname{trace}(\mathbf{\Pi}_{\mathcal{Z}}[\hat{\mathbf{\Sigma}}_G]
  \mathbf{\Pi}_{\mathcal{Z}}[\hat{\mathbf{\Sigma}}_G]^h) = P$. On the open strict-inequality set
  $\{\operatorname{trace}(\mathbf{\Sigma}_G\mathbf{\Sigma}_G^h) < P\}$, the infimum of
  $\|\mathbf{\Sigma}_G - \hat{\mathbf{\Sigma}}_G\|_F^2$ is not attained whenever
  $\operatorname{trace}([\hat{\mathbf{\Sigma}}_G]^+([\hat{\mathbf{\Sigma}}_G]^+)^h) \ge P$, and
  the output of Eq. (10) lies on the boundary $\operatorname{trace}(\mathbf{\Pi}\mathbf{\Pi}^h) =
  P \not< P$.
- **Formalization & witness**: `frobenius_norm_sq_sub_psdTraceProj_le` (`PowerProjection.lean`)
  formalizes Proposition 1 over $\{\mathbf{\Sigma}_G \succeq 0:
  \operatorname{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H) = P\}$ for $P > 0$ and
  $[\hat{\mathbf{\Sigma}}_G]^+ \ne 0$. `psdTraceProj_one_not_lt_one` and
  `no_minimizer_on_strict_ball` (`ErrataCounterexamples.lean`) verify for $N_t = 1$, $P = 1$,
  $\hat{\mathbf{\Sigma}}_G = \mathbf{I}_1$ that the projection satisfies
  $\operatorname{trace}(\mathbf{\Pi}\mathbf{\Pi}^H) = 1 \not< 1$ and that no minimizer exists on
  the open strict-inequality ball.

### 3. Subtraction Misprint in the Riemannian Metric Display (`ICCC210629.tex:246`)

- **Source text**: Section III-B (`ICCC210629.tex:246`) prints the Riemannian metric on
  $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$ as
  $$\langle \mathbf{Z}_1, \mathbf{Z}_2 \rangle_{\mathbf{\Phi}} = \frac{1}{2}\mathcal{R}\left\{\operatorname{trace}(\mathbf{Z}_1 - \mathbf{Z}_2)\right\}.$$
- **Note**: Replacing the Hermitian inner product $\mathbf{Z}_1^h \mathbf{Z}_2$ by
  $\mathbf{Z}_1 - \mathbf{Z}_2$ yields a skew-symmetric linear functional rather than a
  positive-definite inner product; in particular, it vanishes identically for
  $\mathbf{Z}_1 = \mathbf{Z}_2 \ne \mathbf{0}$ and does not induce the Riemannian gradient
  $\nabla_{\mathbf{\Phi}^*}\mathcal{I} = \mathbf{\Gamma}_{\mathbf{\Phi}} -
  \mathbf{\Phi}\mathbf{\Gamma}_{\mathbf{\Phi}}^h\mathbf{\Phi}$ in Eq. (17).
- **Formalization & witness**: `riemannianInner` (`UnitaryManifold.lean`) uses the canonical
  Stiefel/unitary metric $\frac{1}{2}\operatorname{Re}\{\operatorname{trace}(\mathbf{Z}_1^H
  \mathbf{Z}_2)\}$ and proves the exact duality $\langle \nabla_{\mathbf{\Phi}^*}\mathcal{I},
  \mathbf{X} \rangle_{\mathbf{\Phi}} = \operatorname{Re}\{\operatorname{trace}(
  \mathbf{\Gamma}_{\mathbf{\Phi}}^H \mathbf{X})\}$ (`riemannianInner_riemannianGrad_eq`).
  `printedRiemannianMetric_self_eq_zero` and `printedRiemannianMetric_skew`
  (`ErrataCounterexamples.lean`) confirm that the printed expression vanishes on nonzero tangent
  vectors $\mathbf{Z} = i\mathbf{I}_1 \in \mathcal{T}_{\mathbf{I}_1}\mathcal{S}$ and is
  skew-symmetric.

### 4. Square Commuting Hermitian Specialization in Eqs. (8c) and (19b) and Omitted Trailing $\mathbf{\Delta}$ in Eq. (19b) (`ICCC210629.tex:153, 279`)

- **Source text**: Equation (8c) (`ICCC210629.tex:153`) writes $\mathbf{\Sigma}_H^2$ and
  $\mathbf{\Sigma}_H\mathbf{v}$, and Eq. (19b) (`ICCC210629.tex:279`) writes
  $$d_{i,p} = \sigma^{-2}\left(\mathbf{\Sigma}_H^2 \mathbf{\Sigma}_G^2 \mathbf{\Phi}\mathbf{\Delta}(\mathbf{x}_i - \mathbf{x}_p)(\mathbf{x}_i - \mathbf{x}_p)^h + \mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{v}(\mathbf{x}_i - \mathbf{x}_p)^h\mathbf{\Delta}\right).$$
- **Note**: Two local adjustments are needed for the exact first variation of $b_{i,p}$:
  1. For a general rectangular channel singular-value matrix
     $\mathbf{\Sigma}_H \in \mathbb{C}^{N_r \times N_t}$ with $N_r \ne N_t$, the products
     $\mathbf{\Sigma}_H^2$ and $\mathbf{\Sigma}_H \mathbf{v}$ ($\mathbf{v} \in \mathbb{C}^{N_r}$)
     are dimensionally conformal only when replaced by $\mathbf{\Sigma}_H^H \mathbf{\Sigma}_H$ and
     $\mathbf{\Sigma}_H^H \mathbf{v}$ (and similarly $\mathbf{\Sigma}_G^H \mathbf{\Sigma}_H^H
     \mathbf{\Sigma}_H \mathbf{\Sigma}_G$ and $\mathbf{\Sigma}_G^H \mathbf{\Sigma}_H^H \mathbf{v}$
     in Eq. (19b)).
  2. Printed Eq. (19b) (`ICCC210629.tex:279`) omits the trailing factor $\mathbf{\Delta}$ (more
     generally $\mathbf{\Delta}^H$) on its first term
     $\mathbf{\Sigma}_H^2 \mathbf{\Sigma}_G^2 \mathbf{\Phi}\mathbf{\Delta}(\mathbf{x}_i -
     \mathbf{x}_p)(\mathbf{x}_i - \mathbf{x}_p)^h$, whereas differentiating
     $b_{i,p} = \sigma^{-2}\|\mathbf{\Sigma}_H\mathbf{\Sigma}_G\mathbf{\Phi}\mathbf{\Delta}
     (\mathbf{x}_i - \mathbf{x}_p) + \mathbf{v}\|^2$ with respect to $\mathbf{\Phi}^*$ requires the
     trailing $\mathbf{\Delta}^H$ (matching the second term and Eq. (8c)).
- **Formalization**: `gradSigmaCoeffC` (`PowerProjection.lean`) and `gradPhiCoeffD`
  (`UnitaryManifold.lean`) state the general rectangular adjoint formulas—with `gradPhiCoeffD`
  and `gradPhiCoeffDSquare` both repairing the missing trailing $\mathbf{\Delta}$ in printed
  Eq. (19b) so that `hasDerivAt_gradPhiCoeffB` yields the exact first variation of $b_{i,p}$.
  `gradSigmaCoeffC_eq_square` proves exact agreement with the printed Eq. (8c) expression
  `gradSigmaCoeffCSquare` for square Hermitian $\mathbf{\Sigma}_H$, and `gradPhiCoeffD_eq_square`
  proves exact agreement between `gradPhiCoeffD` and the repaired square formula
  `gradPhiCoeffDSquare` whenever $N_r = N_t$ and $\mathbf{\Sigma}_H, \mathbf{\Sigma}_G,
  \mathbf{\Delta}$ are commuting Hermitian matrices.

### 5. Rotational Update Notation in Eq. (18) and Monotonicity Wording (`ICCC210629.tex:254–256, 320`)

- **Source text**: Equation (18) (`ICCC210629.tex:254–256`) writes
  $\mathbf{\Phi}_{k+1} = \exp(-\mu_k \mathbf{G}_k)\mathbf{\Phi}_k$ with
  $\mathbf{G}_k \triangleq \nabla_{\mathbf{\Phi}^*}\mathcal{I}(\mathbf{x};\bar{\mathbf{y}})
  \mathbf{W}_k^H = \mathbf{\Gamma}_{\mathbf{\Phi}}\mathbf{\Phi}_k^h -
  \mathbf{\Phi}_k\mathbf{\Gamma}_{\mathbf{\Phi}}^h$, whereas Algorithm 2
  (`ICCC210629.tex:264–265`) defines $\mathbf{R}_k = \mathbf{\Gamma}_k \mathbf{\Phi}_k^h -
  \mathbf{\Phi}_k \mathbf{\Gamma}_k^h$ and $\mathbf{P}_k = \exp(\mu \mathbf{R}_k)$. In Section
  III-C (`ICCC210629.tex:320`), the text states that "the objective function is monotonically
  non-increasing after each iteration of Algorithm 1-3".
- **Note**: In Eq. (18), $\mathbf{W}_k^H$ is a typographical slip for $\mathbf{\Phi}_k^h$,
  and maximizing $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ uses the ascent direction
  $+\mu \mathbf{R}_k$ of Algorithm 2 rather than $-\mu_k \mathbf{G}_k$. Similarly, because problem
  (7a) maximizes $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ with increments
  $u = \mathcal{I}_{k+1} - \mathcal{I}_k \ge 0$ (Algorithms 3 and 4,
  `ICCC210629.tex:314, 331`), the sequence $(\mathcal{I}_k)_{k \ge 0}$ is monotonically
  non-decreasing rather than non-increasing.
- **Formalization & witness**: `unitaryExpStep` (`UnitaryManifold.lean`) follows Algorithm 2's
  ascent exponential $\exp(\mu \mathbf{R}_k)\mathbf{\Phi}_k$, and
  `algorithm4_monotone_converges` (`MaxwellBoltzmann.lean`) formalizes monotone non-decreasing
  convergence of $(\mathcal{I}_k)_{k \ge 0}$ to a finite supremum bounded above by
  $N_t \log_2(L^2)$.

### 6. Open Scaling Interval and $L \ge 4$ Guard in Algorithm 3 / Eq. (22) (`ICCC210629.tex:305–316`)

- **Source text**: Algorithm 3 (and Algorithm 4, `ICCC210629.tex:312, 326`) specifies the
  constellation scaling range for Eq. (22) as the closed interval
  $\frac{1}{\sqrt{2}(\sqrt{M} - 1)} \le \Delta_j \le \frac{1}{\sqrt{2}}$ (with $L = \sqrt{M}$).
- **Note**: For any finite parameter $\lambda_j \in \mathbb{R}$, the Maxwell–Boltzmann
  distribution assigns strictly positive probability to every $M$-QAM symbol. When $L \ge 4$ is
  even ($M = L^2 \ge 16$), the constellation has symbols of strictly distinct energies ($2$ and
  $2(L - 1)^2$), so the expected symbol energy $E(\lambda_j)$ satisfies the strict inequalities
  $2 < E(\lambda_j) < 2(L - 1)^2$ and approaches the boundary values $2$ and $2(L - 1)^2$ only in
  the limits $\lambda_j \to -\infty$ and $\lambda_j \to +\infty$, respectively. Hence Eq. (22)
  ($E(\lambda_j) = \Delta_j^{-2}$) admits a unique finite solution $\lambda_j \in \mathbb{R}$ on
  the open interval $\frac{1}{\sqrt{2}(L - 1)} < \Delta_j < \frac{1}{\sqrt{2}}$ rather than at the
  closed endpoints. In the degenerate case $L = 2$ ($4$-QAM), all four symbols have constant energy
  $\|x_s\|^2 = 2$, so $E(\lambda) \equiv 2$ is independent of $\lambda$ and $\Delta_j = 1/\sqrt{2}$
  is the only feasible scaling.
- **Formalization**: `existsUnique_mbParam_of_mem_Ioo` (`MaxwellBoltzmann.lean`) proves existence
  and uniqueness of $\lambda_j \in \mathbb{R}$ solving Eq. (22) on the open interval
  $\left(\frac{1}{\sqrt{2}(L - 1)}, \frac{1}{\sqrt{2}}\right)$ for even $L \ge 4$, supported by
  `two_lt_mbExpectedEnergy`, `mbExpectedEnergy_lt`, `tendsto_mbExpectedEnergy_atBot`, and
  `tendsto_mbExpectedEnergy_atTop`.

## Source & Attribution

- **Title**: *MIMO Transmission Under Discrete Input Signal Constraints*
- **Author(s)**: Jie Feng, Biqian Feng, Yongpeng Wu, Li Shen, Wenjun Zhang
- **Copyright**: Copyright © 2021 Jie Feng, Biqian Feng, Yongpeng Wu, Li Shen, Wenjun Zhang
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15836 (`arXiv:2106.15836v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized scope**: All mathematical definitions, algebraic and measure-theoretic identities,
  propositions, optimization subproblems, and algorithmic convergence guarantees across Sections
  I–IV of `ICCC210629.tex` (`arXiv:2106.15836v1`) are formalized under standard Lean axioms:
  - **System model & $M$-QAM constellations** (`SystemModel.lean`): bipolar $L$-PAM and 2D square
    $M$-QAM ($M = L^2$) alphabets, symbol energy bounds $2 \le \|x\|^2 \le 2(L - 1)^2$ and
    uniform average energy $\frac{2(L^2 - 1)}{3}$, linear MIMO Gaussian channel Eq. (1) and
    SVD-parallelized equivalent model Eq. (2), circularly symmetric complex Gaussian densities
    Eqs. (3)–(4) and (6), exact density normalization, and unitary invariance of mutual
    information.
  - **Discrete-input mutual information & feasibility** (`MutualInformation.lean`): pairwise
    exponent $a_{i,p}$ and discrete-input MIMO mutual information
    $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ in bits (Eq. (5)), Shannon entropy and
    constellation capacity upper bounds
    $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) \le H_2(\mathbf{x}) \le N_t \log_2(L^2)$, joint
    optimization constraints Eq. (7), and feasibility of the uniform $M$-QAM initialization.
  - **Power allocation projection & precoder gradient** (`PowerProjection.lean`): closed-form
    Frobenius-norm projection onto the trace-constrained positive semidefinite cone (Proposition 1,
    Eqs. (9a)–(14)), global optimality and trace/positivity verification, diagonal preservation in
    Algorithm 1, the nats-scaled Euclidean conjugate gradient definition `gradSigmaConj` encoding
    Eq. (8a), and the first-variation derivative `hasDerivAt_gradSigmaCoeffB` of the inner pairwise
    exponents $b_{i,p}$ (Eqs. (8b)–(8c)).
  - **Unitary manifold optimization** (`UnitaryManifold.lean`): unitary group constraint
    $\mathcal{S} = U(N_t)$ (Eq. (16)), tangent space $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$,
    canonical Riemannian metric and Riemannian gradient $\nabla_{\mathbf{\Phi}^*}\mathcal{I} =
    \mathbf{\Gamma}_{\mathbf{\Phi}} - \mathbf{\Phi}\mathbf{\Gamma}_{\mathbf{\Phi}}^H\mathbf{\Phi}$
    (Eq. (17)), skew-Hermitian geodesic exponential steps $\exp(\mu \mathbf{R}_k)\mathbf{\Phi}_k
    \in U(N_t)$ (Eq. (18) & Algorithm 2), the nats-scaled Euclidean conjugate gradient definition
    `gradPhiConj` encoding Eq. (19a), and the first-variation derivative `hasDerivAt_gradPhiCoeffB`
    of the inner pairwise exponents $b_{i,p}$ (Eq. (19b)).
  - **Maxwell–Boltzmann input shaping & joint convergence** (`MaxwellBoltzmann.lean`):
    single-stream Maxwell–Boltzmann distribution Eq. (21), maximum-entropy optimality under
    fixed average symbol energy, independent multi-antenna product distribution satisfying
    $\mathbb{E}_{\mathbf{x}}[\mathbf{\Delta}\mathbf{x}(\mathbf{\Delta}\mathbf{x})^H] =
    \mathbf{I}_{N_t}$ (Eq. (20b)), strict monotonicity and asymptotic limits of expected
    constellation energy $E(\lambda)$, unique solvability of Eq. (22) on
    $\frac{1}{\sqrt{2}(L - 1)} < \Delta_j < \frac{1}{\sqrt{2}}$ for even $L \ge 4$ (Algorithm 3),
    system SNR definition, and monotone convergence of Algorithm 4.
  - **Source discrepancy witnesses** (`ErrataCounterexamples.lean`): machine-checked
    counterexamples corresponding to the formalization notes in `## Formalization Notes`.
- **Empirical simulations**: Section IV (`ICCC210629.tex:337-391`) presents numerical Monte Carlo
  curves for mutual information, power allocation percentage, and LDPC frame error rate (FER) over
  $2 \times 2$ constant and Rayleigh fading channels; these empirical plots are numerical
  experiments rather than mathematical theorems.

## Module Structure

- `Papers/arxiv_2106_15836.lean`: root export module importing all six formalization modules.
- `Papers/arxiv_2106_15836/SystemModel.lean`: $M$-QAM constellations, MIMO channel models
  (Eqs. (1)–(2)), and complex Gaussian densities (Eqs. (3)–(4), (6)).
- `Papers/arxiv_2106_15836/MutualInformation.lean`: discrete-input MIMO mutual information
  (Eq. (5)), capacity upper bound, and uniform-input feasibility (Eq. (7)).
- `Papers/arxiv_2106_15836/PowerProjection.lean`: Proposition 1 PSD power-sphere projection
  (Eqs. (9a)–(14)) and $\mathbf{\Sigma}_G^*$ conjugate gradient (Eq. (8)).
- `Papers/arxiv_2106_15836/UnitaryManifold.lean`: Stiefel/unitary Riemannian geometry
  (Eqs. (16)–(18)), Algorithm 2 retraction, and $\mathbf{\Phi}^*$ conjugate gradient
  (Eq. (19)).
- `Papers/arxiv_2106_15836/MaxwellBoltzmann.lean`: Maxwell–Boltzmann distribution (Eqs. (21)–(22)),
  maximum entropy, product covariance constraint (Eq. (20b)), and Algorithm 4 convergence.
- `Papers/arxiv_2106_15836/ErrataCounterexamples.lean`: formal counterexamples for the
  typographical discrepancies listed in `## Formalization Notes`.
- `## Formalization Notes`: detailed formalization notes and statement discrepancies
  relative to `ICCC210629.tex`.
