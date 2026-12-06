# A High-order Tuner for Accelerated Learning and Control

Lean 4 formalization of Spencer McDonald, Yingnan Cui, Joseph E. Gaudio, and Anuradha M. Annaswamy,
*A High-order Tuner for Accelerated Learning and Control* (`arXiv:2103.12868v1`).

## Source & Attribution

- **Title**: *A High-order Tuner for Accelerated Learning and Control*
- **Author(s)**: Spencer McDonald, Yingnan Cui, Joseph E. Gaudio, Anuradha M. Annaswamy
- **Copyright**: Copyright © 2021 Spencer McDonald, Yingnan Cui, Joseph E. Gaudio, Anuradha M. Annaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12868 (`arXiv:2103.12868v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

The high-order tuner model, deterministic one-step Lyapunov expansion, appendix Lyapunov drift
derivation (`Section 6`, `Eq. (18)`), and discrete-time stochastic Lyapunov preliminaries
(`Theorem 2.1`, `Theorem 2.2`) from `main.tex` (`arXiv:2103.12868v1`) are formalized in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Because
the literal almost-sure conclusions of `Theorem 4.1` and `Theorem 4.2` do not hold under the
standing conditional first- and second-moment bounds (`Eq. (1)`–`Eq. (4)`) alone, those literal
claims are formally refuted in `Papers/arxiv_2103_12868/Counterexamples.lean`, while
`Papers/arxiv_2103_12868/StabilityConvergence.lean` establishes both the unconditional expectation /
$L^2$ theorems under `Eq. (1)`–`Eq. (4)` and the almost-sure pathwise theorems under uniformly
bounded noise or truncated-Lyapunov supermartingale drift:

- **Discrete-time stochastic Lyapunov preliminaries (`Theorem 2.1`, `Theorem 2.2`)**: proved in
  full generality on normed spaces in
  `PaperLib/Probability/StochasticApproximation/StochasticLyapunov.lean` via stopped
  nonnegative supermartingales, Doob's convergence theorem, and Ville's maximal inequality, and
  specialized to `EuclideanSpace ℝ (Fin n)` in `Papers/arxiv_2103_12868/StabilityConvergence.lean`.
- **High-order tuner algorithm and appendix Lyapunov drift (`Algorithm 1`, `Eq. (12)`–`Eq. (16)`,
  `Eq. (18)`)**: formalized in `Papers/arxiv_2103_12868/Algorithm.lean`,
  `Papers/arxiv_2103_12868/StepAlgebra.lean`, and `Papers/arxiv_2103_12868/DriftBound.lean`,
  including parameter admissibility, $L^2$ integrability of the iterates, and the exact conditional
  expectation drift bound with constants $c_1, \dots, c_5$.
- **Stability and exponential convergence (`Theorem 4.1`, `Theorem 4.2`)**: formalized in
  `Papers/arxiv_2103_12868/StabilityConvergence.lean` in both the unconditional expectation / $L^2$
  regime (under the standing conditional first- and second-moment bounds `Eq. (1)`–`Eq. (4)` alone)
  and the almost-sure pathwise regime (under a uniform almost-sure noise bound
  $|\eta_{k+1}| \le \eta_{\max}$, as well as under a truncated-Lyapunov supermartingale drift
  hypothesis). Formal counterexamples showing why conditional second-moment bounds alone do not
  imply almost-sure sample-path boundedness or convergence to $\{V \le K\}$ are proved in
  `Papers/arxiv_2103_12868/Counterexamples.lean` and documented in `## Refuted Key Results` and
  `## Formalization Notes`.

## Refuted Key Results

- **`Theorem 4.1`** (`main.tex:206–209`, `arXiv:2103.12868v1`): Literally claims
  $\vartheta - \theta^* \in \ell_\infty$ and $\theta - \vartheta \in \ell_\infty$ with probability
  one using only conditional first- and second-moment bounds `Eq. (1)`–`Eq. (4)` (`main.tex:96–104`).
  Refuted under standard Lean axioms by
  `Papers.arxiv_2103_12868.exists_hotStochasticModel_ae_unbounded` and
  `Papers.arxiv_2103_12868.not_ae_bounded_of_hotStochasticModel` (via `heavyTailHotModel` in
  `Papers/arxiv_2103_12868/Counterexamples.lean`), together with the counterexample
  `Papers.arxiv_2103_12868.not_condExp_max_sub_le_max_condExp_sub` to the reversed conditional
  Jensen step at `main.tex:269`.
- **`Theorem 4.2`** (`main.tex:281–284`, `arXiv:2103.12868v1`): Literally claims $V(x_k)$ converges
  exponentially fast to $M = \{V \mid V \le K\}$ using only `Eq. (1)`–`Eq. (4)`
  (`main.tex:96–104`), invoking `Theorem 2.2` via the same reversed conditional Jensen step at
  `main.tex:322–328`. Almost-sure convergence to $[0, K]$ and almost-sure exponential decay of
  $\max(V_k - K, 0)$ are refuted under standard Lean axioms by
  `Papers.arxiv_2103_12868.exists_hotStochasticModel_ae_unbounded` and
  `Papers.arxiv_2103_12868.not_ae_expConverge_Icc_of_hotStochasticModel`.
**Downstream results not formalized (depend on refuted `Theorem 4.1` and `Theorem 4.2`)**: none
(`Theorem 4.1` and `Theorem 4.2` are the terminal main results of `main.tex`; both their
unconditional expectation / $L^2$ analogues under `Eq. (1)`–`Eq. (4)` and their almost-sure
pathwise analogues under uniformly bounded noise are proved in
`Papers/arxiv_2103_12868/StabilityConvergence.lean`).

## Module Map

- `Papers/arxiv_2103_12868/Algorithm.lean`: parameter triple `HotParams`, admissibility bounds,
  normalized regression model, high-order tuner updates, Lyapunov function `lyapV`, drift constants
  `driftC1`–`driftC5`, `driftCHat`, `driftThresholdK`, `expSetBoundK`, `HotStochasticModel`, $L^2$
  integrability, and non-degenerate witness `witnessHotModel`.
- `Papers/arxiv_2103_12868/StepAlgebra.lean`: exact algebraic expansion and deterministic upper
  bounds for the one-step Lyapunov increment (`Eq. (18)`).
- `Papers/arxiv_2103_12868/DriftBound.lean`: conditional-expectation proof of the Lyapunov drift
  inequality (`Eq. (18)`), unconditional expected drift, and bounded-noise pathwise drift.
- `Papers/arxiv_2103_12868/StabilityConvergence.lean`: Euclidean-space stochastic Lyapunov theorems,
  unconditional mean-square stability and exponential convergence in expectation, almost-sure
  $\ell_\infty$ boundedness and geometric convergence under bounded noise, noise-free exponential
  decay, and the truncated-Lyapunov LaSalle bridge.
- `Papers/arxiv_2103_12868/Counterexamples.lean`: heavy-tailed Bernoulli product-space counterexample
  for unbounded noise under finite conditional second moments (`exists_hotStochasticModel_ae_unbounded`,
  `not_ae_bounded_of_hotStochasticModel`, `not_ae_expConverge_Icc_of_hotStochasticModel`), and
  fair-coin counterexample for the conditional truncation Jensen inequality
  (`not_condExp_max_sub_le_max_condExp_sub`).
- `PaperLib/Probability/StochasticApproximation/StochasticLyapunov.lean`: reusable discrete-time
  stochastic Lyapunov stability, LaSalle invariance, and exponential stability library.

## Formalization Notes

The following notes record statement and proof discrepancies identified while formalizing
Spencer McDonald, Yingnan Cui, Joseph E. Gaudio, and Anuradha M. Annaswamy,
*A High-order Tuner for Accelerated Learning and Control*, `arXiv:2103.12868v1`
(`main.tex`).

### 1. Conditional Moment Bounds Alone Do Not Imply Almost-Sure Boundedness (`Theorem 4.1`, `Theorem 4.2`)

- **Location**: `main.tex`, `Theorem 4.1` (lines 206–209) and `Theorem 4.2` (lines 281–284), under
  standing noise assumptions `Eq. (1)`–`Eq. (4)` (lines 96–104).
- **Discrepancy**: Assumptions `Eq. (1)`–`Eq. (4)` bound only the conditional first and second
  moments $|E[\eta_{k+1} \mid \mathcal{F}_k]| \le d_{\max}$ and
  $E[\eta_{k+1}^2 \mid \mathcal{F}_k] \le \sigma_{\max}^2$ a.s., without restricting higher moments
  or sample-path tails. Under these conditions alone, the Lyapunov drift inequality `Eq. (18)`
  gives unconditional mean-square boundedness $\sup_k E[V_k] < \infty$ and exponential convergence of
  $\max(E[V_k] - K, 0)$, but sample paths need not remain in $\ell_\infty$ almost surely.
- **Counterexample**: `Papers.arxiv_2103_12868.exists_hotStochasticModel_ae_unbounded`,
  `Papers.arxiv_2103_12868.not_ae_bounded_of_hotStochasticModel`, and
  `Papers.arxiv_2103_12868.not_ae_expConverge_Icc_of_hotStochasticModel` in
  `Papers/arxiv_2103_12868/Counterexamples.lean` construct `heavyTailHotModel` on the infinite
  product space $\mathbb{N} \to \mathrm{Bool}$ with admissible gains
  $(\mu, \beta, \gamma) = (1/2, 1/2, 1/32)$, constant unit regressor $\phi_k = 1$, and independent
  zero-mean shocks taking value $r$ with probability $1/(4r^2)$ in block $r \ge 1$ of length $r^2$
  (and $-p/(1-p)\cdot r$ otherwise). Every step satisfies $E[\eta_{k+1} \mid \mathcal{F}_k] = 0$,
  $E[\eta_{k+1}^2 \mid \mathcal{F}_k] \le 1/3 \le 1$, and $\eta_k \in L^2(\mathbb{P})$, yet by the
  second Borel–Cantelli lemma shocks of arbitrarily large amplitude occur infinitely often almost
  surely, making both $V_k$ and $\lVert \vartheta_k - \theta^* \rVert$ almost surely unbounded and
  refuting almost-sure $\ell_\infty$ boundedness as well as almost-sure convergence to $[0, K]$.
- **Resolution in Formalization**: `Papers/arxiv_2103_12868/StabilityConvergence.lean` proves
  `Theorem 4.1` and `Theorem 4.2` unconditionally in expectation / $L^2$ under `Eq. (1)`–`Eq. (4)`
  (`integral_lyapProcess_le_max`, `integral_norm_vartheta_sub_thetaStar_sq_le`,
  `integral_norm_theta_sub_vartheta_sq_le`, `integral_lyapProcess_excess_le`), and proves the
  almost-sure pathwise statements under an additional uniform noise bound
  $|\eta_{k+1}| \le \eta_{\max}$ a.s. (`ae_bddAbove_vartheta_sub_thetaStar_of_bdd_noise`,
  `ae_bddAbove_theta_sub_vartheta_of_bdd_noise`, `ae_infDist_lyapProcess_Icc_le_of_bdd_noise`, where
  the pathwise compact-set radius uses `driftC2 ηMax` and `bddNoiseCHat` depending on $\eta_{\max}$).

### 2. Reversed Conditional Jensen Step for the Truncated Lyapunov Excess (`Theorem 4.1`, `Theorem 4.2`)

- **Location**: `main.tex`, proofs of `Theorem 4.1` (line 269) and `Theorem 4.2` (lines 322–328),
  for $\hat{V}_k = \max(V_k - K, 0)$ (`Eq. (20)`, lines 236–244).
- **Discrepancy**: In analyzing the case $K < V_k \le T$ (line 269) and $\hat{V}_k > 0$ (lines 322–325),
  the proof writes $E[\hat{V}_{k+1} \mid \mathcal{F}_k] = \max\{E[V_{k+1} - K \mid \mathcal{F}_k], 0\}$
  and splits on the deterministic value of $V_{k+1}$ inside the conditional expectation. Because
  $x \mapsto \max(x, 0)$ is convex, conditional Jensen's inequality runs in the opposite direction:
  $\max(E[V_{k+1} - K \mid \mathcal{F}_k], 0) \le E[\max(V_{k+1} - K, 0) \mid \mathcal{F}_k]$.
- **Counterexample**: `Papers.arxiv_2103_12868.not_condExp_max_sub_le_max_condExp_sub` in
  `Papers/arxiv_2103_12868/Counterexamples.lean` shows that for every $K \ge 2$ on the fair-coin
  probability space $(\mathrm{Bool}, \top, \mathbb{P})$ with trivial sub-$\sigma$-algebra $\bot$,
  the nonnegative random variable $V_1(\mathrm{true}) = K + 2$, $V_1(\mathrm{false}) = K - 2$
  satisfies $\max(E[V_1 - K \mid \bot], 0) = 0 < 1 = E[\max(V_1 - K, 0) \mid \bot]$.
- **Resolution in Formalization**: `StabilityConvergence.lean` avoids applying conditional Jensen to
  $\max(V_{k+1} - K, 0)$ in the expectation proofs (where $\max(E[V_{k+1}] - K, 0)$ is deterministic)
  and in the bounded-noise pathwise proofs (where $V_{k+1}(\omega) - K$ is evaluated pointwise), and
  isolates the LaSalle deduction when $\hat{V}_k = \max(V_k - K, 0)$ satisfies the supermartingale
  drift bound directly in `ae_bddAbove_of_truncatedLyap_drift` (showing in
  `condExp_truncatedLyap_sub_le_of_bdd_noise` that uniformly bounded noise implies this hypothesis).

### 3. Appendix Intermediate-State Index Typo (`Section 6`)

- **Location**: `main.tex`, `Section 6` (`main.tex:392–440`).
- **Discrepancy**: The appendix expansion writes $\bar{\theta}_{k+1}$ in place of $\bar{\theta}_k$
  from `Algorithm 1` (`main.tex:171–172`) and `Eq. (13)`–`Eq. (14)` (`main.tex:185–186`).
- **Resolution in Formalization**: `Algorithm.lean` and `StepAlgebra.lean` define `thetaBar` at step
  $k$, matching `Algorithm 1` and `Eq. (13)`–`Eq. (14)`.
