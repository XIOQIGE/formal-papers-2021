# Random walks with asymmetric time delays (`arXiv:2104.05342v1`)

Lean 4 formalization of Kamil Łopuszański and Jacek Miękisz, *"Random walks with asymmetric time
delays"*, `arXiv:2104.05342` (`v1`), *Phys. Rev. E* **105**, 064131 (2022). All definitions,
statements, and proofs are formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four minor mathematical statement discrepancies and numerical rounding notes
identified while formalizing Kamil Łopuszański and Jacek Miękisz, *"Random walks with asymmetric
time delays"*, `arXiv:2104.05342` (`v1`), `timedelaysprl0204.tex`.
Each item is accompanied by a machine-checked counterexample or exact calculation in the Lean 4
development.

### 1. Spatial Anti-Symmetry Condition in Deterministic Dynamics

- **Source location:** Section *Deterministic dynamics with time delays*, paragraphs 1 and 3–5
  (`timedelaysprl0204.tex`, lines 61–89).
- **Source statement:** The text assumes that $f_A$ is decreasing on $\mathbb{Z}$, $f_B$ is
  increasing on $\mathbb{Z}$, $f_A(0) = f_B(0)$, $f_A > f_B$ on $(-\infty, 0)$, and $f_A < f_B$ on
  $(0, \infty)$, and deduces that $T \cap \Omega$ (where $T = \{(m, n) \in \mathbb{Z}^2 : |m + n| \le 1\}$
  and $\Omega = \{(m, n) \in \mathbb{Z}^2 : |m - n| \le \tau\}$) is invariant and that every
  one-step transition $(i, j) \to (k, l)$ on $T$ satisfies $l = -i$.
- **Discrepancy and formalization:** Without spatial anti-symmetry $f_B(x) = f_A(-x)$, the sign
  of $f_A(m) - f_B(n)$ need not agree with the sign of $-(m + n)$ away from the origin. For
  instance, with $\tau = 2$, $f_A(x) = -x$ for $x \le 0$ and $f_A(x) = -10x$ for $x > 0$,
  $f_B(x) = x$, and initial history $(1, 0, -1)$, the pair $(x(0), x(2)) = (1, -1)$ lies in
  $T \cap \Omega$, yet $f_A(1) - f_B(-1) = -9 < 0$, so $x(3) = -2 \ne -x(0)$ and
  $(x(1), x(3)) = (0, -2) \notin T$. Strengthening the fitness hypothesis to
  `IsAntiSymmetricFitness fA fB` (`StrictAnti fA ∧ ∀ x, fB x = fA (-x)`, which holds for the smooth
  hyperbolic-tangent model `smoothFitnessA`/`smoothFitnessB` at $d = 0$, though not for the
  step-function model since `stepFitnessA 0` is constant on $(-\infty, 0]$ and hence not
  `StrictAnti`) makes $f_A(m) - f_B(n)$ share the sign of $-(m + n)$ everywhere and restores every
  invariance, symmetry, and zero-mean theorem (`Deterministic.lean`,
  `counterexample_asymmetric_not_invariant`, `invariantStrip_invariant`,
  `invariantStrip_attracting`, `detTraj_cycle_mean_zero`).

### 2. Cycle Amplitude for Small One-Sided Initial Histories

- **Source location:** Section *Deterministic dynamics with time delays*, paragraph 2
  (`timedelaysprl0204.tex`, line 67).
- **Source statement:** The text states that starting with initial conditions entirely on the
  right or on the left of the origin develops in finitely many steps a cycle of period $2\tau + 2$
  and amplitude $\lceil \tau / 2 \rceil$.
- **Discrepancy and formalization:** Any one-sided initial history enters a $(2\tau + 2)$-periodic
  cycle whose amplitude is bounded above by $\lceil \tau / 2 \rceil$
  (`detTraj_one_sided_period_and_bound`). However, if all initial positions satisfy
  $0 < |x(t)| < \lceil \tau / 2 \rceil$ (for example, $\tau = 3$ with constant initial history
  $(1, 1, 1, 1)$), the trajectory enters a cycle of amplitude strictly less than $\lceil \tau / 2 \rceil$.
  Requiring $|x(t)| \ge \lceil \tau / 2 \rceil$ across the initial one-sided history guarantees that
  the resulting periodic cycle attains exact amplitude $\lceil \tau / 2 \rceil$
  (`Deterministic.lean`, `detTraj_one_sided_cycle_amplitude`).

### 3. Delay Range for Invariance of $S' = \{-(d + 1), \ldots, d + \tau + 1\}$

- **Source location:** Section *Analytical results* (`timedelaysprl0204.tex`, line 191).
- **Source statement:** For $d > 0$, the text states that $S' = \{-(d + 1), \ldots, d + \tau + 1\}$
  is the invariant and attracting state space of the step-function dynamics at $\omega = 1$.
- **Discrepancy and formalization:** When $x(t) = -(d + 1)$ and $\tau > 2d + 1$, the delayed state
  $x(t - \tau)$ can satisfy $x(t - \tau) > d$, giving $f_A(x(t - \tau)) = 0 = f_B(x(t))$ and hence
  left-step probability $p_- = 1/2 > 0$ into $-(d + 2) \notin S'$. Explicitly, at $d = 1$ and
  $\tau = 4$, the valid history $(2, 1, 0, -1, -2)$ lies inside $S' = \{-2, \ldots, 6\}$ yet
  transitions to $(1, 0, -1, -2, -3)$ with probability $1/2$
  (`StepModel.lean`, `reducedStateSet_not_invariant_of_large_delay`). For all $d \ge 0$ and
  $\tau \le 2d + 1$ (in particular, for $\tau = 1$ and all $d \ge 0$), $S'$ is strictly closed
  under transitions (`reducedHistorySet_closed`); for general $\tau \ge 0$ and $d \ge 0$, the
  exact invariant interval is $\{-\max(d + 1, \tau - d), \ldots, d + \tau + 1\}$
  (`generalInvariantBox_closed`).

### 4. Numerical Rounding at $d = 2, \tau = 1$ and Boundary Rational Values at $d = -1, 0$

- **Source location:** Section *Analytical results* (`timedelaysprl0204.tex`, line 204 and Eq. (6),
  lines 212–213).
- **Source statement:**
  1. For $d = 2$ and $\tau = 1$, line 204 reports $\mu = -0.07$.
  2. For $\tau = 1$, Eq. (6) lists $\mu(-1) = -1/16$ and $\mu(0) = 1/13$, alongside
     $\mu(d) = (2d + 3)/(16d + 2)$ for $d < -1$ and $\mu(d) = (1 - 2d)/(16d + 14)$ for $d > 0$.
- **Discrepancy and formalization:**
  1. At $d = 2, \tau = 1$, the unique stationary distribution on $S' = \{-3, \ldots, 4\}$ has
     probabilities $(4/46, 8/46, 8/46, 8/46, 8/46, 6/46, 3/46, 1/46)$ (`stationaryMarginal_d2_values`),
     giving exact expectation $\mu(2) = -3/46 \approx -0.06522$ (`expectedPosition_tau1_d2`), which
     rounds to $-0.07$ to two decimal places (`expectedPosition_tau1_d2_approx`).
  2. While the formulas for $d < -1$ and $d > 0$ in Eq. (6) are exact
     (`expectedPosition_tau1_of_lt_neg_one`, `expectedPosition_tau1_of_pos`), exact summation of
     the unique stationary distribution of the Markov chain at $d = -1$ and $d = 0$ yields
     $\mu(-1) = -1/14$ (`expectedPosition_tau1_neg_one`) and $\mu(0) = 1/14$
     (`expectedPosition_tau1_zero`), rather than $-1/16$ and $1/13$. These exact values satisfy the
     spatial reflection symmetry $\mu(-d - 1) = -\mu(d)$ (`expectedPosition_tau1_neg_sub_one`) and
     coincide with the Monte Carlo simulation points plotted at $d = -1$ and $d = 0$ in Fig. 7.

## Source & Attribution

- **Title:** Random walks with asymmetric time delays
- **Authors:** Kamil Łopuszański, Jacek Miękisz
- **Copyright:** Copyright © 2021 Kamil Łopuszański and Jacek Miękisz (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2104.05342 (`arXiv:2104.05342`, `v1`; published in *Phys. Rev. E* **105**, 064131 (2022), DOI: https://doi.org/10.1103/PhysRevE.105.064131)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided without warranties as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** This Lean 4 formalization and accompanying documentation (`README.md`) are an AI-generated work adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every analytical definition, equation, proposition, and theorem in
`timedelaysprl0204.tex` (`arXiv:2104.05342v1`), including the
deterministic phase-portrait analysis (Section *Deterministic dynamics with time delays* and Fig. 1),
the higher-order Markov chain formulation and smooth hyperbolic-tangent fitness model (Section
*Stochastic dynamics with time delays*), and the exact stationary distribution and expected position
formulas for the step-function model (Section *Analytical results* and the qualitative claims in
the Abstract and Discussion). Monte Carlo simulation plots (Figs. 2–5 and the empirical data points
plotted in Fig. 7) are numerical experiments rather than analytical theorems and are outside the
scope of deductive proof.

## Module Structure

All declarations live in `namespace Papers.arxiv_2104_05342` and are re-exported by
[`Papers/arxiv_2104_05342.lean`](Papers/arxiv_2104_05342/):

- **[`Deterministic.lean`](Papers/arxiv_2104_05342/Deterministic.lean)** — Deterministic delayed dynamics on `ℤ`:
  - `detStep`, `IsValidHistory`, `detTraj`: deterministic update rule, nearest-neighbor initial
    histories, and recursive trajectories.
  - `phaseSpace` (`Ω = {(m, n) ∈ ℤ² | |m - n| ≤ τ}`), `invariantStrip` (`T = {(m, n) ∈ ℤ² | |m + n| ≤ 1}`),
    and `IsAntiSymmetricFitness`.
  - `detTraj_zero_stationary`, `detTraj_unique_stationary`: uniqueness of `0` as a stationary state.
  - `detTraj_unit_cycle_right`, `detTraj_unit_cycle_left`: immediate amplitude-`1`, period-`(2τ + 2)`
    cycles from single-step perturbations of `0`.
  - `detTraj_one_sided_period_and_bound`, `detTraj_one_sided_cycle_amplitude`: convergence of
    one-sided initial histories to `(2τ + 2)`-periodic cycles bounded by `⌈τ / 2⌉` and attaining
    amplitude `⌈τ / 2⌉` when initialized at distance at least `⌈τ / 2⌉`.
  - `invariantStrip_step_snd_eq_neg`, `invariantStrip_invariant`, `invariantStrip_attracting`,
    `detTraj_half_period_antisymm`, `detTraj_period_dvd`, `detTraj_cycle_mean_zero`: global
    attraction and invariance of `T ∩ Ω`, half-period anti-symmetry `x(t + τ + 1) = -x(t)`,
    period dividing `2τ + 2`, and zero cycle mean.
  - `counterexample_asymmetric_not_invariant`: counterexample demonstrating why spatial
    anti-symmetry `f_B(x) = f_A(-x)` is needed for invariance of `T ∩ Ω`.
- **[`StochasticModel.lean`](Papers/arxiv_2104_05342/StochasticModel.lean)** — Higher-order Markov chain and smooth fitness model:
  - `History τ`: consistent nearest-neighbor histories `(x(t - τ), ..., x(t))` of length `τ + 1`.
  - `stepRight`, `stepLeft`, `rightProb`, `leftProb` (Eq. (2)): history shifts and transition
    probabilities `p₊(x(t)) = 1/2 + ω (f_A(x(t - τ)) - f_B(x(t))) / 2`.
  - `smoothFitnessA`, `smoothFitnessB` (Eqs. (3a)–(3b)): hyperbolic-tangent fitness functions,
    `(0, 1)` bounds, spatial reflection symmetry, and strict monotonicity.
  - `historyKernel`, `historyChainLaw`, `stateMarginal`, `expectedPosition`: Markov kernel and path
    law on `History τ`, physical-state marginal `π`, total-probability singleton decomposition, and
    zero expected position for reflection-symmetric distributions at `τ = 0` (`zero_delay_symmetric_expectedPosition_zero`).
- **[`StepModel.lean`](Papers/arxiv_2104_05342/StepModel.lean)** — Step-function fitness model at `ω = 1`:
  - `stepFitnessA`, `stepFitnessB` (Eqs. (4a)–(4b)), `stepRightProb`, `stepLeftProb`,
    `stepHistoryKernel`: indicator fitness functions and `{0, 1/2, 1}`-valued transition probabilities.
  - `negHistory`, `stepHistoryKernel_invariant_map_negHistory`,
    `expectedPosition_stateMarginal_map_negHistory`: exact spatial reflection symmetry under
    `(d, x) ↦ (-d - 1, -x)` for all `d : ℤ` and `τ : ℕ`.
  - `reducedStateSet`, `reducedHistorySet`, `generalInvariantBox`: invariance of
    `S' = {-(d + 1), ..., d + τ + 1}` for `0 ≤ d` and `τ ≤ 2d + 1` (`reducedHistorySet_closed`),
    general invariant box `{-max (d + 1) (τ - d), ..., d + τ + 1}` (`generalInvariantBox_closed`),
    and counterexample `reducedStateSet_not_invariant_of_large_delay` for `τ > 2d + 1`.
- **[`TauOneStationary.lean`](Papers/arxiv_2104_05342/TauOneStationary.lean)** — Stationary history distribution at `τ = 1`:
  - `histRight`, `histLeft`, `histSame`, `history_tau1_cases`: classification of length-`2` histories.
  - `stateMarginal_tau1_eq_add`, `stateMarginal_tau1_boundary_left`,
    `stateMarginal_tau1_boundary_right`: total-probability relations between `π` and `π^h` (Eqs. (5a)–(5c)).
  - `stationaryHistoryWeight`, `stationaryHistoryMeasure`, `stationaryHistoryMeasure_isProbability`,
    `stationaryHistoryMeasure_invariant`: closed-form stationary distribution `π^h` on `History 1`
    for every `d : ℤ`.
- **[`TauOneUniqueness.lean`](Papers/arxiv_2104_05342/TauOneUniqueness.lean)** — Global uniqueness of the stationary distribution at `τ = 1`:
  - `stationaryHistoryMeasure_unique`: uniqueness of `stationaryHistoryMeasure d` among all
    invariant probability measures of `stepHistoryKernel d 1` on `History 1` for every `d : ℤ`.
- **[`AnalyticalResults.lean`](Papers/arxiv_2104_05342/AnalyticalResults.lean)** — Exact mean position formulas and qualitative properties at `τ = 1`:
  - `stationaryMarginal_d2_values`, `expectedPosition_tau1_d2`, `expectedPosition_tau1_d2_approx`:
    exact stationary marginal `π` on `S' = {-3, ..., 4}` for `d = 2, τ = 1`, exact mean
    `μ(2) = -3 / 46`, and two-decimal agreement `|μ(2) - (-0.07)| < 0.005`.
  - `expectedPosition_tau1_of_lt_neg_one`, `expectedPosition_tau1_neg_one`,
    `expectedPosition_tau1_zero`, `expectedPosition_tau1_of_pos`: closed-form analytical formula
    for `μ(d)` across all `d : ℤ` (Eq. (6)).
  - `expectedPosition_tau1_neg_sub_one`, `expectedPosition_tau1_neg_of_pos`,
    `expectedPosition_tau1_pos_of_lt_neg_one`, `expectedPosition_tau1_strictAnti_pos`,
    `expectedPosition_tau1_strictAnti_neg`: reflection sign reversal and strict monotonicity in `d`.

## Source Notes

See `## Formalization Notes` for four minor statement discrepancies and numerical rounding notes
discovered and resolved during formalization.
