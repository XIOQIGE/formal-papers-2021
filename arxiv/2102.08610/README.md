# Formalization of *Smoothed Least-Laxity-First Algorithm for EV Charging*

Lean 4 formalization of Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and
Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Source & Attribution

- **Title**: *Smoothed Least-Laxity-First Algorithm for EV Charging*
- **Author(s)**: Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, Steven H. Low
- **Copyright**: Copyright © 2021 Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, Steven H. Low (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08610 (`arXiv:2102.08610v1`); DOI: https://doi.org/10.1109/TSG.2021.3138615; arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2102_08610` and are
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no extra axioms or unproved hypotheses.

- **Formalized analytical content**: Every mathematical definition, system constraint, online
  algorithm specification (`sLLF` and `EDF`), intermediate lemma, proposition, theorem, corollary,
  extreme-regime argument, matrix power-constraint extension, and Appendix A–C proof in
  `arXiv:2102.08610v1` (20 numbered items plus the online-impossibility argument, minimum-laxity
  optimality remark, Section III-A extreme regimes, Corollary 1 matrix footnote, and Footnote 5
  non-oscillation comparison), together with jointly satisfiable non-vacuity witnesses and
  compiling counterexamples for statement discrepancies (see [Formalization Notes](#formalization-notes)).
- **Empirical evaluations outside proof scope**: Trace-driven simulation benchmarks on the ACN
  (`CAGarage`) and Google (`Google_mtv`, `Google_svl`) charging datasets in Section III-B and
  Section IV (Tables I–II and Figures 1–3 empirical plots) are experimental evaluations rather than
  mathematical theorems; the underlying `EDF` baseline scheduling rule and the two-vehicle
  `LLF` vs. `sLLF` non-oscillation comparison are formalized mathematically.

## Module Map

| Module | Contents & Key Declarations |
| :--- | :--- |
| [`Papers/arxiv_2102_08610.lean`](Papers/arxiv_2102_08610/) | Root export module re-exporting all 12 paper modules. |
| [`Defs.lean`](Papers/arxiv_2102_08610/Defs.lean) | Problem instances `Instance`, set notations (`activeEVs`, `arrivedEVs`, `arrivedInInterval`, `departedOrFinishedEVs`, `unfinishedEVs`), constraints (`RateConstrained`, `PowerConstrained`, `EnergyConstrained`, `StepFeasible`), `IsOfflineFeasible`, and causal `OnlineAlgorithm`. |
| [`Laxity.lean`](Papers/arxiv_2102_08610/Laxity.lean) | Laxity `laxity`, extended laxity `extLaxity` in `WithTop ℝ`, dynamics (`laxity_succ_of_lt_d`), Proposition 1 (`isFeasibleOn_iff_laxity_nonneg`), Corollary 1 (`corollary_feasibility_of_optimization_problem`), and augmented instances `powerAugmented` / `powerRateAugmented`. |
| [`Threshold.lean`](Papers/arxiv_2102_08610/Threshold.lean) | Scalar projection `clampRate`, `stepCap`, `thresholdRate`, IVT existence `exists_threshold`, rate uniqueness `thresholdRate_unique`, and `sLLFThreshold`. |
| [`ValleyFilling.lean`](Papers/arxiv_2102_08610/ValleyFilling.lean) | One-step objective `onlineLaxityObj`, KKT system `OnlineStepKKT`, and Proposition 2 (`proposition_valley_filling`). |
| [`Algorithm.lean`](Papers/arxiv_2102_08610/Algorithm.lean) | Causal algorithm `sLLF`, per-step feasibility `sLLF_stepFeasible`, and Lemma 1 (`lemma_flip_conditions`, `lemma_flip_conditions_extLaxity`). |
| [`Properties.lean`](Papers/arxiv_2102_08610/Properties.lean) | Corollary 2 (`corollary_fairness`, `fairness_maxMin`, `fairness_weightedProportional`, `corollary_fairness_nonvacuous_witness`), `sLLF_maximizes_min_laxity`, online impossibility (`not_exists_universally_feasible_onlineAlgorithm`), and Footnote 5 oscillation comparison (`llfOscillationComparison`). |
| [`Infeasibility.lean`](Papers/arxiv_2102_08610/Infeasibility.lean) | Appendix A earliest negative-laxity time `earliestNegTime`, partition `infeasF`/`infeasS1`/`infeasS2`/`infeasVtilde`, Lemma 2 (`lemma_laxre`), sub-instance `Instance.restrict`, Corollary 4 (`corollary_equ`), and energy deficit bounds Eqs. (28)–(34). |
| [`PowerAugmentation.lean`](Papers/arxiv_2102_08610/PowerAugmentation.lean) | Theorem 1 parameter `thm1Epsilon`, Binet bound `binet_bound`, threshold times `thm1ThresholdTime`, Appendix B Lemma 3 (`lemma_TandD`), and Fibonacci interval bounds. |
| [`PowerRateAugmentation.lean`](Papers/arxiv_2102_08610/PowerRateAugmentation.lean) | Theorem 2 formula `thm2Epsilon`, Appendix C analysis, `thm_achievable_rate`, `thm_achievable_rate_nonneg`, and witness `thm2_nonvacuous_witness`. |
| [`PowerAugmentationTheorems.lean`](Papers/arxiv_2102_08610/PowerAugmentationTheorems.lean) | Theorem 1 (`thm_power_aug_LLF_of_PMax_le_rBarMin`, `thm_power_aug_LLF_of_homogeneous`, `thm_power_aug_LLF`, and closed-form zero-stage repairs `thm_power_aug_LLF_homogeneous_closedForm`, `thm_power_aug_LLF_heterogeneous_closedForm`), Corollary 3 (`corollary_power_aug_LLF`, `corollary_power_aug_LLF_tight`, `corollary_power_aug_LLF_const`), numerical bracket `corollary_power_aug_bound`, and witnesses `thm1_nonvacuous_witness` / `corollary3_nonvacuous_witness`. |
| [`ExtremeCases.lean`](Papers/arxiv_2102_08610/ExtremeCases.lean) | High-power `sLLF` regime (`sLLF_isFeasibleOn_of_sum_rBar_le_P`), low-power `edf` algorithm and feasibility (`edf_isFeasibleOn_of_P_le_rBar`), matrix power constraint Corollary 1 (`corollary_feasibility_matrix`), and witnesses `highPower_nonvacuous_witness`, `edf_nonvacuous_witness`, `matrix_nonvacuous_witness`. |
| [`Errata.lean`](Papers/arxiv_2102_08610/Errata.lean) | Compiling counterexamples on `Instance` verifying every mathematical discrepancy documented in [Formalization Notes](#formalization-notes). |

## Formalization Notes

Formalization uncovered 7 statement discrepancies in `arXiv:2102.08610v1`: sign conventions in the
one-step laxity update and KKT stationarity; omitted `StepFeasible`, arrival, and positive-laxity
guards in Proposition 1, Lemma 1, and Corollary 2; large-$N$, heterogeneous-rate, non-integer, and
Binet floor conditions together with the 9th-decimal rounding in Theorem 1 and Corollary 3 (where,
under homogeneous peak rates $\bar{r}_{\min} = \bar{r}_{\max}$, constant
$(\log_\varphi(\sqrt{5} + 1/2) + 1)$-power feasibility holds for all $N \ge X / P$ via
`corollary_power_aug_LLF_const` while pointwise $\epsilon(N)$-power feasibility requires
$N \le 2 X / P$); and positivity / non-negativity hypotheses in Theorem 2. Every item below
references the exact location in `main.tex`, has a compiling counterexample on genuine `Instance`
objects in [`Errata.lean`](Papers/arxiv_2102_08610/Errata.lean), and is accompanied by its repaired statement in the
corresponding module.

### Summary

| # | Source location | Discrepancy summary | Counterexample in `Errata.lean` |
| :--- | :--- | :--- | :--- |
| 1 | Section II-C, post-Definition 4 display (`main.tex:598-600`) | Sign on $r_i(t)/\bar{r}_i$ in $\ell_i(t+1)$ update | `erratum_laxity_update_sign` |
| 2 | Section II-C, Proposition 1 (`main.tex:613-621`) | Converse requires per-step rate, power, and remaining-demand bounds | `erratum_prop1_reverse_requires_stepFeasible` |
| 3 | Section II-C, KKT Eq. (10) and Eqs. (13)–(15) (`main.tex:667-706`) | Dual multiplier signs reversed in Eq. (10) and unconstrained $v$ | `erratum_kkt_dual_sign`, `erratum_kkt_dual_sign_exp` |
| 4 | Section II-C, Lemma 1 (`main.tex:758-779`) | Quantifies over unarrived EVs ($t < a_j$) | `erratum_lemma1_requires_arrival_bound` |
| 5 | Section II-C, Corollary 2, Eq. (23) (`main.tex:878-889`) | Weighted proportional fairness requires $\ell_i(t+1) > 0$ | `erratum_cor2_weighted_fairness_requires_pos_laxity` |
| 6 | Section III-A-1 & Appendix B, Theorem 1, Corollary 3, Eqs. (42)–(44) (`main.tex:964-992, 1424-1467`) | Large-$N$ negative $\epsilon$, heterogeneous Eq. (42), non-integer spacing, Binet floor gap, and Corollary 3 rounding | `erratum_thm1_large_N_and_heterogeneous`, `corollary_power_aug_bound` |
| 7 | Section III-A-2, Theorem 2 (`main.tex:1026-1034`) | Requires $0 < P_{\min}$ and $0 \le \epsilon$ (or $\max(\epsilon, 0)$) | `erratum_thm2_requires_PMin_pos_and_eps_nonneg` |

---

### 1. Sign in the One-Step Laxity Recurrence (`main.tex:598-600`)

- **Source text (`arXiv:2102.08610v1`)**: Immediately after Definition 4
  (Section II-C), the source states for $t < d_i$:
  $$\ell_i(t+1) = [d_i - (t+1)]^+ - \frac{e_i(t+1)}{\bar{r}_i} = \ell_i(t) - 1 - \frac{r_i(t)}{\bar{r}_i}.$$
- **Formalization note**: Since $e_i(t+1) = e_i(t) - r_i(t)$, subtracting $e_i(t+1)/\bar{r}_i$
  increases laxity by $+r_i(t)/\bar{r}_i$, so $\ell_i(t+1) = \ell_i(t) - 1 + r_i(t)/\bar{r}_i$
  (matching Eq. (20), $\ell_i(t) - 1 \le \ell_i(t+1) \le \ell_i(t)$).
- **Counterexample & repair**: `erratum_laxity_update_sign` (`Errata.lean`) exhibits the feasible
  1-EV trajectory `laxitySignCounterSchedule` on `laxitySignCounterInst` ($T = 2$, $d_0 = 2$,
  $e_0 = 2$, $\bar{r}_0 = 1$, $P \equiv 1$), giving $\ell_0(1) = 0 \ne -2 = \ell_0(0) - 1 -
  r_0(0)/\bar{r}_0$. `Instance.laxity_succ_of_lt_d` (`Laxity.lean`) proves the $+r_i(t)/\bar{r}_i$
  recurrence.

### 2. Converse of the Laxity Feasibility Characterization (`main.tex:613-621`)

- **Source text (`arXiv:2102.08610v1`)**: Proposition 1
  states that an online algorithm $\mathscr{A}$ is feasible on $\mathscr{I}$ if and only if
  $\ell_i(t) \ge 0$ for all $i \in \mathscr{V}$ and $t \in \mathscr{T}$.
- **Formalization note**: Feasibility always implies non-negative laxities, because laxity at
  departure satisfies $\ell_i(d_i) = -e_i(d_i)/\bar{r}_i$. However, non-negative laxities alone only
  ensure $e_i(t) \le 0$ at departure and do not enforce the charging-rate bounds, power bounds, or
  exact energy conservation $\sum_t r_i(t) = e_i$ (an algorithm that overcharges an EV achieves
  strictly positive laxities while violating energy conservation).
- **Counterexample & repair**: `erratum_prop1_reverse_requires_stepFeasible` (`Errata.lean`)
  constructs the offline-feasible 1-EV instance `prop1CounterInst` and causal algorithm
  `overchargeAlg`, which satisfies both `RateConstrained` and `PowerConstrained` as well as
  $\ell_0(t) = 1/2 \ge 0$ for all $t \in \mathscr{T}$ (both real and extended laxity), yet is
  infeasible because $r_0(0) = 2 \ne 1 = e_0$. `OnlineAlgorithm.isFeasibleOn_iff_laxity_nonneg`
  (`Laxity.lean`) establishes the exact equivalence under `Instance.StepFeasible`.

### 3. KKT Stationarity Multiplier Signs (`main.tex:667-706`)

- **Source text (`arXiv:2102.08610v1`)**: For problem Eq. (6),
  Eq. (10) writes the stationarity condition as
  $$f'(\ell_i(t+1)) + \bar{\lambda}_i - \underline{\lambda}_i + v = 0, \qquad i \in \mathscr{V}_t,$$
  with $\underline{\lambda}_i, \bar{\lambda}_i \ge 0$ (Eq. (11)), complementary slackness
  Eq. (12), and no sign constraint on $v$. In deriving Eqs. (13)–(15), the text also pulls
  $-\underline{\lambda}_i$ and $+\hat{\lambda}_i$ (typo for $\bar{\lambda}_i$) linearly outside
  $f'^{-1}(-v)$ with reversed inequality directions, and Eq. (14) writes
  $r_i(t) \in \{0, \min(e_i(t), \bar{r}_i)\}$ rather than the open interior
  $(0, \min(e_i(t), \bar{r}_i))$.
- **Formalization note**: Since $\ell_i(t+1) = \ell_i(t) - 1 + r_i(t)/\bar{r}_i$, differentiating
  the Lagrangian $\sum_i \bar{r}_i f(\ell_i(t+1)) + \sum_i \underline{\lambda}_i r_i(t) + \sum_i
  \bar{\lambda}_i (\min(e_i(t), \bar{r}_i) - r_i(t)) + \mu (P(t) - \sum_i r_i(t))$ with
  $\underline{\lambda}_i, \bar{\lambda}_i, \mu \ge 0$ cancels $\bar{r}_i \cdot (1/\bar{r}_i) = 1$
  and gives $f'(\ell_i(t+1)) - \bar{\lambda}_i + \underline{\lambda}_i - \mu = 0$ (equivalently
  $v = -\mu \le 0$ and reversed signs on $\underline{\lambda}_i, \bar{\lambda}_i$). Applying the
  decreasing inverse $f'^{-1}$ keeps the multipliers inside $f'^{-1}(-v + \bar{\lambda}_i -
  \underline{\lambda}_i)$ rather than outside $f'^{-1}(-v)$: when $r_i(t) = 0$ ($\bar{\lambda}_i
  = 0, \underline{\lambda}_i \ge 0$), $f'^{-1}(-v - \underline{\lambda}_i) \ge f'^{-1}(-v)$,
  and when $r_i(t) = \min(e_i(t), \bar{r}_i)$ ($\underline{\lambda}_i = 0, \bar{\lambda}_i \ge 0$),
  $f'^{-1}(-v + \bar{\lambda}_i) \le f'^{-1}(-v)$. Under the printed signs in Eq. (10), no
  multipliers exist whenever one EV sits at $0$ and another sits at $\min(e_i(t), \bar{r}_i)$ with
  strictly smaller next-step laxity (because $f'$ is strictly decreasing).
- **Counterexample & repair**: `erratum_kkt_dual_sign` (for every strictly concave, strictly
  increasing $C^2$ function $f$) and `erratum_kkt_dual_sign_exp` (with $f(x) = -\exp(-x)$) on
  `kktCounterInst` (`Errata.lean`) prove that the unique `sLLF` threshold solution $r^* = (0, 1)$
  satisfies `OnlineStepKKT` while admitting no multipliers $(\underline{\lambda}, \bar{\lambda}, v)$
  satisfying Eq. (10). `ValleyFilling.lean` proves KKT necessity and sufficiency via `OnlineStepKKT`
  and `Instance.proposition_valley_filling`.

### 4. Arrival Guard in Laxity Persistence (`main.tex:758-779`)

- **Source text (`arXiv:2102.08610v1`)**: Lemma 1 quantifies over
  arbitrary EVs $i, j \in \mathscr{V}$ without requiring EV $j$ to have arrived by time $t$
  ($a_j \le t$). (In the proof at `main.tex:829`, Eq. (22) also writes $\bar{r}_i(t)$
  in place of $\bar{r}_i$.)
- **Formalization note**: If EV $j$ has not yet arrived at time $t$ ($t < a_j$), it receives zero
  rate at step $t$ regardless of its laxity; meanwhile an active EV $i$ ($a_i \le t$) can charge and
  raise $\ell_i(t+1) > \ell_j(t+1)$ from $\ell_i(t) \le \ell_j(t)$ even though $t < d_i, d_j$,
  $e_j(t+1) > 0$, and $r_i(t) \ne 0$. Adding $a_i \le t$ and $a_j \le t$ (or $a_j \le t$ under
  extended laxity in `WithTop ℝ`) is sufficient for Lemma 1 and for Appendix A's application on
  $[\max(a_i, a_j), t_-]$.
- **Counterexample & repair**: `erratum_lemma1_requires_arrival_bound` (`Errata.lean`) exhibits
  `lemma1CounterInst` ($a_0 = 0, a_1 = 1$, $e_0 = 1/2, e_1 = 3/2$), where under `sLLF` at $t = 0$
  both real laxity ($\ell_0(0) = \ell_1(0) = 3/2$) and extended laxity ($\ell_0(0) = 3/2 < +\infty$)
  flip to $\ell_1(1) = 1/2 < 1 = \ell_0(1)$ while violating both cases of Eq. (19).
  `lemma_flip_conditions` and `lemma_flip_conditions_extLaxity` (`Algorithm.lean`) supply the
  guarded statements.

### 5. Positive-Laxity Requirement in Weighted Proportional Fairness (`main.tex:878-889`)

- **Source text (`arXiv:2102.08610v1`)**: Corollary 2, Eq. (23) states
  that any step-feasible rates $\hat{r}(t)$ satisfy
  $$\sum_{i \in \mathscr{V}_t} \bar{r}_i \frac{\hat{\ell}_i(t+1) - \ell_i(t+1)}{\ell_i(t+1)} \le 0$$
  without assuming $\ell_i(t+1) > 0$. (In the derivation at `main.tex:864`, the numerator is also
  written with time index $t$ instead of $t+1$.)
- **Formalization note**: The proof applies concavity to $f(x) = \log(x)$, which requires positive
  next-step laxities $\ell_i(t+1) > 0$ for all $i \in \mathscr{V}_t$. When `sLLF` enters negative
  next-step laxities at an infeasible step, dividing by $\ell_i(t+1) < 0$ reverses the inequality.
- **Counterexample & repair**: `erratum_cor2_weighted_fairness_requires_pos_laxity` (`Errata.lean`)
  tracks `sLLF.run` on the offline-feasible 3-EV instance `cor2CounterInst`, reaching active EVs
  $\{1, 2\}$ at $t = 2$ with $\ell_1(3) = \ell_2(3) = -1/4 \ne 0$; comparing against the feasible
  step $\hat{r} = 0$ gives proportional fairness sum $4 > 0$. `Instance.fairness_weightedProportional`
  and `sLLF_weightedProportional_fair` (`Properties.lean`) include $0 < \ell_i(t+1)$.

### 6. Power Augmentation Hypotheses, Heterogeneous Bounds, and Corollary 3 Constant (`main.tex:964-992, 1424-1467`)

- **Source text (`arXiv:2102.08610v1`)**: Theorem 1 asserts
  $\epsilon$-power feasibility for $\epsilon = \frac{P_{\max}}{P_{\min}}(\log_\varphi(\frac{\sqrt{5}X}
  {NP_{\max}} + \frac{1}{2}) + 2) - 1$ solely from $e_i \le X$ and $|a_i - a_j| > N$. Corollary 3
  assumes constant power $P$ and $N \ge X/P_{\max}$, asserting
  $\epsilon \le \log_\varphi(\sqrt{5} + 1/2) + 1 \approx 3.091639884$. Appendix B derives the
  bound via Eqs. (42)–(44) and Binet inversion (`main.tex:1464-1467`).
- **Formalization notes**:
  1. *Large-$N$ domain guard*: For large $N$, $\epsilon$ becomes negative (though $1 + \epsilon > 0$),
     reducing available power so `sLLF` fails on offline-feasible instances (`thm1LargeNCounterInst`
     with $X=1, N=20, P=1$); Theorem 1 needs a stage lower bound ($2 \le m$ when $P_{\max} \le
     \bar{r}_{\min}$, or $3 \le m \le (1 + \epsilon) P_{\min}/P_{\max}$), and Corollary 3 needs
     $X/P \le N \le 2 X/P$ (when $N > 2X/P$, $\epsilon < 2$).
  2. *Heterogeneous peak rates in Eq. (42)* (`main.tex:1424`): Appendix B writes
     $\frac{m P_{\max}}{\bar{r}_{\max}} - \frac{(m-1) P_{\max}}{\bar{r}_{\min}} \ge
     \frac{P_{\max}}{\bar{r}_{\min}}$, which is strictly false for every $m \ge 1$ whenever
     $\bar{r}_{\min} < \bar{r}_{\max}$. Consequently, retaining the rate-independent power
     augmentation bound of Theorem 1 and Corollary 3 requires homogeneous peak rates
     ($\bar{r}_{\min} = \bar{r}_{\max}$), whereas the general heterogeneous repair replaces
     $N P_{\max}$ with $\bar{r}_{\min}(\lfloor P_{\max} / \bar{r}_{\max} \rfloor N + 1)$.
  3. *Non-integer arrival spacing in Eq. (43)* (`main.tex:1432`) *and Binet floor
     rounding* (`main.tex:1464-1467`): When $P_{\max}/\bar{r}_{\min}$ is non-integer, strictly more
     than $P_{\max}/\bar{r}_{\min}$ arrivals separated by $> N$ only guarantee at least
     $\lfloor P_{\max}/\bar{r}_{\min} \rfloor N + 1$ steps rather than $(P_{\max}/\bar{r}_{\min}) N$
     (`thm1NonIntGapInst`: $12 < 15$). Furthermore, flooring $m = \lfloor (1 + \epsilon) P_{\min} /
     P_{\max} \rfloor$ can drop $f_{m-2}$ below $X/(N P_{\max})$ (e.g., at $X=3, N=2, P=1$,
     $1 + \epsilon \in [4, 5)$, $m = 4$, $f_2 = 1 < 3/2$), and at $m = 3$ the recursion
     $|\hat{T}_2| \ge f_{m-2} |\hat{T}_{m-1}|$ holds non-strictly (`fib_mul_hatT_le_hatT_two`).
  4. *Corollary 3 numerical approximation* (`main.tex:985, 987`): The printed value $3.091639884$
     differs in the ninth decimal place from the true value
     $\log_\varphi(\sqrt{5} + 1/2) + 1 = 3.091639882092252\dots \in (3.091639882, 3.091639883)$.
- **Counterexamples & repairs**: `erratum_thm1_large_N_and_heterogeneous` (`Errata.lean`) verifies
  all algebraic and instance counterexamples above, while `corollary_power_aug_bound`
  (`PowerAugmentationTheorems.lean`) proves the rigorous bracket $(3.091639882, 3.091639883)$.
  `PowerAugmentationTheorems.lean` provides the repaired Theorem 1 declarations
  `thm_power_aug_LLF_of_PMax_le_rBarMin`, `thm_power_aug_LLF_of_homogeneous` (homogeneous
  $\bar{r}_{\min} = \bar{r}_{\max}$ with no integrality restriction), `thm_power_aug_LLF` (general
  heterogeneous bound with $\lfloor P_{\max}/\bar{r}_{\max}\rfloor$), and the closed-form
  floor-safe theorems `thm_power_aug_LLF_homogeneous_closedForm` and
  `thm_power_aug_LLF_heterogeneous_closedForm` (requiring no auxiliary integer stage or Fibonacci
  hypothesis), together with the repaired Corollary 3 declarations `corollary_power_aug_LLF`,
  `corollary_power_aug_LLF_tight`, and `corollary_power_aug_LLF_const` (all three of which require
  homogeneous peak rates `I.rBarMin = I.rBarMax`).

### 7. Non-Negativity Guard in Theorem 2 (`main.tex:1026-1034`)

- **Source text (`arXiv:2102.08610v1`)**: Theorem 2 states
  unconditionally that `sLLF` is $\epsilon$-power+rate feasible for
  $$\epsilon = \max_{i \in \mathscr{V}} \left(\max_{\tau_1, \tau_2 \in [a_i, d_i]}
    \frac{P(\tau_1)}{P(\tau_2)} - \max_{\tau \in [a_i, d_i]} \frac{\bar{r}_i}{P(\tau)}\right).$$
- **Formalization note**: Even under the domain positivity assumption $0 < P_{\min}$ (so the
  ratios $P(\tau_1)/P(\tau_2)$ and $\bar{r}_i/P(\tau)$ are well-defined without division by zero),
  the formula yields $\epsilon < 0$ whenever $\bar{r}_i > \max_{\tau \in [a_i, d_i]} P(\tau)$ for
  every EV $i$ (even while $1 + \epsilon > 0$), shrinking resources below the offline-feasible
  requirement. Thus Theorem 2 requires $0 \le \epsilon$ (or replacing $\epsilon$ by
  $\max(\epsilon, 0)$).
- **Counterexamples & repair**: `erratum_thm2_requires_PMin_pos_and_eps_nonneg` (`Errata.lean`)
  exhibits `thm2NegEpsCounterInst` ($P \equiv 1 > 0$, $\bar{r}_0 = 3/2 > 1$, giving
  $\epsilon = -1/2$ and $1 + \epsilon = 1/2 > 0$, where `sLLF` is power+rate infeasible) and notes
  `thm2ZeroPMinCounterInst` ($P_{\min} = 0$, $P(1) = 0$ on $[a_0, d_0]$) for the positivity domain
  guard. `PowerRateAugmentation.lean` proves `thm_achievable_rate` under $0 < P_{\min}$ and
  $0 \le \epsilon$, `thm_achievable_rate_of_exists_rBar_le` when some EV satisfies
  $\bar{r}_i \le P(\tau)$, and unconditional `thm_achievable_rate_nonneg` for $\max(\epsilon, 0)$
  whenever $0 < P_{\min}$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2102_08610
```
