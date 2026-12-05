# Formalization of *Sensitivity-Based Optimization for Blockchain Selfish Mining* (`arXiv:2111.07070v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1` (2021).

## Formalization Notes

The notes below record the mathematical statement discrepancies identified while formalizing Jing-Yu Ma and Quan-Lin Li, *Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1` (`LiQL-OptimizationBlockchain.tex`), together with the amended Lean statements proved in [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean) and machine-checked counterexamples on honest-majority parameter instances in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_07070/ErrataCounterexamples.lean).

---

### 1. Root-Potential Factor Omitted in Performance Difference and Policy Derivative (Section 4, Eqs. (13)–(15))

- **Compiled source location (`arXiv:2111.07070v1`)**:
  `LiQL-OptimizationBlockchain.tex`, Section 4, Eq. (13) (lines 539–550), Eq. (14) (lines 553–559), and Eq. (15) (lines 568–574).
- **Note**:
  In Lemma 1 (Eq. (12), lines 522–527), Cao's performance difference formula is
  $$\eta^{p'} - \eta^p = \bm{\pi}^{(p')}\left[\left(\mathbf{Q}^{(p')} - \mathbf{Q}^{(p)}\right)\bm{g}^{(p)} + \left(\bm{f}^{(p')} - \bm{f}^{(p)}\right)\right].$$
  When the blockchain-pegged probability changes from $p$ to $p'$ on Part A-1 ($0 \le n_1 \le m - 3$, $n_1 + 2 \le n_2 \le m - 1$), the row of $\mathbf{Q}^{(p')} - \mathbf{Q}^{(p)}$ indexed by $(n_1, n_2)$ has three nonzero entries:
  - $+(p' - p)\mu$ at column $(0, 0)$,
  - $-(p' - p)(\mu - \lambda_2)$ at column $(n_1, n_2)$, and
  - $-(p' - p)\lambda_2$ at column $(n_1, n_2 + 1)$,

  while the reward difference at $(n_1, n_2)$ is $(p' - p) n_2 R \mu$. Consequently, the $(0, 0)$ transition contributes $(p' - p)\mu\, g^{(p)}(0, 0)$, giving the exact identity
  $$\eta^{p'} - \eta^p = (p' - p) \sum_{n_1=0}^{m-3} \sum_{n_2=n_1+2}^{m-1} \pi^{(p')}(n_1, n_2)\left[\mu\, g^{(p)}(0, 0) - (\mu - \lambda_2)g^{(p)}(n_1, n_2) - \lambda_2 g^{(p)}(n_1, n_2 + 1) + n_2 R \mu\right].$$
  Eqs. (13), (14), and (15) in `arXiv:2111.07070v1` write $\mu$ instead of $\mu\, g^{(p)}(0, 0)$ in the bracketed kernel, omitting the factor $g^{(p)}(0, 0)$. The exact difference between the true performance difference and Eq. (13) is
  $$(p' - p)\,\mu\left(g^{(p)}(0, 0) - 1\right) \sum_{(n_1, n_2) \in \text{Part A-1}} \pi^{(p')}(n_1, n_2),$$
  and similarly for the derivative $d\eta^p / dp$ in Eq. (15) with $\pi^{(p)}$ in place of $\pi^{(p')}$. Because $g^{(p)}(0, 0)$ scales linearly with $R$ (and equals $0$ when $R = 0$), the unadjusted expressions generally differ from $\eta^{p'} - \eta^p$ and $d\eta^p / dp$ and can have the opposite sign.
- **Lean counterexamples & structural identities**:
  - `Papers.arxiv_2111_07070.repaired_eq13_sub_paperEq13RHS` and `Papers.arxiv_2111_07070.avgProfitDeriv_sub_paperEq15RHS` in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_07070/ErrataCounterexamples.lean) establish the exact algebraic gap formulas.
  - `Papers.arxiv_2111_07070.refute_paperEq13` and `Papers.arxiv_2111_07070.refute_paperEq14` prove on the honest-majority parameter instance `counterexampleAParams 10 0` ($m = 5$, $\alpha_1 = 6/5$, $\widetilde{\alpha}_2 = 4/5$, $\tau = 1/9$, $\gamma = 1/10$, $\mu = 1/2$, $r_B = 10$, $r_F = 0$, $c_P = c_A = 1/2$) at $p = 0, p' = 1/2$ that $\eta^{1/2} - \eta^0 < 0$ whereas the unadjusted Eq. (13) and Eq. (14) right-hand sides are strictly positive.
  - `Papers.arxiv_2111_07070.refute_paperEq15_and_eq16` proves on `counterexampleAParams 10 0` at $p = 0$ that $d\eta^p / dp|_{p=0} < 0$ whereas the unadjusted Eq. (15) right-hand side is strictly positive.
- **Amended Lean statements**:
  `Papers.arxiv_2111_07070.repaired_eq13_performance_difference`, `Papers.arxiv_2111_07070.repaired_eq13_nested_sum`, `Papers.arxiv_2111_07070.repaired_eq14_difference_quotient`, `Papers.arxiv_2111_07070.hasDerivWithinAt_avgProfit`, and `Papers.arxiv_2111_07070.hasDerivAt_avgProfit` in [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean).

---

### 2. Affine Decomposition Coefficients $\overline{a}$ and $\overline{b}$ in $R$ (Section 4, Eq. (16))

- **Compiled source location (`arXiv:2111.07070v1`)**:
  `LiQL-OptimizationBlockchain.tex`, Section 4, Eq. (16) (lines 582–595).
- **Note**:
  Writing $\bm{g}^{(p)} = R\bm{a} + \bm{b}$ (Eq. (10), line 482) for a Poisson potential $\bm{g}^{(p)}$, the reward vector has the form $\bm{f}^{(p)} = R\bm{f}_{\mathrm{unit}}^{(p)} - C\mathbf{1}$ (Eq. (6), line 421). Because any constant vector $c\mathbf{1}$ satisfies $(\mathbf{Q}^{(p')} - \mathbf{Q}^{(p)})(c\mathbf{1}) = \mathbf{0}$ (verified in `Papers.arxiv_2111_07070.sensitivityKernel_add_const`) and the fundamental-matrix Poisson potential satisfies $\bm{b} = \mathbf{0}$ (`Papers.arxiv_2111_07070.perfPotential_eq_rewardPerBlock_smul`), the true policy derivative is purely linear in $R$:
  $$\frac{d\eta^p}{dp} = R\,\overline{a}_{\mathrm{corr}}(p),$$
  where
  $$\overline{a}_{\mathrm{corr}}(p) = \sum_{n_1=0}^{m-3} \sum_{n_2=n_1+2}^{m-1} \pi^{(p)}(n_1, n_2)\left[\mu\, a_{0,0} - (\mu - \lambda_2)a_{n_1,n_2} - \lambda_2 a_{n_1,n_2+1} + n_2 \mu\right].$$
  In Eq. (16) (lines 582–595), the formula for $\overline{a}$ omits the root term $+\mu\, a_{0,0}$, and the formula for $\overline{b}$ omits $+\mu\, b_{0,0}$ while writing $+\lambda_2 a_{n_1,n_2+1} b_{n_1,n_2+1} + \mu$ in place of $-\lambda_2 b_{n_1,n_2+1}$. Under the normalized potential $\bm{b} = \mathbf{0}$, Eq. (16) evaluates to $R\,\overline{a}_{\mathrm{paper}}(p) + \overline{b}_{\mathrm{paper}}(p)$ with $\overline{b}_{\mathrm{paper}}(p) = \mu \sum_{(n_1,n_2)\in\text{Part A-1}} \pi^{(p)}(n_1, n_2) > 0$ for all $p \in [0, 1)$, whereas the true $R$-independent term is identically $0$.
- **Lean counterexamples & structural identities**:
  - `Papers.arxiv_2111_07070.sensitivityKernel_add_const`, `Papers.arxiv_2111_07070.paperEq16RHS_eq_paperEq15RHS`, and `Papers.arxiv_2111_07070.paperBBar_pos_of_lt_one` in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_07070/ErrataCounterexamples.lean).
  - `Papers.arxiv_2111_07070.refute_paperEq15_and_eq16` proves on `counterexampleAParams 10 0` at $p = 0$ that $d\eta^p/dp|_{p=0} < 0$ whereas `paperEq16RHS P 0 > 0`.
- **Amended Lean statements**:
  `Papers.arxiv_2111_07070.correctedABar`, `Papers.arxiv_2111_07070.avgProfitDeriv_eq_rewardPerBlock_mul`, `Papers.arxiv_2111_07070.unitAvgProfitDeriv`, and `Papers.arxiv_2111_07070.hasDerivAt_unitAvgProfit` in [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean).

---

### 3. Monotonicity and Optimality Threshold Criteria (Section 4, Theorems 2–4)

- **Compiled source location (`arXiv:2111.07070v1`)**:
  `LiQL-OptimizationBlockchain.tex`, Section 4, Theorem 2 (lines 611–615), Theorem 3 (lines 627–632), and Theorem 4 (lines 648–651).
- **Note**:
  In `arXiv:2111.07070v1`, Theorems 2, 3, and 4 deduce global monotonicity, constancy, and boundary optimality of $\eta^p$ on $[0, 1]$ by comparing $R$ against $-\overline{b}/\overline{a}$ from Eq. (16):
  1. **Theorem 2** claims that if $R > -\overline{b}/\overline{a}$, then $\eta^p$ is strictly monotone increasing on $[0, 1]$ and $p^* = 1$. Because Eq. (16) omits $\mu\,a_{0,0}$ and introduces a spurious positive intercept $\overline{b}_{\mathrm{paper}} > 0$, $R > -\overline{b}_{\mathrm{paper}}/\overline{a}_{\mathrm{paper}}$ does not imply $d\eta^p/dp > 0$ on $(0, 1)$, and furthermore $\overline{a}_{\mathrm{corr}}(p)$ can change sign across $p \in (0, 1)$ (so $\eta^p$ need not even be monotone).
  2. **Theorem 3** claims that if $0 \le R < -\overline{b}/\overline{a}$, then $\eta^p$ is strictly monotone decreasing on $[0, 1]$ and $p^* = 0$. When $R > 0$, $d\eta^p/dp = R\,\overline{a}_{\mathrm{corr}}(p)$ can be positive or non-monotone even when $R < -\overline{b}_{\mathrm{paper}}/\overline{a}_{\mathrm{paper}}$; when $R = 0$ (where $0 = R < -\overline{b}_{\mathrm{paper}}(p)/\overline{a}_{\mathrm{paper}}(p)$ holds whenever $\overline{a}_{\mathrm{paper}}(p) < 0$), $d\eta^p/dp = 0$ identically and $\eta^p = -C$ is constant on $[0, 1]$, so $\eta^p$ is neither strictly decreasing nor uniquely maximized at $0$.
  3. **Theorem 4** claims that if $R = -\overline{b}/\overline{a}$, then changing $p$ does not change $\eta^p$. Because $R\,\overline{a}_{\mathrm{corr}}(p) = 0$ holds iff $R = 0$ or $\overline{a}_{\mathrm{corr}}(p) = 0$ rather than at $R = -\overline{b}_{\mathrm{paper}}/\overline{a}_{\mathrm{paper}}$, $\eta^p$ can strictly vary with $p$ at $R = -\overline{b}_{\mathrm{paper}}/\overline{a}_{\mathrm{paper}}$.
  4. In addition, when $\overline{a}_{\mathrm{corr}}(p)$ changes sign on $(0, 1)$ with $R > 0$, $\eta^p$ can attain its global maximum at a strictly interior policy $p^* \in (0, 1)$ satisfying $d\eta^{p^*}/dp = 0$.
- **Lean counterexamples & witnesses**:
  - **Theorem 2 refutations**:
    - `Papers.arxiv_2111_07070.refute_paperTheorem2_nonMonotone` (`counterexampleAParams 30 0`): proves that $R = 30 > -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0)$ holds, yet $\eta^{1/2} < \eta^0$, so $\eta^p$ fails to be strictly monotone increasing on $[0, 1]$.
    - `Papers.arxiv_2111_07070.refute_paperTheorem2_strictAnti_and_optimalZero` (`counterexampleBParams 100 0`, identical to `counterexampleAParams` except $\mu = 1/10$ and $r_B = 100$): proves that $R = 100 > -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0)$ holds, yet $\eta^p$ is strictly decreasing on $[0, 1]$ and uniquely maximized at $p^* = 0$ (counterexample to both strict monotonicity and $p^* = 1$ optimality).
  - **Theorem 3 refutations**:
    - `Papers.arxiv_2111_07070.refute_paperTheorem3_posReward` (`counterexampleAParams 10 0`): proves that $0 \le 10 < -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0)$ holds, yet $\eta^0 < \eta^1$, giving a counterexample to both strict antitonicity and $p^* = 0$ optimality.
    - `Papers.arxiv_2111_07070.refute_paperTheorem3_zeroReward` (`zeroRewardParams`): proves that $0 = R < -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0)$ holds, yet $\eta^p = -19/20$ for all $p \in [0, 1]$, giving a counterexample to strict antitonicity.
  - **Theorem 4 refutation**:
    - `Papers.arxiv_2111_07070.refute_paperTheorem4` (`counterexampleAParams counterexampleAR0 0` with $R = -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0) > 0$): proves that $R = -\overline{b}_{\mathrm{paper}}(0)/\overline{a}_{\mathrm{paper}}(0)$ holds, yet $\eta^{1/2} < \eta^0 < \eta^1$.
  - **Interior global maximizer & repaired non-vacuity witnesses**:
    - `Papers.arxiv_2111_07070.exists_interior_max_avgProfit` certifies a parameter choice `interiorMaxParams` ($m = 7$, $\alpha_1 = 7/6 > 1/6 = \alpha_2$, $\tau = 0$, $\gamma = 5/6$, $\lambda_1 = 1/3$, $\lambda_2 = 1$, $\mu = 15$, $r_B = 1$, $r_F = 0$, $c_P = c_A = 1/2$) whose global maximum on $[0, 1]$ is achieved at a strictly interior point $p^* \in (0, 1)$ with $d\eta^{p^*}/dp = 0$.
    - `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem2`, `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem3`, and `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem4` verify joint satisfiability of all hypotheses and conclusions of the amended Theorems 2, 3, and 4 on concrete honest-majority instances (`IsHonestMajority`).
- **Amended Lean statements**:
  `Papers.arxiv_2111_07070.repaired_theorem2_strictMono_of_deriv_pos`, `Papers.arxiv_2111_07070.repaired_theorem2_of_correctedABar_pos`, `Papers.arxiv_2111_07070.repaired_theorem3_strictAnti_of_deriv_neg`, `Papers.arxiv_2111_07070.repaired_theorem3_of_correctedABar_neg`, `Papers.arxiv_2111_07070.repaired_theorem4_const_of_deriv_zero`, `Papers.arxiv_2111_07070.repaired_theorem4_of_correctedABar_eq_zero`, `Papers.arxiv_2111_07070.repaired_theorem4_of_rewardPerBlock_eq_zero`, and `Papers.arxiv_2111_07070.eq_zero_of_isMaxOn_Ioo_avgProfit` in [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean).

---

### 4. Formalization Notes on Notational Conventions

- **Cost rate symbol in Section 3.3**: In `LiQL-OptimizationBlockchain.tex` (line 402), the dishonest pool cost rate $C = (\widetilde{\alpha}_2 + \gamma)[c_P + c_A(1 + \tau)]$ is typeset as $\widetilde{\alpha}$ without the subscript $2$ introduced in Section 2 (line 176, matching the dishonest power cost $c_P(\widetilde{\alpha}_2 + \gamma)$ on line 188). `SelfishMiningParams.costRate` uses `alpha2Tilde` ($\widetilde{\alpha}_2$).
- **Policy parameter vs. state-dependent pegging probability**: Section 3.1 uses the letter $p$ both for the state-dependent pegging probability in Eq. (1) (line 266) and for the scalar decision parameter $a \in [0, 1]$ on Part A-1. The formalization separates these as `peggingProb m p s` for a scalar parameter `p : ℝ`.
- **Row- vs. column-vector conventions**: `LiQL-OptimizationBlockchain.tex` writes stationary balance equations $\bm{\pi}^{(p)} \mathbf{Q}^{(p)} = \mathbf{0}$ with row vectors $\bm{\pi}^{(p)}$ while writing reward and potential vectors $\bm{f}^{(p)}, \bm{g}^{(p)}$ as column vectors. The formalization represents distributions and potentials as functions `OmegaState m → ℝ` using `Matrix.vecMul` and `Matrix.mulVec` consistently.

## Source & Attribution

- **Title**: *Sensitivity-Based Optimization for Blockchain Selfish Mining*
- **Author(s)**: Jing-Yu Ma, Quan-Lin Li
- **Copyright**: Copyright © 2021 Jing-Yu Ma, Quan-Lin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07070 (`arXiv:2111.07070v1`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Profile

- **Axiom profile**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no imported megatheorems or unproven conjectures.
- **Compiled source coverage**: Covers all compiled mathematical content in `LiQL-OptimizationBlockchain.tex` (through `\end{document}`) and Figures 1–2 inside `namespace Papers.arxiv_2111_07070`, supported by general finite-state continuous-time Markov chain sensitivity and Poisson potential theory in `PaperLib.Probability.MarkovProcess.SensitivityOptimization`.
- **Upfront disclosure on Section 4 repairs**: In `arXiv:2111.07070v1`, the sensitivity formulas in Section 4 (`Eqs. (13)–(16)`) replace the root Poisson performance potential factor $g^{(p)}(0,0)$ by $1$ on transitions $(n_1, n_2) \to (0, 0)$ in Part A-1 (and Eq. (16) additionally includes an extraneous factor in the intercept formula for $\overline{b}$). As a result, the threshold conditions in Theorems 2, 3, and 4 do not hold as stated in `arXiv:2111.07070v1`. This formalization proves the exact repaired sensitivity formulas and monotonicity/optimality criteria (`SensitivityAndOptimality.lean`), certifies non-vacuity and interior-optimality witnesses (`BenchmarkWitnesses.lean`), and provides formal counterexamples on honest-majority parameter instances refuting the unadjusted statements (`ErrataCounterexamples.lean`, detailed in `## Formalization Notes`).

## Module Architecture & Source Correspondence

| Source Reference (`arXiv:2111.07070v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Figure 1 (parameters, rates, costs, honest majority) | [`Model.lean`](Papers/arxiv_2111_07070/Model.lean) | `SelfishMiningParams`, `SelfishMiningParams.alpha2`, `SelfishMiningParams.lambda1`, `SelfishMiningParams.lambda2`, `SelfishMiningParams.rewardPerBlock`, `SelfishMiningParams.costRate`, `SelfishMiningParams.IsHonestMajority`, `intendedDomainParams` |
| Section 3.1, Figure 2, Eqs. (1)–(2) (state space $\bm{\Omega}$, policy $p$, generator $\mathbf{Q}^{(p)}$) | [`Model.lean`](Papers/arxiv_2111_07070/Model.lean) | `OmegaState`, `rootState`, `OmegaLevel`, `omegaSigmaEquiv`, `inPartA1`, `inPartA2`, `inPartB`, `peggingProb`, `offDiagRate`, `generator`, `isMarkovGenerator_generator`, `isIrreducible_offDiagPart_generator`, `isUnichain_uniformizedChain_generator` |
| Section 3.2, Eqs. (3)–(5), Theorem 1 (stationary vector $\bm{\pi}^{(p)}$ & block factorization) | [`Stationary.lean`](Papers/arxiv_2111_07070/Stationary.lean) | `isUnit_ctmcFundamentalShift_generator`, `stationaryDist`, `isProbDist_stationaryDist`, `stationaryDist_vecMul_generator`, `stationaryDist_pos_of_lt_one`, `blockGenerator`, `stepBlockMatrix`, `levelTransitionMatrix`, `theorem1_stationary_block_factorization` |
| Section 3.3, Eqs. (6)–(7) (reward vector $\bm{f}^{(p)}$ & long-run average profit $\eta^p$) | [`Stationary.lean`](Papers/arxiv_2111_07070/Stationary.lean) | `unitRewardVec`, `rewardVec`, `unitAvgProfit`, `avgProfit`, `avgProfit_eq_affine`, `abs_cesaro_avgProfit_sub_le`, `tendsto_cesaro_avgProfit` |
| Section 3.4, Eqs. (8)–(11) (Poisson potential $\bm{g}^{(p)} = R\bm{a} + \bm{b}$ & problem Eq. (11)) | [`Stationary.lean`](Papers/arxiv_2111_07070/Stationary.lean) | `unitPerfPotential`, `perfPotential`, `isNormCTMCPoissonPotential_perfPotential`, `eq_perfPotential_of_isNormCTMCPoissonPotential`, `perfPotential_eq_rewardPerBlock_smul`, `exists_eq_rewardPerBlock_smul_add_const_of_isCTMCPoissonPotential` |
| Section 4, Lemma 1, Eq. (12) (Cao performance difference equation) | [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean) | `rewardSlope`, `unitRewardSlope`, `sensitivityKernel`, `generatorDiff_mulVec_add_rewardDiff`, `lemma1_performance_difference` |
| Section 4, repaired Eqs. (13)–(16) (exact difference, quotient, and derivative $d\eta^p/dp$) | [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean) | `repaired_eq13_performance_difference`, `repaired_eq13_nested_sum`, `repaired_eq14_difference_quotient`, `correctedABar`, `avgProfitDeriv`, `avgProfitDeriv_eq_rewardPerBlock_mul`, `continuousOn_stationaryDist`, `continuousOn_avgProfit`, `hasDerivWithinAt_avgProfit`, `hasDerivAt_avgProfit` |
| Section 4, amended Theorems 2–4 (existence, interior FOC, monotonicity & optimality) | [`SensitivityAndOptimality.lean`](Papers/arxiv_2111_07070/SensitivityAndOptimality.lean) | `exists_isMaxOn_avgProfit`, `eq_zero_of_isMaxOn_Ioo_avgProfit`, `repaired_theorem2_strictMono_of_deriv_pos`, `repaired_theorem2_of_correctedABar_pos`, `repaired_theorem3_strictAnti_of_deriv_neg`, `repaired_theorem3_of_correctedABar_neg`, `repaired_theorem4_const_of_deriv_zero`, `repaired_theorem4_of_correctedABar_eq_zero`, `zeroRewardParams` |
| Exact rational & degree-6 Bernstein polynomial sign verification on `[0, 1]` | [`CertificateEngine.lean`](Papers/arxiv_2111_07070/CertificateEngine.lean) | `qRateRat`, `checkStationaryRat`, `checkUnitPotentialRat`, `stationaryDist_eq_of_checkStationaryRat`, `unitPerfPotential_eq_of_checkUnitPotentialRat`, `correctedABar_eq_of_checkUnitPotentialRat`, `checkPolyStationarySign`, `correctedABar_pos_of_checkPolyStationarySign`, `correctedABar_neg_of_checkPolyStationarySign` |
| Certified benchmark regimes and stationary/potential tables | [`BenchmarkWitnesses.lean`](Papers/arxiv_2111_07070/BenchmarkWitnesses.lean) | `counterexampleAParams`, `counterexampleBParams`, `strictMonoParams`, `interiorMaxParams`, `correctedABar_neg_counterexampleBParams`, `correctedABar_pos_strictMonoParams` |
| Section 4 statement discrepancies, structural gap identities, refutations & non-vacuity witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2111_07070/ErrataCounterexamples.lean) | `paperEq13RHS`, `paperEq14RHS`, `paperEq15RHS`, `paperABar`, `paperBBar`, `paperEq16RHS`, `repaired_eq13_sub_paperEq13RHS`, `avgProfitDeriv_sub_paperEq15RHS`, `paperBBar_pos_of_lt_one`, `refute_paperEq13`, `refute_paperEq14`, `refute_paperEq15_and_eq16`, `refute_paperTheorem2_nonMonotone`, `refute_paperTheorem2_strictAnti_and_optimalZero`, `refute_paperTheorem3_posReward`, `refute_paperTheorem3_zeroReward`, `refute_paperTheorem4`, `nonvacuity_repairedTheorem2`, `nonvacuity_repairedTheorem3`, `nonvacuity_repairedTheorem4`, `exists_interior_max_avgProfit` |

## Verification Commands

```bash
lake build PaperLib.Probability.MarkovProcess.SensitivityOptimization
lake exe runLinter --no-build PaperLib.Probability.MarkovProcess.SensitivityOptimization
lake exe module-system 'Papers.arxiv_2111_07070' PaperLib.Probability.MarkovProcess.SensitivityOptimization
lake exe axioms --module 'Papers.arxiv_2111_07070'
```
