# Formalization of `arXiv:2102.10424` (GIST, ICML 2022)

## Source & Attribution

- **Title**: *GIST: Distributed Training for Large-Scale Graph Convolutional Networks*
- **Author(s)**: Cameron R. Wolfe, Jingkang Yang, Fangshuo Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis
- **Copyright**: Copyright © 2022 Cameron R. Wolfe, Jingkang Yang, Fangshuo Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10424 (`arXiv:2102.10424`, ICML 2022 revision, updated 2022-03-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This package formalizes the mathematical architecture, distributed training dynamics, spectral kernel analysis, concentration bounds, and convergence theory of **GIST** (*Graph Independent Subnetwork Training*) from `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14).

All definitions, properties, lemmas, and theorems are formalized inside `namespace Papers.arxiv_2102_10424` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.invSqrtDegMatrix`, `SimpleGraph.normLapMatrix`, `EuclideanSpace ℝ (Fin d)`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.IsHermitian.minEigenvalue`, `Real.relu`, `ProbabilityTheory.stdGaussian`, `TauCeti.Probability.rademacherMeasure`). Experimental/benchmark sections (Section 5 and Appendices A–B) contain empirical evaluations rather than mathematical theorems and are out of formalization scope.

During formalization, five mathematical discrepancies were identified in `example_paper.tex` (including a failure of Lemma 5 due to correlation between Rademacher weights $\mathbf{a}$ and local gradient iterates). For each discrepancy, we prove an explicit counterexample under all standing hypotheses in `ErrataCounterexamples.lean` and establish the sharp repaired statements—including a full repair of Theorems 1 & 2 via NTK Duhamel contraction that bypasses Lemma 5. See [Formalization Notes](#formalization-notes) for complete details.

---

## Module Structure

| Module | Contents |
|---|---|
| [`Papers/arxiv-2102.10424.lean`](Papers/arxiv_2102_10424/) | Top-level public export umbrella. |
| [`Defs.lean`](Papers/arxiv_2102_10424/Defs.lean) | Normalized aggregation matrix `aggMatrix`, `aggSquaredL11`, `transformedFeature`, multi-layer GCN and `GIST` algorithm (Algorithm 1), one-hidden-layer dynamics (Equation (3)), assumptions (Assumptions 1–4 and Property 2), NTK/GIST-K kernels (`hInf`, `hInfWritten`, `gistKInf`, `hSub`, `gistKSub`), `gistMeasure`, and `KernelGoodEvent`. |
| [`GraphAndFeatures.lean`](Papers/arxiv_2102_10424/GraphAndFeatures.lean) | Multi-layer sub-GCN masking/submatrix equivalence and `subAggWeights` identities, one-hidden-layer mask and trajectory-freezing identities, `[0, 2]` spectral enclosure of `\bar{\mathbf{A}}`, Property 1, and linear-independence sufficiency for Property 2. |
| [`KernelSpectrum.lean`](Papers/arxiv_2102_10424/KernelSpectrum.lean) | Symmetry, PSD, strict positive definiteness of `hInf` and `gistKInf`, repaired congruence lower bound `\lambda_{\min}(\mathbf{H}^\infty)\lambda_{\min}(\bar{\mathbf{A}})^2 \le \lambda_0`, and upper bound `\lambda_0 \le 2/m`. |
| [`ProbConcentration.lean`](Papers/arxiv_2102_10424/ProbConcentration.lean) | Coordinate marginals and independence under `gistMeasure`, initialization Frobenius tail bound, Lemma 6, Hoeffding concentration of `hSub`, Gaussian slab anti-concentration, and multiplicative Chernoff bounds for `KernelGoodEvent`. |
| [`GistKernelPD.lean`](Papers/arxiv_2102_10424/GistKernelPD.lean) | Symmetry/measurability of `KernelGoodEvent`, kernel perturbation bounds, and repaired Lemma 1. |
| [`LocalConvergence.lean`](Papers/arxiv_2102_10424/LocalConvergence.lean) | Repaired gradient norm bound (`norm_gistGrad_le`), flip-neuron decomposition, one-step local contraction (`gistLoss_step_le`), deterministic Lemma 2 (`gistLocalTrajectory_converge`), and one-step NTK Duhamel residual bound (`norm_duhamel_step_residual_le`). |
| [`GlobalStepAndVariance.lean`](Papers/arxiv_2102_10424/GlobalStepAndVariance.lean) | Lemma 3 (`global_error_decompose`), Lemma 4 (`subnetwork_deviation`), conditional mask variance bound, and `ζ`-step NTK Duhamel contraction (`norm_sq_gcnOneLayerPred_succ_sub_le`). |
| [`GlobalEvents.lean`](Papers/arxiv_2102_10424/GlobalEvents.lean) | Explicit width/error thresholds (`gistWidthThreshold`, `gistSteadyConst`), `gistPrefixGoodEvent`, `gistGoodEvent`, mask-patching invariance, measurability, and deterministic prefix trajectory invariants. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2102_10424/ErrataCounterexamples.lean) | Reusable `K_3` joint non-vacuity witness (`k3_standing_assumptions_hold`) and formal counterexamples for Errata 1–5 (`hInfWritten_ne_integral_hSub`, `minEigenvalue_gistKInf_lt_minEigenvalue_hInf_mul_minEigenvalue_aggMatrix`, `dataBounded_not_implies_transformedNonParallel`, `gistGrad_norm_gt_sqrt_n_div_d1`, `lemma5_crossTerm_integral_ne_zero`, `not_error_term_bound_literal`). |
| [`GlobalConvergence.lean`](Papers/arxiv_2102_10424/GlobalConvergence.lean) | High-probability bound for `gistGoodEvent` (`gistMeasure_gistGoodEvent_compl_le`), repaired Theorems 1 & 2 (`main_gist_conv_of_width`, `main_gist_conv`, `main_gist_conv_of_nontrivial`), probabilistic Lemma 2 (`local_converge`), and concrete `K_3` joint non-vacuity witness (`main_gist_conv_nonvacuous`). |

---

## Source-to-Lean Correspondence

| Paper Item (`example_paper.tex`) | Lean Declaration (`Papers.arxiv_2102_10424.*`) | Status |
|---|---|---|
| Algorithm 1 (L235–254), Equations (1)–(2) | `gcnForward`, `subGCNWeights`, `subGCNForward`, `subAggWeights`, `gistEpoch`, `gistAlgorithm`, `subGCNForward_eq_subGCNSubmatrixForward` | Faithful |
| 1-hidden-layer GIST (Equation (3), L1084–1135) | `gcnOneLayerRaw`, `gcnOneLayerPred`, `subGcnPred`, `gistLoss`, `gistGrad`, `gistLocalTrajectory`, `gistGlobalIter`, `gistLocalIter` | Faithful |
| `\bar{\mathbf{A}}` spectrum (Equation (4), L1140–1154) | `aggMatrix`, `posSemidef_aggMatrix`, `maxEigenvalue_aggMatrix_le_two`, `maxEigenvalue_aggMatrix_eq_two_of_adj`, `l2_opNorm_aggMatrix_le_two` | Faithful |
| Assumptions 1–4 (L418–421, L1157–1181) | `AggMatrixNonzeroMinEig`, `BalancedDegree`, `DataBounded` | Faithful (see Erratum 3) |
| Property 1 (L1164–1167, L1405–1420) | `transformedFeature_norm_le_one` | Faithful |
| Property 2 (L1183–1186) | `TransformedNonParallel`, `transformedNonParallel_of_linearIndependent`, `dataBounded_not_implies_transformedNonParallel` | Repaired (Erratum 3) |
| NTK / `GIST-K` positivity (L1204–1220) | `hInf`, `gistKInf`, `posDef_hInf`, `posDef_gistKInf`, `minEigenvalue_hInf_mul_sq_le_minEigenvalue_gistKInf` | Repaired (Errata 1, 2) |
| Lemma 1 (L1223–1229, L1423–1437) | `pd_gistk_kernelGoodEvent`, `pd_gistk`, `pd_gistk_of_nontrivial` | Repaired (Erratum 4) |
| Lemma 2, Equation (5) (L1231–1251, L1440–1554) | `gistLocalTrajectory_converge`, `local_converge` | Repaired (Erratum 4) |
| Lemma 3 (L1265–1271) | `global_error_decompose` | Faithful |
| Lemma 4 (L1272–1278) | `subnetwork_deviation` | Faithful |
| Lemma 5 (L1316–1323, L1556–1637) | `lemma5_crossTerm_integral_ne_zero`, `not_error_term_bound_literal` (refuted); bypassed via `norm_duhamel_zeta_residual_le`, `norm_sq_gcnOneLayerPred_succ_sub_le` | Refuted & bypassed (Erratum 5) |
| Lemma 6 (L1384–1390, L1639–1658) | `init_error_bound` | Faithful |
| Theorems 1 & 2 (L424–434, L1191–1200, L1253–1402) | `main_gist_conv_of_width`, `main_gist_conv`, `main_gist_conv_of_nontrivial`, `main_gist_conv_nonvacuous` | Repaired (Errata 1–5) |

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source
`example_paper.tex` of
Cameron R. Wolfe, Jingkang Yang, Fangshuo Liao, Arindam Chowdhury, Chen Dun, Artun Bayer,
Santiago Segarra, and Anastasios Kyrillidis,
*GIST: Distributed Training for Large-Scale Graph Convolutional Networks* (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14).
Every nontrivial mathematical discrepancy below is backed by a compiling, zero-`sorry` Lean 4
counterexample on the paper's actual carriers under all standing hypotheses in
`Papers/arxiv-2102.10424/ErrataCounterexamples.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the sharp repaired statements proved across
`Papers/arxiv-2102.10424/`.

---

### Erratum 1: Spurious `1 / d_1` factor in the infinite-width NTK matrix `\mathbf{H}^\infty`

- **Location**: Appendix C.4 (`example_paper.tex:1206`, ICML 2022 / `arXiv:2102.10424`).
- **Source statement**: The paper defines
  $$\mathbf{H}^\infty_{ij} = \frac{1}{d_1 m}\langle\hat{\mathbf{x}}_i,\hat{\mathbf{x}}_j\rangle \mathbb{E}_{\boldsymbol{\theta}\sim\mathcal{N}(0,\mathbf{I})}\bigl[\mathbb{I}\{\langle\hat{\mathbf{x}}_i,\boldsymbol{\theta}\rangle \ge 0,\;\langle\hat{\mathbf{x}}_j,\boldsymbol{\theta}\rangle \ge 0\}\bigr],$$
  while defining the finite-width subnetwork Gram matrix (`example_paper.tex:1219`) by
  $$\mathbf{H}^{(j)}(t,t',k)_{ij} = \frac{1}{d_1}\langle\hat{\mathbf{x}}_i,\hat{\mathbf{x}}_j\rangle \sum_{r=1}^{d_1}\mathcal{M}_{t,r}^{(j)}\mathbb{I}\{\langle\hat{\mathbf{x}}_i,\boldsymbol{\theta}_{t',k,r}^{(j)}\rangle \ge 0,\;\langle\hat{\mathbf{x}}_j,\boldsymbol{\theta}_{t',k,r}^{(j)}\rangle \ge 0\}.$$
- **Discrepancy**: Because the $d_1$ identically distributed summands in $\mathbf{H}^{(j)}(t,0,0)$ are averaged by $1/d_1$, the true expectation is independent of $d_1$ and equals
  $$\frac{1}{m}\langle\hat{\mathbf{x}}_i,\hat{\mathbf{x}}_j\rangle \mathbb{E}_{\boldsymbol{\theta}\sim\mathcal{N}(0,\mathbf{I})}\bigl[\mathbb{I}\{\langle\hat{\mathbf{x}}_i,\boldsymbol{\theta}\rangle \ge 0,\;\langle\hat{\mathbf{x}}_j,\boldsymbol{\theta}\rangle \ge 0\}\bigr].$$
  With the extra $1/d_1$ factor, $\mathbb{E}[\mathbf{H}^{(j)}(t,0,0)] \neq \mathbf{H}^\infty$ for every $d_1 \ge 2$, and $\lambda_0$ would scale as $1/d_1$, breaking the Hoeffding concentration bound at `example_paper.tex:1426`.
- **Formal counterexample & repair**: `Papers.arxiv_2102_10424.hInfWritten_ne_integral_hSub` (`ErrataCounterexamples.lean`) proves on the $K_3$ witness ($d_1 = 2$, $m = 2$, $T = 1$, satisfying all standing assumptions via `k3_standing_assumptions_hold`) that `hInfWritten k3Graph 2 2 k3X 0 0 ≠ ∫ ω, hSub ...`, whereas `integral_hSub_eq_hInf` proves exact unbiasedness of the repaired `hInf` (without $1/d_1$) for all $d_1, m > 0$.

---

### Erratum 2: Missing square on `\lambda_{\min}(\bar{\mathbf{A}})` in the `\lambda_0` lower bound

- **Location**: Appendix C.4 (`example_paper.tex:1212`, ICML 2022 / `arXiv:2102.10424`).
- **Source statement**: From $\mathbf{G}^\infty = \bar{\mathbf{A}}\mathbf{H}^\infty\bar{\mathbf{A}}$ and positive definiteness of $\bar{\mathbf{A}}$ and $\mathbf{H}^\infty$, the paper claims $\lambda_0 \ge \lambda_{\min}(\mathbf{H}^\infty)\lambda_{\min}(\bar{\mathbf{A}}) > 0$.
- **Discrepancy**: Congruence by $\bar{\mathbf{A}}$ contributes two factors of $\bar{\mathbf{A}}$ to the Rayleigh quotient: $\mathbf{u}^\top \bar{\mathbf{A}}\mathbf{H}^\infty\bar{\mathbf{A}}\mathbf{u} \ge \lambda_{\min}(\mathbf{H}^\infty)\|\bar{\mathbf{A}}\mathbf{u}\|_2^2 \ge \lambda_{\min}(\mathbf{H}^\infty)\lambda_{\min}(\bar{\mathbf{A}})^2 \|\mathbf{u}\|_2^2$. When $\lambda_{\min}(\bar{\mathbf{A}}) \in (0,1)$, the unsquared bound can fail strictly.
- **Formal counterexample & repair**: `Papers.arxiv_2102_10424.minEigenvalue_gistKInf_lt_minEigenvalue_hInf_mul_minEigenvalue_aggMatrix` (`ErrataCounterexamples.lean`) proves on the $K_3$ witness ($m = 2$, where $\lambda_{\min}(\bar{\mathbf{A}}) = 1/2$ and $(1,-1,0)$ is a joint eigenvector of $\bar{\mathbf{A}}$ and $\mathbf{H}^\infty$) that $\lambda_{\min}(\mathbf{G}^\infty) < \lambda_{\min}(\mathbf{H}^\infty)\lambda_{\min}(\bar{\mathbf{A}})$. The sharp squared congruence bound $\lambda_{\min}(\mathbf{H}^\infty)\lambda_{\min}(\bar{\mathbf{A}})^2 \le \lambda_{\min}(\mathbf{G}^\infty)$ is proved in `Papers.arxiv_2102_10424.minEigenvalue_hInf_mul_sq_le_minEigenvalue_gistKInf` (`KernelSpectrum.lean`).

---

### Erratum 3: Assumption 4 does not imply Property 2

- **Location**: Appendix C.2 (`example_paper.tex:1178-1186`, ICML 2022 / `arXiv:2102.10424`).
- **Source statement**: Assumption 4 assumes $\|\mathbf{x}_i\|_2 \le (1-\epsilon)/2$, $|y_i| \le C$, and $\mathbf{x}_i \not\parallel \mathbf{x}_j$ for $i \neq j$, and the text asserts that this "yields the following property" (Property 2: $\hat{\mathbf{x}}_i \not\parallel \hat{\mathbf{x}}_j$ for $i \neq j$).
- **Discrepancy**: Pairwise non-parallelism of $\mathbf{x}_1,\dots,\mathbf{x}_n$ is not preserved under left multiplication by an invertible matrix $\bar{\mathbf{A}}$ when $d < n$ (or whenever the $\mathbf{x}_i$ are linearly dependent).
- **Formal counterexample & repair**: `Papers.arxiv_2102_10424.dataBounded_not_implies_transformedNonParallel` (`ErrataCounterexamples.lean`) exhibits explicit raw features on $K_3$ in $\mathbb{R}^2$ (`X 0 = (1/12, 0)`, `X 1 = (0, 1/12)`, `X 2 = (-1/8, -1/8)`) satisfying `AggMatrixNonzeroMinEig`, `BalancedDegree`, and `DataBounded`, for which $\hat{\mathbf{x}}_1 = -\hat{\mathbf{x}}_0$, refuting `TransformedNonParallel`. In line with the full theorem statement (`example_paper.tex:1192`), which explicitly includes Property 2 as a hypothesis, our convergence theorems keep `TransformedNonParallel` explicit; `Papers.arxiv_2102_10424.transformedNonParallel_of_linearIndependent` (`GraphAndFeatures.lean`) proves that linear independence of $\mathbf{X}$ plus `AggMatrixNonzeroMinEig` suffices to deduce `TransformedNonParallel`.

---

### Erratum 4: Dropped `\|\bar{\mathbf{A}}\|_2 \le 2` factor in the gradient bound and Lemma 1 / Lemma 2 constants

- **Location**: Appendix C.4 and Appendix C.6 (`example_paper.tex:1225, 1241, 1248, 1436, 1443, 1504-1529, 1538`, ICML 2022 / `arXiv:2102.10424`).
- **Source statements**:
  1. In the proof of Lemma 2 (`example_paper.tex:1443` and `1538`), $\|\bar{\mathbf{A}}\|_2 \le 2$ is dropped in the step $\left\|\partial L(\boldsymbol{\Theta}_{t,k}^{(j)})/\partial \boldsymbol{\theta}_r\right\|_2 \le \sqrt{n/d_1}\|\mathbf{y} - \hat{\mathbf{y}}^{(j)}(t,k)\|_2$, omitting the factor $2$.
  2. In Lemma 1 (`example_paper.tex:1225, 1436`) and Lemma 2 (`example_paper.tex:1233`), the width requirement is stated as $d_1 = \Omega(\lambda_0^{-1} n^2 \log(Tmn/\delta))$, whereas the proof's own Hoeffding exponent $\exp(-d_1 \lambda_0^2 / (128 n^2))$ (`example_paper.tex:1436`) and subnetwork Chernoff exponent $\exp(-d_1 \lambda_0 / (480 m n))$ (combined with $\lambda_0 \le 2/m$) require quadratic dependence $d_1 = \Omega(\lambda_0^{-2} n^2 \log(Tmn/\delta))$.
  3. In the proof of Lemma 2 (`example_paper.tex:1504-1511` and `1515-1523`), Cauchy–Schwarz on $\sum_{i,i'} \bar{\mathbf{A}}_{ii'} |e_i|$ introduces a factor $\sqrt{n}$ (absorbed via $R \le \lambda_0/(96n)$ and $\eta \le \lambda_0 / (16 n \|\bar{\mathbf{A}}^2\|_{1,1})$), and `example_paper.tex:1248` misprints $\boldsymbol{\theta}_{0,r}^{(j)}$ for $\boldsymbol{\theta}_{t,0,r}^{(j)} = \boldsymbol{\theta}_{t,r}$.
- **Formal counterexample & repair**: `Papers.arxiv_2102_10424.gistGrad_norm_gt_sqrt_n_div_d1` (`ErrataCounterexamples.lean`) proves on a $K_3$ witness satisfying all standing assumptions that $\left\|\partial L/\partial \boldsymbol{\theta}_0\right\|_2 > \sqrt{n/d_1}\|\mathbf{y} - \hat{\mathbf{y}}\|_2$. The repaired bound with the sharp factor $2$ is proved in `norm_gistGrad_le` (`LocalConvergence.lean`), repaired Lemma 1 with $\lambda_0^{-2}$ width scaling is proved in `pd_gistk` (`GistKernelPD.lean`), and repaired Lemma 2 with the exact constants and corrected anchor $\boldsymbol{\theta}_{t,r}$ is proved in `gistLocalTrajectory_converge` (`LocalConvergence.lean`) and `local_converge` (`GlobalConvergence.lean`).

---

### Erratum 5: Failure of Lemma 5 and its cross-term unbiasedness claim, repaired via NTK Duhamel contraction

- **Location**: Appendix C.5 and Appendix C.6 (`example_paper.tex:1313-1323, 1589-1636`, ICML 2022 / `arXiv:2102.10424`) and Theorems 1 & 2 (`example_paper.tex:424-434, 1191-1200`).
- **Source statement**: Lemma 5 bounds the subnetwork-difference drift $\iota_t$ (`example_paper.tex:1313`) by
  $$\iota_t \le \frac{\eta\gamma\lambda_0}{2m}\sum_{j=1}^m\sum_{k=0}^{\zeta-1}\mathbb{E}_{\mathcal{M}_t}\bigl[\|\mathbf{y}-\hat{\mathbf{y}}^{(j)}(t,k)\|_2^2\bigr] + \frac{64\eta(m-1)^2\zeta\|\bar{\mathbf{A}}^2\|_{1,1}nd}{\gamma m^2 d_1} + \iota_t'$$
  with $\mathbb{E}_{\boldsymbol{\Theta}_0,\mathbf{a}}[\iota_t'] = 0$ (note also the misprinted upper index $n$ instead of $m$ in line 1320 and $\bar{\mathbf{A}}$ vs $\bar{\mathbf{A}}^2$ in line 1625). In the proof (`example_paper.tex:1601`), the cross-term $\Delta_{i,t}^{(j,j')}$ containing $a_r a_{r'}\tau_1(i_1,r)\tau_2(i_2,r')$ ($r \neq r'$) is asserted to have $\mathbb{E}_{\mathbf{a}}[\Delta_{i,t}^{(j,j')}] = 0$ by independence of $a_r$ and $a_{r'}$.
- **Discrepancy**: Because the local trajectory $\boldsymbol{\theta}_{t,\zeta,r}^{(j)}$ depends on the subnetwork predictions $\hat{\mathbf{y}}^{(j)}(t,k)$ and hence on **all** $a_{r'}$ (including $a_r$), the factors $\tau_1(i_1,r)$ and $\tau_2(i_2,r')$ are correlated with $a_r a_{r'}$. Consequently $\mathbb{E}_{\mathbf{a}}[\Delta_{i,t}^{(j,j')}] \neq 0$, and in fact the literal Lemma 5 inequality admits **no** zero-mean $\iota_t'$ at all: for $K_3$ with $\mathbf{y} = 0$, $m = 2$, $\zeta = 1$, $t = 0$, $\gamma = 1/4$, $\boldsymbol{\theta}_{0,r} = (1/2,1/2,1/2)$, $d_1 = 10^6$, and $\eta = \lambda_0 / 10^{10}$, the $\mathbf{a}$-expectation of $\iota_0$ is $\ge \frac{3}{16}\eta - \frac{3}{16}\eta^2$, while the $\mathbf{a}$-expectation of the deterministic RHS is $\le (\frac{9}{2048} + \frac{6912}{10^6})\eta < \frac{3}{16}\eta - \frac{3}{16}\eta^2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2102_10424.lemma5_crossTerm_integral_ne_zero` (`ErrataCounterexamples.lean`) proves under all standing assumptions, the Frobenius norm bound, and the trajectory-ball condition that $\mathbb{E}_{\mathbf{a}}[\Delta_{0,0}^{(0,1)}] \neq 0$ both for fixed mask $m_0 \equiv 0$ and under the full `gistMeasure`.
  - `Papers.arxiv_2102_10424.not_error_term_bound_literal` (`ErrataCounterexamples.lean`) proves under all standing assumptions, the Frobenius norm bound, and the trajectory-ball condition that no zero-mean function $\iota'$ under `initRademacherMeasure d₁` satisfies the literal Lemma 5 bound (even after correcting the $n \mapsto m$ summation typo).
- **Repair (bypassing Lemma 5 to rescue Theorems 1 & 2)**: Theorems 1 and 2 are nevertheless repairable without Lemma 5. Instead of expanding the pairwise difference of squares via $\iota_t$, we track each subnetwork's local trajectory directly against the linear infinite-width NTK Duhamel operator $D = I - \eta \mathbf{G}^\infty$ (`norm_duhamel_step_residual_le` in `LocalConvergence.lean`, `norm_duhamel_zeta_residual_le` and `norm_sq_gcnOneLayerPred_succ_sub_le` in `GlobalStepAndVariance.lean`). Averaging across $j \in [m]$ yields a deterministic one-round contraction of $\|\mathbf{y} - \hat{\mathbf{y}}(t+1)\|_2^2$ with the exact target contraction rate $\gamma + (1-\gamma)(1 - \eta\lambda_0/2)^\zeta$ plus an $O((m-1)/(m^2 d_1))$ steady-state variance term (which vanishes identically at $m = 1$). The repaired steady-state prefactor `gistSteadyConst` scales polynomially with `(n, T, ζ, d, C, η, (1 - γ)⁻¹, δ⁻¹, λ₀⁻¹)` while vanishing identically at `m = 1` and decaying as `O(1 / d₁)` for any fixed horizon `T`. Integrating over the explicit $1-\delta$ measurable good event `gistGoodEvent` (which also resolves the paper's conflation of unconditional expectation with the $1-\delta$ high-probability event, repairs the step-size matrix typo $\|\mathbf{A}^2\|_{1,1} \mapsto \|\bar{\mathbf{A}}^2\|_{1,1}$, and repairs the width scaling $T^2 \mapsto T^3$ needed by line 1396) yields the complete formal proofs of Theorems 1 & 2 in `main_gist_conv_of_width`, `main_gist_conv`, and `main_gist_conv_of_nontrivial` (`GlobalConvergence.lean`).

---

### Minor Typographical Notes (Fixed Directly)

- `example_paper.tex:1090`: First-layer weight matrix dimension is misprinted as $\mathbb{R}^{n \times d_1}$ instead of $\mathbb{R}^{d \times d_1}$.
- `example_paper.tex:425, 1195`: Step-size denominator writes $\|\mathbf{A}^2\|_{1,1}$ instead of $\|\bar{\mathbf{A}}^2\|_{1,1}$ (`aggSquaredL11 G`, matching line 1522).
- `example_paper.tex:1108`: Mask index writes $\hat{m}_{k,r}$ instead of $\hat{m}_{t,r}$.
- `example_paper.tex:1261`: Global prediction equals $\frac{1}{m}\sum_{j=1}^m f_{\mathcal{M}^{(j)}}(\boldsymbol{\Theta},\mathbf{X})$ (matching line 1257 and Lemma 3), missing the $1/m$ prefactor on line 1261.
- `example_paper.tex:1287`: Conditional mask variance bound $\frac{4n(m-1)}{m^2}$ omits the initialization weight Frobenius scaling; the exact conditional bound `((m - 1) / m^2) * aggSquaredL11 G * (d_1⁻¹ ∑_r ‖θ_r‖^2)` is proved in `integral_singleMask_subGcnPred_sub_sq_le` (`GlobalStepAndVariance.lean`).
- `example_paper.tex:1646`: Prose typo writes $\mathbb{E}[\hat{y}_i(0)^2] = 0$ instead of $\mathbb{E}[\hat{y}_i(0)] = 0$.
