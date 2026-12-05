# Efficient and Reliable Overlay Networks for Decentralized Federated Learning

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results in Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"* (`arXiv:2112.15486v1`).

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX statements in `main.tex` (`arXiv:2112.15486v1`) and the amended theorems proved in Lean 4 under standard Lean axioms.

### 1. Lemma A.5 (`lemma:bd-stepsize`, `main.tex` lines 978–1038)

- **Source statement**: For $\eta_t \le c / t$ ($t = 1, 2, \dots$) and $\lambda \in (0, 1)$,
  $$\sum_{j=1}^t \eta_{t-j}\lambda^j \le \frac{C_\lambda}{t},$$
  where the proof derives $C_\lambda$ for $c = 1$ (dropping $c$ on line 993) and bounds $\int_1^{t/2} \lambda^{-x}\,dx \le \frac{1}{\ln(1/\lambda)} \lambda^{-t/2}$ (line 1000) and $\lambda^{t-1} \le \lambda^{t/2}$ (lines 1016–1017), but drops the factor of $2$ in $\frac{2}{\ln(1/\lambda)}$ when passing from line 1017 to line 1031 and omits the $j = t - 1$ boundary term $\eta_1 \lambda^{t-1} = \lambda^{t-1}$ (which is only bounded by $2\lambda^{t/2}/t$ rather than $2\lambda^t$).
- **Counterexample**: At $c = 1$, $\eta_s = 1/s$, $\lambda = 49/50 \in (0, 1)$, and $t = 80$, the finite sum $\sum_{j=1}^{79} \frac{1}{80 - j}\left(\frac{49}{50}\right)^j > \frac{133}{100} = 1.33$, whereas $C_{49/50} / 80 \le 104 / 80 = 1.30$ (and $C_{49/50,\min} / 80 \le 104 / 80 = 1.30$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_15486.exists_not_sum_stepsize_mul_pow_le_paperStabilityConst` in [`Generalization.lean`](Papers/arxiv_2112_15486/Generalization.lean) (re-exported as `exists_not_stepsize_conv_le_paperStabilityConst` in [`Errata.lean`](Papers/arxiv_2112_15486/Errata.lean)).
- **Formalized statement**: Replacing $C_\lambda$ by $C_{\lambda,\mathrm{rep}} := \frac{2\lambda(2 - \lambda)}{(1 - \lambda)^2}$ yields $\sum_{j=1}^{t-1} \eta_{t-j}\lambda^j \le \frac{c \, C_{\lambda,\mathrm{rep}}}{t}$ for all $t \ge 1$, $\lambda \in (0, 1)$, and $0 \le \eta_s \le c / s$ (`Papers.arxiv_2112_15486.sum_stepsize_mul_pow_le` in [`Generalization.lean`](Papers/arxiv_2112_15486/Generalization.lean)).

### 2. Lemma A.3 (`lemma:for-stability`, `main.tex` lines 924–954)

- **Source statement**: Line 927 writes $\|X^{(t,0)}(I - P)\|_F \le K\sqrt{N}(\sigma + B) \sum_{j=1}^{t-1} \eta_{t-j}\lambda^j$, omitting the expectation $\mathbb{E}$ on the left-hand side (present on line 948) and writing upper summation limit $t - 1$ instead of $t$ (whereas the proof lines 941 and 951 sum $j = 1, \dots, t$).
- **Counterexample**: On the two-client complete graph $K_2$ with symmetric mixing matrix `witnessMixingMatrix` ($\lambda = 1/2$), $K = 1$, $\eta \equiv 1$, $\beta = 0$, $\sigma = 0$, $B = 1$, and deterministic linear objectives $f_0(w) = w$, $f_1(w) = 0$ initialized at $w^0 = (0, 0)$, at round $t = 1$ we have $X^{(1,0)} = (-3/4, -1/4)$, $\bar{w}^1 = -1/2$, and $\|X^{(1,0)}(I - P)\|_F = 1/\sqrt{8} > 0$, while the upper limit $t - 1 = 0$ produces an empty sum equal to $0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_15486.exists_not_frobeniusNorm_consensus_le_sum_pred` in [`Errata.lean`](Papers/arxiv_2112_15486/Errata.lean).
- **Formalized statement**: Summing over $j \in \{1, \dots, t\}$ and including the momentum accumulation factor $(1 - \beta)^{-1}$ gives $\mathbb{E}\|X^{(t,0)}(I - P)\|_F \le K(1 - \beta)^{-1}\sqrt{N}(\sigma + B)\sum_{j=1}^t \eta_{t-j}\lambda^j$ (`Papers.arxiv_2112_15486.expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le` in [`ConsensusStability.lean`](Papers/arxiv_2112_15486/ConsensusStability.lean)). Also, in the proof of Lemma A.3 (`main.tex` lines 942–943), the source bounds $\|G(W^j - P)\|_F \le \|W^j - P\|_F \|G\|_F$ and replaces $\|W^j - P\|_F$ by $\lambda^j$, whereas $\|W^j - P\|_F = (\sum_{i=2}^N \lambda_i(W)^{2j})^{1/2}$ can exceed $\lambda^j$ by up to $\sqrt{N - 1}$ (e.g., $M = \frac{1}{2}I + \frac{1}{2}P$ on $K_3$ has $\lambda(M) = 1/2$ while $\|M - P\|_F = 1/\sqrt{2} > 1/2$). The inequality $\|G(W^j - P)\|_F \le \|G\|_F \lambda^j$ remains valid via the spectral ($L^2$ operator) norm $\|W^j - P\|_2 \le \lambda^j$ and $\|GB\|_F \le \|G\|_F \|B\|_2$ (`IsMixingMatrix.l2_opNorm_pow_sub_consensusProj_le` and `IsMixingMatrix.frobenius_norm_mul_pow_sub_proj_le` in [`MixingMatrix.lean`](Papers/arxiv_2112_15486/MixingMatrix.lean)).

### 3. Theorem 2.2 (`thm:gen-nonconvexity`, `main.tex` lines 266–281, and `thm:gen-nonconvexity-restate`, lines 712–725)

- **Source statement**:
  1. Equations (2) and (7) print $2\bar{w}^1 - 2\min f$ in the numerator (subtracting a scalar from a parameter vector) instead of the scalar objective gap $2(f(\bar{w}^0) - f_{\min})$.
  2. The theorem hypotheses cite only Assumptions 1–3, omitting Assumption 4 (`BLGN`, $\|\nabla f_i(w)\| \le B$) even though $B^2$ appears in $\alpha(K, \eta)$ and $\Xi(K, \eta)$.
  3. Inherited from line 776 (where $\sum_{k=0}^{K-1} \beta^k$ is replaced by $1/(1 - \beta)$ without the $(1 - \beta^K)$ numerator), lines 275–279 and 719–723 write $(K - \beta)/(1 - \beta)$ in place of the exact cumulative momentum weight $W_{K,\beta} := \sum_{s=0}^{K-1} \sum_{m=0}^{K-1-s} \beta^m$, and scale $\Xi$ by $64 L^2 K^2 \eta^2$ rather than $256 L^2 W_{K,\beta}^2 \eta^2$.
  4. The step-size hypothesis $0 < \eta \le 1/(8LK) \land 64L^2K^2\eta^2 + 64LK\eta < 1$ is adjusted to $0 < \eta \le (1 - \beta)/(8LK)$ in `dfedAvgM_nonconvex_convergence` (and `dfedAvgM_nonconvex_convergence_iInf`) so that $L W_{K,\beta} \eta \le 1/8$, ensuring $16 L^2 W_{K,\beta}^2 \eta^2 \le 1/4$ and $\gamma_{\mathrm{rep}} > 0$.
- **Counterexample**: At $K = 2$ and $\beta = 1/2 \in (0, 1)$, $W_{2, 1/2} = (1 + 1/2) + 1 = 5/2 < 3 = (2 - 1/2)/(1 - 1/2)$, so the true denominator $\gamma_{\mathrm{rep}}(1, 2, 1/2048, 1/2)$ is strictly smaller than $\gamma(1, 2, 1/2048, 1/2)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_15486.cumulMomentumWeight_lt_paper_factor` in [`Errata.lean`](Papers/arxiv_2112_15486/Errata.lean).
- **Formalized statement**: Including Assumption 4 (`HasBoundedLocalGradNorm`), using the scalar objective gap $2(f(w^0) - f_{\min})$, assuming $0 < \eta \le (1 - \beta)/(8LK)$, and defining $\gamma_{\mathrm{rep}}, \alpha_{\mathrm{rep}}, \Xi_{\mathrm{rep}}$ in terms of $W_{K,\beta}$ yields `Papers.arxiv_2112_15486.dfedAvgM_nonconvex_convergence` and `dfedAvgM_nonconvex_convergence_iInf` in [`Convergence.lean`](Papers/arxiv_2112_15486/Convergence.lean).

### 4. Theorem 2.5 (`thm:main`, `main.tex` lines 308–328, and lines 728–921)

- **Source statement**:
  1. In the momentum unrolling (lines 771–874), cumulative momentum weights $\sum_{m=0}^{K-1-s} \beta^m$ are bounded on $\beta \in [0, 1)$ by $(1 - \beta)^{-1}$ rather than $1$, yielding an effective step-size constant $\tilde{c} = c / (1 - \beta)$.
  2. Substituting Lemma A.3 ($K\sqrt{N}(\sigma + B)\sum_j \eta_{t-j}\lambda^j$) into $(\eta_t L / \sqrt{N})\sum_{k=0}^{K-1}(\|X^{(t,0)}(I - P)\|_F + \|Y^{(t,0)}(I - P)\|_F)$ on line 807 yields $2\eta_t L K^2 (\sigma + B)\sum_j \eta_{t-j}\lambda^j$ (rather than $2\eta_t L K (\sigma + B)$ on line 822), giving $K(c + 2 C_{\lambda,\mathrm{rep}})$ in place of $c K + 2 C_\lambda$.
  3. Replacing the invalid Lemma A.5 bound $C_\lambda / t$ by $c \, C_{\lambda,\mathrm{rep}} / (t + 1)$ replaces $C_\lambda$ by $C_{\lambda,\mathrm{rep}} = \frac{2\lambda(2 - \lambda)}{(1 - \lambda)^2}$ and introduces the integer-floor factor $2^{\alpha + 1}$ at $t_0 = \lfloor T^{\alpha/(1+\alpha)} \alpha^{1/(1+\alpha)} \rfloor$.
- **Formalized statement**: Formalized in `Papers.arxiv_2112_15486.dfedAvgM_uniform_stability_by_round`, `dfedAvgM_uniform_stability`, and `abs_expected_genError_dfedAvgM_le` in [`Stability.lean`](Papers/arxiv_2112_15486/Stability.lean). In `dfedAvgM_uniform_stability`, `hcEff₁ : c * (1 - β)⁻¹ ≤ 1` ensures the effective step-size constant $\tilde{c} \le 1$, and `hfloor₁ : 1 ≤ Nat.floor (...)` and `hfloorT : Nat.floor (...) ≤ T` ensure the integer-floor horizon $t_0$ lies in $[1, T]$; in `abs_expected_genError_dfedAvgM_le`, `[Finite Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]` provides automatic joint integrability for the finite-space generalization bound.

### 5. Laplacian Mixing Matrix Diagonal Positivity (Section 3, `sec:network`, `main.tex` line 364)

- **Source statement**: Line 364 defines $\mathbf{M}(\theta) = \mathbf{I} - \frac{2}{(1 + \theta)\lambda_N(\mathbf{L})}\mathbf{L}$ as a mixing matrix (Definition 2.1, line 210, requiring $m_{i,i} > 0$) for $\theta \in [0, 1)$ without restricting $\theta > 0$ or $2\deg_G(i) < (1 + \theta)\lambda_N(\mathbf{L})$.
- **Counterexample**: On the connected $2$-regular $4$-cycle $C_4$ ($\lambda_4(\mathbf{L}) = 4$, $\deg(0) = 2$), at $\theta = 0 \in [0, 1)$ the diagonal entry is $m_{0,0}(0) = 1 - \frac{2}{1 \cdot 4} \cdot 2 = 0$, violating $m_{0,0} > 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_15486.not_isMixingMatrix_laplacianMixingMatrix_cycleGraph_four_zero` in [`Errata.lean`](Papers/arxiv_2112_15486/Errata.lean).
- **Formalized statement**: Assuming $\theta \in (0, 1)$ and $2\deg_G(i) < (1 + \theta)\lambda_{\max}(\mathbf{L})$ for all $i \in V$ yields `Papers.arxiv_2112_15486.isMixingMatrix_laplacianMixingMatrix` in [`TopologyDesign.lean`](Papers/arxiv_2112_15486/TopologyDesign.lean).

### 6. Figure 1 Collision-Pair Prose vs. Diagram (Section 4, `sec:practical-network`, `fig:DFL-topology`)

- **Source statement**: In the prose of Section 4, the authors illustrate multi-space edge collisions by writing *"such as $A$ and $D$. In such case, $A$ can connect to another node in the same situation, such as $E$."*
- **Formalized statement**: For the actual coordinates in Figure 1(a) and virtual rings in Figure 1(b), $A$ and $D$ are not adjacent in either virtual space; the two colliding edges present in both Space 1 and Space 2 are $\{A, I\}$ (`s(0, 8)`) and $\{D, E\}$ (`s(3, 4)`), and Figure 1(c) resolves them by adding the cross-edges $\{A, D\}$ (`s(0, 3)`) and $\{I, E\}$ (`s(8, 4)`). [`VirtualRing.lean`](Papers/arxiv_2112_15486/VirtualRing.lean) formalizes the exact coordinates and topology of Figure 1(a)–(c) (`fig1Coords`, `fig1_colliding_edgeSet`, `fig1RepairedGraph_connected_and_regular`).

## Source & Attribution

- **Title**: *Efficient and Reliable Overlay Networks for Decentralized Federated Learning*
- **Author(s)**: Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, Bao Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.15486 (`arXiv:2112.15486v1`); arXiv cs.NI (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formalizable definitions, propositions, lemmas, and theorems from Sections 2–4 and Appendix A of `main.tex` (`arXiv:2112.15486v1`) are formalized in `namespace Papers.arxiv_2112_15486` under standard Lean axioms:

1. **Mixing Matrices & Consensus Contraction** (`Papers/arxiv-2112.15486/MixingMatrix.lean`):
   Symmetric graph-supported mixing matrices (`IsMixingMatrix`), spectral ordering $1 = \lambda_1(M) > \lambda_2(M) \ge \dots \ge \lambda_N(M) > -1$, mixing rate $\lambda(M) = \max\{|\lambda_2(M)|, |\lambda_N(M)|\} \in [0, 1)$, consensus projection $P = \frac{1}{|V|}\mathbf{1}\mathbf{1}^\top$, operator-norm contraction $\|M^j - P\|_2 \le \lambda(M)^j$, and Frobenius-norm contraction $\|A(M^j - P)\|_F \le \|A\|_F \lambda(M)^j$, instantiated on a concrete $K_2$ witness (`witnessMixingMatrix`).
2. **DFedAvgM Dynamics & Sample Space** (`Papers/arxiv-2112.15486/DFedAvgM.lean`):
   Decentralized empirical/population risk objective (`globalObj`), local momentum updates and mixing communication rounds (`dfedAvgMLocal`, `dfedAvgMRoundInit`, `dfedAvgMOutput`), smoothness and bounded gradient variance/norm assumptions (`IsClientSmooth`, `HasBoundedLocalGradVar`, `HasBoundedGlobalGradVar`, `HasBoundedLocalGradNorm`), exact momentum unrolling identities, and the uniform product sample space `SampleSpace T K V n`.
3. **Generalization & Repaired Step-Size Convolution** (`Papers/arxiv-2112.15486/Generalization.lean`):
   Uniform stability (`IsUniformlyStable`), the Hardt–Recht–Singer generalization error bound (`abs_expected_genError_le_of_isUniformlyStable`), monotonicity of the topology stability constant $C_\lambda$ on $(0, 1)$, and the repaired step-size convolution bound `repairedStepConst λ = 2 λ (2 - λ) / (1 - λ) ^ 2`.
4. **General Nonconvex Convergence** (`Papers/arxiv-2112.15486/Convergence.lean`):
   General nonconvex stationarity rate for `DFedAvgM` (`dfedAvgM_nonconvex_convergence`, `dfedAvgM_nonconvex_convergence_iInf`) and zero-momentum `DFedAvg` (`dfedAvg_nonconvex_convergence`, `dfedAvg_nonconvex_convergence_centralized`), together with strict monotonicity of the consensus penalty $(1 - \lambda)^{-2} \Xi$ on $[0, 1)$.
5. **Consensus Deviation, Collision Splitting & Uniform Stability** (`Papers/arxiv-2112.15486/ConsensusStability.lean`, `Papers/arxiv-2112.15486/Stability.lean`):
   Multi-round consensus residual unrolling and expected Frobenius consensus bound (Lemma A.3), collision-avoidance probability splitting (Lemma A.4), single-round coupling recurrence, Gronwall unrolling, uniform stability and generalization bounds for `DFedAvgM` and `DFedAvg` (Theorem 2.5), and strict monotonicity of the stability bound in $\lambda(M) \in (0, 1)$.
6. **Network Topology Design & Spectral Comparisons** (`Papers/arxiv-2112.15486/TopologyDesign.lean`):
   Reduced Laplacian condition number $\kappa(L) = \lambda_N(L) / \lambda_2(L)$, Laplacian-step mixing matrix $M(\theta) = I - \frac{2}{(1 + \theta)\lambda_N(L)} L$, unique optimal parameter $\theta^\ast = 1 / \kappa(L)$ minimizing $\lambda(M(\theta))$ at $(\kappa(L) - 1)/(\kappa(L) + 1)$, $d$-regular and Ramanujan condition number upper bounds $\kappa^R(L) \le (d + 2\sqrt{d-1})/(d - 2\sqrt{d-1})$, universal quadratic lower bound $\kappa(L(C_N)) \ge N^2 / \pi^2$ on ring graphs for all $N \ge 3$, and Erdős–Rényi expected degree $(N - 1) p$.
7. **Practical Virtual-Ring Overlay Networks & Failure Recovery** (`Papers/arxiv-2112.15486/VirtualRing.lean`):
   Multi-ring overlay graph construction (`virtualRingOverlayGraph`) from $L$-dimensional virtual coordinates in $[0, 1)^L$, connectedness for $L \ge 1$ and $|V| \ge 3$, degree bound $\le 2L$ and exact $2L$-regularity under collision-free coordinates (`HasNoRingCollision`), edge-disjoint matching collision repair instantiated on the 9-node 2-ring example (`fig1RepairedGraph_connected_and_regular`), and single-node two-hop failure recovery (`twoHopRecoverGraph_eq_virtualRingOverlayGraph`).
8. **Source Discrepancy Counterexamples** (`Papers/arxiv-2112.15486/Errata.lean`):
   Compiling Lean counterexamples on genuine carriers for the source statement discrepancies documented in `## Formalization Notes`.

Empirical benchmark evaluations in Section 5 (`sec:experiments`, Figures 4–8) are experimental measurements rather than mathematical theorems and are outside the scope of the formalization.

## Section-to-Module Mapping

| Source Section (`main.tex`, `arXiv:2112.15486v1`) | Lean Module | Key Declarations (`Papers.arxiv_2112_15486.*`) |
|:--- |:--- |:--- |
| Sec. 2 (`sec:theory`, Def. 2.1, Eq. 2–3, Assump. 1–4) | [`MixingMatrix.lean`](Papers/arxiv_2112_15486/MixingMatrix.lean), [`DFedAvgM.lean`](Papers/arxiv_2112_15486/DFedAvgM.lean) | `IsMixingMatrix`, `mixingRate`, `consensusProj`, `dfedAvgMRoundInit`, `IsClientSmooth`, `HasBoundedLocalGradVar`, `HasBoundedGlobalGradVar`, `HasBoundedLocalGradNorm` |
| Sec. 2.1 (`sec:conv-result`, Thm. 2.2) | [`Convergence.lean`](Papers/arxiv_2112_15486/Convergence.lean) | `convGamma`, `repairedConvGamma`, `dfedAvgM_nonconvex_convergence`, `dfedAvg_nonconvex_convergence`, `strictMonoOn_convRate_mixingRate` |
| Sec. 2.2 (`thm:main`, Def. 2.3, Lem. 2.4, Thm. 2.5) | [`Generalization.lean`](Papers/arxiv_2112_15486/Generalization.lean), [`Stability.lean`](Papers/arxiv_2112_15486/Stability.lean) | `IsUniformlyStable`, `abs_expected_genError_le_of_isUniformlyStable`, `paperStabilityConst`, `dfedAvgM_uniform_stability_by_round`, `dfedAvgM_uniform_stability`, `abs_expected_genError_dfedAvgM_le` |
| Sec. 3 (`sec:network`, Sec. 3.1 `sec:suboptimal-ring-er`) | [`TopologyDesign.lean`](Papers/arxiv_2112_15486/TopologyDesign.lean) | `reducedConditionNumber`, `laplacianMixingMatrix`, `optimalMixingParam`, `ramanujanConditionBound`, `cycleGraph_reducedConditionNumber_ge`, `erdosRenyi_expected_degree` |
| Sec. 4 (`sec:practical-network`, Sec. 4.1) | [`VirtualRing.lean`](Papers/arxiv_2112_15486/VirtualRing.lean) | `IsValidVirtualCoords`, `virtualRingOverlayGraph`, `isRegularOfDegree_virtualRingOverlay_of_no_collision`, `fig1RepairedGraph_connected_and_regular`, `twoHopRecoverGraph_eq_virtualRingOverlayGraph` |
| Appendix A (Lemmas A.3–A.5: `lemma:for-stability`, `lemma:hardt`, `lemma:bd-stepsize`) | [`ConsensusStability.lean`](Papers/arxiv_2112_15486/ConsensusStability.lean), [`Generalization.lean`](Papers/arxiv_2112_15486/Generalization.lean), [`Errata.lean`](Papers/arxiv_2112_15486/Errata.lean) | `dfedAvgMRoundInit_sub_mean_eq_sum`, `expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le`, `hardt_stability_splitting`, `repairedStepConst`, `sum_stepsize_mul_pow_le` |
