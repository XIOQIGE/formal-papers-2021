# Formalization of *Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal constraints* (`arXiv:2104.00360v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Xia Jiang, Xianlin Zeng, Jian Sun, and
Jie Chen, *Distributed synchronous and asynchronous algorithms for semi-definite programming with
diagonal constraints* (`arXiv:2104.00360v1`).

All formal definitions, lemmas, repairs, counterexamples, and main results are verified **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All
compiled mathematical claims of the source paper except Theorem 3.1 are proved in
Lean 4: Theorem 3.1 (`bare_jrnl.tex:820-822`) is formally refuted under all standing
and local hypotheses (`Papers.arxiv_2104_00360.syn_theo_disproof`), while Lemma 4.1,
Assumption 3.3, Lemma 4.7, and the objective lower-bound remark at `bare_jrnl.tex:1335` are
formally counterexampled/disambiguated and repaired (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal constraints*
- **Author(s)**: Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen
- **Copyright**: Copyright © 2021 Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00360 (`arXiv:2104.00360v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Theorem 3.1 (`bare_jrnl.tex:820-822`, `arXiv:2104.00360v1`): formally refuted under standard Lean
  axioms by `Papers.arxiv_2104_00360.syn_theo_disproof` in
  `Papers/arxiv_2104_00360/SyncCounterexample.lean`, retaining all standing and local hypotheses
  (`AgentDecomposition`, `AssumptionPro`, `UniqueParentTree`, `SRIndice`, `TwoShare`, zero
  diagonal of `d.Mbar`, `ValidSyncStepSize`, `[IsProbabilityMeasure μ]`, and
  `[IsOpenPosMeasure μ]`). Companion disproofs and joint non-vacuity witness in the same module:
  `Papers.arxiv_2104_00360.syn_theo_disproof_open_ball` (every valid step size `θ` on `decomp_ce`
  and every `[IsOpenPosMeasure μ]` traps a positive-measure open ball around the spurious local
  minimum `V_star_ce` at value `-17` above `V_better_ce` at `-2163 / 125`),
  `Papers.arxiv_2104_00360.syn_theo_literal_init_disproof` (literal constant initialization
  `bare_jrnl.tex:778` fixes DSA at objective `49`), and
  `Papers.arxiv_2104_00360.syn_theo_ce_hypotheses_inhabited` (joint witness for all hypotheses).
  See [Formalization Notes](#formalization-notes) for the mathematical diagnosis and source comparison.

Downstream results not formalized (depend on refuted Theorem 3.1):
None (all other claims in `bare_jrnl.tex`, notably Theorem 3.2 for
DAA, are logically independent of Theorem 3.1 and proved as
`Papers.arxiv_2104_00360.asyn_theo`).

## Module Inventory

All Lean declarations reside inside `namespace Papers.arxiv_2104_00360` across the modules in
[`Papers/arxiv_2104_00360/`](Papers/arxiv_2104_00360/):

- [`Defs.lean`](Papers/arxiv_2104_00360/Defs.lean): Unit-sphere product manifold (`SphereVec`, `SphereConfig`),
  diagonal-constrained SDP and Burer–Monteiro rank equivalence (`pataki_diag_rank_equiv`,
  reusing `PaperLib.Optimization.BurerMonteiro.{FactorizedSDP,GlobalOptimality,RiemannianCriticality}`),
  `AgentDecomposition`, standing assumptions (`AssumptionPro`, `UniqueParentTree`, `SRIndice`,
  `TwoShare`, `AsynAssump`, `asynAssump_literal_prose_inconsistent`, `PartialAsynch`), criticality
  and strict-saddle definitions (`IsCriticalPoint`, `IsStrictSaddle`), and joint standing
  non-vacuity (`standing_hypotheses_inhabited`, `asynAssump_shared_nonzero_inhabited`).
- [`SyncAlgorithm.lean`](Papers/arxiv_2104_00360/SyncAlgorithm.lean): Synchronous step-size validity
  (`ValidSyncStepSize`), Distributed Synchronous Algorithm (`dsaStep`, Algorithm 1),
  compact Gauss–Seidel map `hSM`, local zero-diagonal analysis (`Mbar_diag_zero_of_nonneg`,
  `cmp_lem_without_local_diag_counterexample`), equivalence (`cmp_lem`, `cmp_lem_iterate`,
  Lemma 4.1), objective agreement (`ques_equal`, Lemma 4.4), and exact objective descent
  (`f_decrease`, `f_decrease_dsa`, Lemma 4.5).
- [`SyncDiffeo.lean`](Papers/arxiv_2104_00360/SyncDiffeo.lean): Product-sphere manifold model `sphereProdModel`,
  coordinate diffeomorphism `gsCoordDiffeo`, global diffeomorphism `hSM_diffeo`
  (Lemma 4.3) and `hSM_diffeo_distributed`, tangent-space isomorphism
  `configTangentEquiv`, and the critical-point differential `dhSM_tangent` with block
  Gauss–Seidel recursion (`coe_configTangentEquiv_dhSM_tangent_apply`).
- [`SaddleInstability.lean`](Papers/arxiv_2104_00360/SaddleInstability.lean): Unstable critical points
  (`unstableCriticalPoints`, Definition 4.1), complexified tangent-differential
  Lyapunov identity (`dhSMTangentOp_lyapunov`), absence of non-`1` unit-circle eigenvalues, and
  strict-saddle instability (`un_stable_fix`, `un_stable_fix_subset`, `un_stable_fix_of_sqrt_lt`,
  `un_stable_fix_distributed`, Lemma 4.2).
- [`SyncCounterexampleModel.lean`](Papers/arxiv_2104_00360/SyncCounterexampleModel.lean): Concrete `m = 4, n = 10, p = 5`
  path-tree SDP decomposition (`decomp_ce`, `A_ce`, `M_ce`, `θ_ce`), spurious local minimum
  `V_star_ce` (objective `-17`), lower-objective configuration `V_better_ce` (objective
  `-2163 / 125`), and local Polyak–Łojasiewicz inequality (`pl_inequality_ball`).
- [`SyncCounterexample.lean`](Papers/arxiv_2104_00360/SyncCounterexample.lean): Local Gauss–Seidel ball contraction and
  trap (`hSM_ball_trap`), product uniform sphere probability measure (`uniformSphereConfigMeasure`),
  formal refutation of Theorem 3.1 (`syn_theo_disproof`,
  `syn_theo_disproof_open_ball`, `syn_theo_literal_init_disproof`), and joint hypothesis witness
  (`syn_theo_ce_hypotheses_inhabited`).
- [`AsyncAlgorithm.lean`](Papers/arxiv_2104_00360/AsyncAlgorithm.lean): Local Lipschitz constants (`maxLocalGradLip`),
  asynchronous step-size condition (`ValidAsyncStepSize`), `ParentReceiptMode` (continuous
  parent receipt and active-only buffer receipt), DAA (`daaLocalSeq`, `daaSeq`,
  Algorithm 2), delayed-field equivalence (`asyn_comp`, Lemma 4.6),
  exact coordinate descent identity (`coor_descent_eq`), repaired descent bound
  (`coor_descent_repaired`), and explicit counterexample (`coor_descent_counterexample`) for
  Lemma 4.7.
- [`AsyncConvergence.lean`](Papers/arxiv_2104_00360/AsyncConvergence.lean): Uniform quadratic lower bounds
  (`bmObjective_ge_neg_sum_abs`, `bmObjective_ge_neg_sum_of_pro`) and negativity example
  (`bmObjective_neg_example`) correcting `bare_jrnl.tex:1335`, delayed Lyapunov descent
  (`asyn_theo_lyapunov`), vanishing step/delay differences (`asyn_theo_step_tendsto_zero`),
  asymptotic consensus (`asyn_theo_consensus`), vanishing Riemannian gradient
  (`asyn_theo_riemannianGrad_tendsto_zero`), criticality of limit points
  (`asyn_theo_limit_point_critical`), distance-to-critical-set convergence
  (`asyn_theo_infDist_tendsto_zero`), and the full main theorem `asyn_theo` (Theorem 3.2,
  together with its general hypothesis-reduced form `asyn_theo_general`).

## Formalization Scope

- **Asynchronous parent-receipt models (`ParentReceiptMode`)**: Lines 900–903 and 921–923 of
  `bare_jrnl.tex` leave open whether $v_j^{\tilde{i}}(t+1)$ for shared indices
  $j \in \mathcal{S}_{\tilde{i},\mathrm{par}(\tilde{i})}$ is received continuously (`mode =
  .continuous`, delay bound `B - 1`) or only when $t \in T^{\tilde{i}}$ (`mode = .activeOnly`,
  effective delay bound `2B - 1`). Both `asyn_comp`, repaired `coor_descent`, and `asyn_theo` are
  proved uniformly across both modes.
- **Non-theorem source sections**: Section 5 (Simulations, `bare_jrnl.tex:1371-1484`)
  consists of numerical experiments (MATLAB/C/YALMIP timing comparisons and Berkeley image
  segmentation figures), and Section 6 (Conclusion, `bare_jrnl.tex:1485-1487`) is
  a brief concluding summary with no additional formal claims.

## Formalization Notes

This section records mathematical discrepancies encountered in the compiled LaTeX source
`bare_jrnl.tex` (`arXiv:2104.00360v1`, *Distributed synchronous and
asynchronous algorithms for semi-definite programming with diagonal constraints* by Xia Jiang,
Xianlin Zeng, Jian Sun, and Jie Chen), together with their machine-checked Lean 4 counterexamples,
refutations, and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Irreparable Key Result: Almost-Sure Global Optimality of DSA (Theorem 3.1)

- **Source location**: Theorem 3.1 (`bare_jrnl.tex:820-822`,
  proof at `bare_jrnl.tex:1242-1245`, relying on the remark at `bare_jrnl.tex:1134`).
- **Discrepancy**: Theorem 3.1 claims that under Assumption 3.1,
  the Distributed Synchronous Algorithm (Algorithm 1) converges almost surely under
  random initialization to global optimal solutions of Problem (4). In the proof at
  `bare_jrnl.tex:1134` and `bare_jrnl.tex:1243`, Boumal, Voroninski, and Bandeira (NIPS 2016) is
  invoked for the assertion that Problem (4) has no non-global local minima when
  $p > \sqrt{2n}$. However, that absence of spurious local minima holds for *generic* cost
  matrices $M$, whereas Assumption 3.1 (`bare_jrnl.tex:650-656`) only requires $M$
  to be symmetric, entrywise nonnegative, and zero-diagonal with $p > \sqrt{2n}$. Non-generic
  instances satisfying all standing assumptions can possess strict, non-global local minima where
  the Riemannian Hessian is positive definite (hence not strict saddle points), trapping an
  open neighborhood of positive probability measure under `dsaStep` / `hSM`. In addition, the
  literal constant initialization $v_j^{\tilde{i}}(0) = v_0$ written in Algorithm 1
  (`bare_jrnl.tex:778`) places every agent on the same unit vector, yielding an immediate rank-$1$
  fixed point of `dsaStep`.
- **Lean 4 refutation and joint non-vacuity witness** (`Papers/arxiv_2104_00360/SyncCounterexample.lean`,
  model constructed in `Papers/arxiv_2104_00360/SyncCounterexampleModel.lean`):
  - `Papers.arxiv_2104_00360.syn_theo_disproof`: formal negation of Theorem 3.1
    under all standing and local hypotheses (`AgentDecomposition`, `AssumptionPro`,
    `UniqueParentTree`, `SRIndice`, `TwoShare`, `∀ i j, d.Mbar i j j = 0`, `ValidSyncStepSize`,
    `IsProbabilityMeasure`, `IsOpenPosMeasure`), proved on the concrete `m = 4, n = 10, p = 5`
    path-tree instance (`decomp_ce`, `θ_ce`, and product uniform sphere measure
    `uniformSphereConfigMeasure 4 10`).
  - `Papers.arxiv_2104_00360.syn_theo_disproof_open_ball`: shows that for *every* valid
    synchronous step size `ValidSyncStepSize decomp_ce θ` and *every* `[IsOpenPosMeasure μ]`,
    an open ball `Metric.ball V_star_ce δ₀` around the spurious local minimum `V_star_ce`
    (objective `-17`, strictly above `bmObjective M_ce (configVecs V_better_ce) = -2163 / 125`)
    has strictly positive `μ`-measure and traps all DSA iterates inside
    `Metric.ball V_star_ce (1 / 2000)`.
  - `Papers.arxiv_2104_00360.syn_theo_literal_init_disproof`: shows that the literal
    rank-$1$ initialization `v_j^i(0) = v₀` (`bare_jrnl.tex:778`) produces a fixed point of
    `dsaStep` with constant objective `49 > -17 > -2163 / 125` for all `t`.
  - `Papers.arxiv_2104_00360.syn_theo_ce_hypotheses_inhabited`: verifies joint non-vacuity of all
    standing, structural, step-size, and measure hypotheses on `(decomp_ce, θ_ce,
    uniformSphereConfigMeasure 4 10)`.
- **Downstream results**: No subsequent theorem in `bare_jrnl.tex` depends on
  Theorem 3.1; the remaining main theorem (Theorem 3.2,
  `bare_jrnl.tex:957-960`) concerns DAA and is proved independently.

---

### 2. Repaired Discrepancy: Implicit Local Zero Diagonals in Synchronous Equivalence (Lemma 4.1)

- **Source location**: Assumption 3.1(2) (`bare_jrnl.tex:653`), Eq. (6) (`bare_jrnl.tex:725`), and
  Lemma 4.1 (`bare_jrnl.tex:1006-1012`, proof at `bare_jrnl.tex:1039-1041`).
- **Discrepancy**: In Algorithm 1, the local field $p_j^{\tilde{i}}(t)$ (`bare_jrnl.tex:717`)
  excludes $l = j$, whereas the child message $\varpi_j^{\tilde{r},\tilde{i}}(t+1)$ in Eq. (6)
  (`bare_jrnl.tex:725`) sums over all $l \in J_{\tilde{r}}$ (including $l = j$). In the proof of
  Lemma 4.1 (`bare_jrnl.tex:1039-1041`), the $l = j$ term is dropped from child messages when
  rewriting `dsaStep` as the global Gauss–Seidel map `hSM`, which implicitly assumes that local
  diagonal entries $\overline{M}^{\tilde{r}}_{(j,j)}$ vanish. Global zero diagonal
  $M_{(j,j)} = \sum_s \overline{M}^s_{(j,j)} = 0$ (Assumption 3.1(2)) alone allows cancelling signed
  local diagonals (e.g., $\overline{M}^0_{(1,1)} = 1$, $\overline{M}^1_{(1,1)} = -1$), which
  violates Lemma 4.1.
- **Lean 4 counterexample and repair** (`Papers/arxiv_2104_00360/SyncAlgorithm.lean`,
  `Papers/arxiv_2104_00360/SyncDiffeo.lean`):
  - `Papers.arxiv_2104_00360.cmp_lem_without_local_diag_counterexample`: exhibits an explicit
    `m = 2, n = 3, p = 3` instance satisfying `AssumptionPro`, `UniqueParentTree`, `SRIndice`,
    `TwoShare`, and `ValidSyncStepSize` (with cancelling signed local diagonals `d.Mbar 0 1 1 = 1`,
    `d.Mbar 1 1 1 = -1`) where `dsaStep` disagrees with `hSM`.
  - `Papers.arxiv_2104_00360.Mbar_diag_zero_of_nonneg`: proves that whenever local diagonals are
    nonnegative (`∀ i j, 0 ≤ d.Mbar i j j`), `d.globalMatrix j j = 0` automatically implies
    `∀ i j, d.Mbar i j j = 0`.
  - `Papers.arxiv_2104_00360.cmp_lem`, `cmp_lem_iterate`, `ques_equal`, `f_decrease_dsa`, and
    `hSM_diffeo_distributed` explicitly include `∀ i j, d.Mbar i j j = 0`.

---

### 3. Repaired Discrepancy: Exclusive Entry Accessibility Prose (Assumption 3.3)

- **Source location**: Assumption 3.3 (`bare_jrnl.tex:950-952`), proof of Lemma 4.6
  (`bare_jrnl.tex:1277-1281`), and Example 1 (`bare_jrnl.tex:1374-1384`).
- **Discrepancy**: The literal prose of Assumption 3.3 states both that "each element of matrix
  $M$ is only accessible to one agent" and that "$M^{\tilde{i}}_{\{l,k\}} = M_{(l,k)}$ holds for
  $(l,k) \in J_{\tilde{i}} \times J_{\tilde{i}}$" for every agent $\tilde{i}$. Those two clauses
  contradict one another whenever two overlapping agents share a nonzero entry $(j,l) \in
  (J_{\tilde{i}_1} \cap J_{\tilde{i}_2})^2$. As actually used in Lemma 4.6 (`bare_jrnl.tex:1277-1281`,
  where $M^{\tilde{r}}_{\{j,l\}} = 0$ for $j \in \mathcal{R}_{\tilde{i},\mathrm{par}(\tilde{i})}$
  and $l \in \mathcal{S}_{\tilde{r},\tilde{i}}$) and illustrated in Example 1
  (`bare_jrnl.tex:1374-1384`), each entry is owned exclusively by one agent, with agent $\tilde{i}$
  storing all entries in $\mathcal{R}_{\tilde{i},\mathrm{par}(\tilde{i})} \times J_{\tilde{i}}$.
- **Lean 4 disambiguation and consistency proofs** (`Papers/arxiv_2104_00360/Defs.lean`):
  - `Papers.arxiv_2104_00360.asynAssump_literal_prose_inconsistent`: proves that the two literal
    clauses are mutually inconsistent on any decomposition with a nonzero shared entry.
  - `Papers.arxiv_2104_00360.AsynAssump`: captures exact exclusive entry ownership (`d.Mbar i j l =
    d.globalMatrix j l` for `j ∈ d.R_par i`, `l ∈ d.J i`, and at most one nonzero `d.Mbar i j l`
    across agents), proved jointly satisfiable with nonzero shared entries in
    `Papers.arxiv_2104_00360.asynAssump_shared_nonzero_inhabited` and used to prove `asyn_comp`
    (Lemma 4.6) and `asyn_theo` (Theorem 3.2).

---

### 4. Repaired Discrepancy: Missing Factor $1/2$ in Coordinate Descent (Lemma 4.7)

- **Source location**: Lemma 4.7 (`bare_jrnl.tex:1312-1333`).
- **Discrepancy**: Lemma 4.7 states
  $s_j(t)' \mathbf{h}_j(\mathbf{V}^{\tilde{i}}(t)) \le -\|s_j(t)\|^2$.
  At `bare_jrnl.tex:1327-1328`, substituting
  $2(1 - v_j(t)' v_j(t+1)) = \|v_j(t+1) - v_j(t)\|^2$ omits a factor of $1/2$, whereas in the
  synchronous counterpart (Lemma 4.5, `bare_jrnl.tex:1235-1236`) the factor of $2$
  comes from the objective gradient $2\mathbf{g}_i$. Because $1 - \langle v, w \rangle =
  \frac{1}{2}\|v - w\|^2$ on the unit sphere, the exact identity is
  $s_j(t)' \mathbf{h}_j(\mathbf{V}^{\tilde{i}}(t)) = -\frac{1 + y_j(t)}{2}\|s_j(t)\|^2$,
  which fails the literal bound $-\|s_j(t)\|^2$ whenever $s_j(t) \neq 0$ and $y_j(t) < 1$.
- **Lean 4 counterexample and repair** (`Papers/arxiv_2104_00360/AsyncAlgorithm.lean`):
  - `Papers.arxiv_2104_00360.coor_descent_counterexample`: exhibits an explicit `m = 2, n = 3,
    p = 3` instance satisfying `AssumptionPro`, `UniqueParentTree`, `SRIndice`, `TwoShare`,
    `AsynAssump`, `PartialAsynch` (`B = 1`), and `ValidAsyncStepSize` (`θ_j = 1/12`), for both
    `ParentReceiptMode.continuous` and `ParentReceiptMode.activeOnly`, where
    `¬ (⟪sj, hj_vec⟫_ℝ ≤ -‖sj‖ ^ 2)` at `t = 0`.
  - `Papers.arxiv_2104_00360.coor_descent_eq`: proves the exact identity
    `⟪sj, hj_vec⟫_ℝ = -((1 + yj) / 2) * ‖sj‖ ^ 2`.
  - `Papers.arxiv_2104_00360.coor_descent_repaired`: proves the sharp repaired bounds
    `⟪sj, hj_vec⟫_ℝ ≤ -(1 / 2) * ‖sj‖ ^ 2` and `⟪sj, (2 : ℝ) • hj_vec⟫_ℝ ≤ -‖sj‖ ^ 2`,
    which suffices for the Lyapunov descent inequality `asyn_theo_lyapunov` and the proof of
    Theorem 3.2 (`Papers.arxiv_2104_00360.asyn_theo`).

---

### 5. Repaired Discrepancy: Objective Nonnegativity Remark (Proof of Theorem 3.2, `bare_jrnl.tex:1335`)

- **Source location**: Proof of Theorem 3.2 (`bare_jrnl.tex:1335`).
- **Discrepancy**: At `bare_jrnl.tex:1335`, the text states that Assumption 3.1 (2)
  ($M$ entrywise nonnegative and zero-diagonal) implies $\sum_{\tilde{i}=1}^m f_{\tilde{i}} \ge 0$.
  In fact, even when $M \ge 0$, inner products $\langle v_j, v_l \rangle$ of unit vectors can be
  negative (down to $-1$), so $f(V)$ can be strictly negative. What holds unconditionally over the
  compact product of unit spheres $(S^{p-1})^n$ is the finite lower bound
  $-\sum_{j,l} M_{j,l} \le f(V)$ (more generally $-\sum_{j,l} |M_{j,l}| \le f(V)$).
- **Lean 4 counterexample and repair** (`Papers/arxiv_2104_00360/AsyncConvergence.lean`):
  - `Papers.arxiv_2104_00360.bmObjective_neg_example`: constructs an explicit `m = 2, n = 3,
    p = 3` instance satisfying `AssumptionPro` with `bmObjective d.globalMatrix (configVecs V) = -2 < 0`.
  - `Papers.arxiv_2104_00360.bmObjective_ge_neg_sum_abs` and
    `Papers.arxiv_2104_00360.bmObjective_ge_neg_sum_of_pro`: prove the uniform lower bounds
    used to establish convergence of Theorem 3.2 (`Papers.arxiv_2104_00360.asyn_theo`).
