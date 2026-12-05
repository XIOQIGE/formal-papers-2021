# Formalization of *A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*

Lean 4 formalization of Vijay K. Garg, *A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems* (`arXiv:2103.06264`). All definitions, lemmas, algorithms, parallel read-write complexity bounds, and counterexample/repair results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*
- **Author(s)**: Vijay K. Garg
- **Copyright**: Copyright © 2021 Vijay K. Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06264 (`arXiv:2103.06264`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly connects to and reuses canonical upstream definitions and theorems from `Mathlib` and `CslibFrontier`:

- `CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy` (`Cslib.Distributed.SharedMemory.RegOp`, `Cslib.Distributed.SharedMemory.registerObj`) — used in `ParallelRW.lean` to prove (`Papers.arxiv_2103_06264.crewStep_eq_seqRegOps`) that every exclusive-write CREW parallel step has exact sequential read-write register semantics.
- `CslibFrontier.Algorithms.Lean.OptimalBST.Basic` (`Cslib.Algorithms.Lean.OptimalBST.IsBST`, `treeCost`, `knuthWeight`, `optCost`, `isLeast_optCost`, `optCost_eq`, `optCost_of_le`) — used in `OptimalBST.lean` to prove (`Papers.arxiv_2103_06264.isLeast_obstPred_eq_optCost`, `Papers.arxiv_2103_06264.exists_parallel_obst_rw_algorithm`) that the LLP least feasible vector matches the canonical optimal BST cost.
- `CslibFrontier.Computability.Complexity.Problems.Knapsack` (`Cslib.Complexity.Knapsack.Item`, `KnapsackInstance`, `Knapsack`, `mem_Knapsack_iff_sublist`) — bridged in `Knapsack.lean` via `Papers.arxiv_2103_06264.mem_cslibKnapsack_iff_le_knapsackOpt`.

## Module Structure

- `Papers/arxiv_2103_06264.lean` — root barrel re-exporting all six submodules.
- `Papers/arxiv_2103_06264/Basic.lean` — Section 2 definitions (Definitions 1–3), meet-closure characterization on finite box lattices, Lemma 1 (`lem:basic-LLP`), synchronous and asynchronous stale-read Algorithm 1 (`LLP`), and Section 2 examples.
- `Papers/arxiv_2103_06264/ParallelRW.lean` — CREW parallel read-write shared-memory execution model and verified `O(log m)`-step batched parallel binary-tree reduction.
- `Papers/arxiv_2103_06264/LongestIncreasingSubsequence.lean` — Section 3: Lemmas 2–4, Algorithms 2–3 (`LLP-LIS`, `LLP2-LIS`), `List.Sublist` / `List.Pairwise` LIS equivalence, asynchronous safety, `O(Δ log n)` CREW parallel execution, and odd-integer / gap-`k` constrained LIS.
- `Papers/arxiv_2103_06264/OptimalBST.lean` — Section 4: Lemmas 5–7, Algorithm 4 (`LLP-OBST`), literal `i ≤ k < j` lattice-linearity and optimality counterexample, repaired `i ≤ k ≤ j` optimality matching `Cslib.Algorithms.Lean.OptimalBST.optCost`, `O(n log n)` CREW parallel execution, constrained OBSTs, and Matrix Chain Multiplication.
- `Papers/arxiv_2103_06264/Knapsack.lean` — Section 5: Lemmas 8–9, Algorithms 5–7 (`LLP-Knapsack`, `LLP-IncrKnapsack2`, `Knapsack2`), `O(1)` incremental and `O(n)` full CREW parallel execution, Lemma 9 fixed-`S` lattice-linearity, counterexamples for dynamic `S` and single-table suboptimality under `x_a ⇒ x_b`, and the exact 2-state lattice-linear repair.
- `Papers/arxiv_2103_06264/Witnesses.lean` — concrete non-degenerate intended-domain witnesses inhabiting the main theorems and CREW programs across Sections 2–5.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2103_06264`.

| Paper item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:259`) | `Forbidden` | Forbidden coordinate `j` of a vector `G` for predicate `B` on sublattice `L` |
| Definition 2 (`main.tex:269`) | `IsLatticeLinear`, `isLatticeLinear_iff_inf_closed` | Lattice-linear predicates and meet-closure equivalence on finite lattices |
| Definition 3 (`main.tex:304`) | `AlphaForbidden`, `AlphaForbidden.forbidden`, `AlphaForbidden.le_of_feasible` | `α`-forbidden coordinates and domination of all feasible vectors `H ≥ G` |
| Lemma 1 (`lem:basic-LLP`, `main.tex:319`) | `alphaForbidden_ge_monotone`, `isLatticeLinear_ge_monotone`, `isLatticeLinear_ge_monotone_real`, `isLatticeLinear_and`, `isLatticeLinear_iAll`, `isLatticeLinear_pAll`, `isLatticeLinear_const_le` | Monotone lower-bound constraints and conjunctions preserve lattice-linearity |
| Algorithm 1 (`LLP`, `main.tex:375`) | `ValidAdvance`, `llpStep`, `llpRun`, `llpRun_isLeast_of_not_forbidden`, `llpRun_terminates_nat`, `getLeastFeasible`, `getLeastFeasible_spec`, `AsyncLLPStep`, `asyncLLPReachable_le_feasible`, `asyncLLPReachable_isLeast_of_not_forbidden` | Synchronous and asynchronous stale-read LLP correctness, termination, and unique least feasible vector |
| Section 2 examples (`main.tex:283, 358`) | `jobSchedulingPred`, `isLatticeLinear_jobSchedulingPred`, `sumGeOnePred`, `not_isLatticeLinear_sumGeOnePred` | Job scheduling is lattice-linear; `G[1] + G[2] ≥ 1` is not lattice-linear |
| Lemma 2 (`main.tex:486`) | `lisPre`, `lisEndLen`, `lisEndLen_isGreatest`, `exists_sortedLT_sublist_iff_le_lisGlobalLen`, `lisPred`, `lisEqPred`, `isLatticeLinear_lisPred`, `isLeast_lisPred_lisEndLen` | Lattice-linearity and exact least-vector optimality of the LIS predicate |
| Algorithm 2 (`LLP-LIS`, `main.tex:499`) | `llpLISStep`, `llpLISRun`, `llpLISRun_eq_min`, `llpLISRun_converges`, `lisEndLen_paper_example` | `Δ`-round synchronous convergence and verification on `[35, 38, 27, 45, 32] ↦ [1, 2, 1, 3, 2]` |
| Algorithm 3 (`LLP2-LIS`, `main.tex:516`) | `LLP2LISState`, `llp2LISStep`, `llp2LISRun`, `llp2LISRun_spec`, `llp2LISStep_stable_of_fixed`, `LLP2AsyncStep`, `llp2Async_invariant` | Single-write-per-index `fixed`-flag algorithm and asynchronous read-write safety |
| Lemma 3 (`main.tex:558`) | `llp2LISCREWProgram`, `exists_parallel_lis_rw_algorithm` | `O(Δ log n)` parallel read-write CREW algorithm (`Δ * (Nat.clog 2 n + 3)` steps) |
| Lemma 4 (`main.tex:595`) | `lisOddDirectPred`, `lisOddDPPred`, `isLatticeLinear_lisOddDirectPred`, `isLatticeLinear_lisOddDPPred`, `isLeast_lisOddDPPred_lisOddEndLen`, `lisGapDirectPred`, `lisGapDPPred`, `isLatticeLinear_lisGapDirectPred`, `isLatticeLinear_lisGapDPPred`, `isLeast_lisGapDPPred_lisGapEndLen` | Lattice-linearity and exact optimality for odd-integer LIS and gap-`k` LIS |
| Lemma 5 (`main.tex:648`) | `obstLitPred`, `isLatticeLinear_obstLitPred`, `obstPred`, `isLatticeLinear_obstPred`, `isLeast_obstPred_eq_optCost` | Lattice-linearity of both literal (`i ≤ k < j`) and repaired (`i ≤ k ≤ j`) OBST predicates, plus exact match to `Cslib.Algorithms.Lean.OptimalBST.optCost` |
| Algorithm 4 & Lemma 6 (`main.tex:670, 686`) | `obstCREWProgram`, `exists_parallel_obst_rw_algorithm` | `O(n log n)` parallel read-write CREW OBST algorithm (`n * (Nat.clog 2 n + 2)` steps) |
| Lemma 7 (`main.tex:711`) | `KeyNotParent`, `obstNoParentPred`, `isLatticeLinear_obstNoParentPred`, `isLeast_obstNoParentCost`, `SizeBalanced`, `obstSizeBalancedPred`, `isLatticeLinear_obstSizeBalancedPred`, `isLeast_obstSizeBalancedCost` | Lattice-linearity and exact optimality for constrained OBSTs (key-not-a-parent and size-balanced trees) |
| Section 4 Remark (`main.tex:730`) | `MatrixChainTree`, `matrixChainPred`, `isLatticeLinear_matrixChainPred`, `isLeast_matrixChainCost` | Matrix Chain Multiplication LLP formulation and exact optimality |
| Lemma 8 & Algorithm 5 (`main.tex:770, 782`) | `knapsackOpt`, `knapsackOpt_isGreatest`, `mem_cslibKnapsack_iff_le_knapsackOpt`, `knapsackPredOfLe`, `knapsackPred`, `isLatticeLinear_knapsackPredOfLe`, `isLatticeLinear_knapsackPred`, `isLeast_knapsackPred_knapsackOptTable` | Lattice-linearity and exact optimality of 0/1 Knapsack, bridged to `Cslib.Complexity.Knapsack` |
| Algorithms 6 & 7 (`main.tex:798, 857`) | `incrKnapsackPred`, `isLatticeLinear_incrKnapsackPred`, `incrKnapsackStep`, `isLeast_incrKnapsackStep`, `knapsack2`, `knapsack2_eq_knapsackOpt`, `incrKnapsackCREWProgram`, `exists_parallel_incrKnapsack_rw`, `knapsack2CREWProgram`, `exists_parallel_knapsack2_rw` | `O(1)`-step incremental knapsack update (`1` CREW step) and `O(n)`-step full `Knapsack2` (`n` CREW steps with `W + 1` processors) |
| Lemma 9 (`main.tex:885`) | `knapsackDepFixedSPred`, `isLatticeLinear_knapsackDepFixedS`, `isLatticeLinear_knapsackDepFixedS_all`, `knapsackPrecPred`, `isLatticeLinear_knapsackPrecPred`, `knapsackPrecOptVal_isGreatest`, `isLeast_knapsackPrecPred` | Fixed-`S` lattice-linearity, counterexamples for dynamic `S` and single-table suboptimality, and exact 2-state lattice-linear repair |
| Intended-domain witnesses | `witness_jobScheduling_nonvacuous`, `witness_lis_crew_and_constrained`, `witness_obst_and_matrixChain`, `witness_knapsack_crew_and_prec` | Concrete non-degenerate witnesses across Sections 2–5 |

## Formalization Notes

During formalization of `arXiv:2103.06264`, two discrepancies in the compiled LaTeX statements were identified, verified with compiling counterexamples under standard Lean axioms, and repaired so that all downstream results hold with exact optimality:

1. **OBST root index upper bound (`main.tex:642, 649, 674, 719`, `arXiv:2103.06264`):**
   - In Section 4 (the OBST recurrence, Lemma 5, Algorithm 4, and Lemma 7), the candidate root index $k$ is written with strict upper bound $i \le k < j$ rather than $i \le k \le j$.
   - The literal inequality predicate (`Papers.arxiv_2103_06264.obstLitPred`) remains lattice-linear (`Papers.arxiv_2103_06264.isLatticeLinear_obstLitPred`), but excluding $k = j$ omits optimal trees rooted at key $j$. In `Papers.arxiv_2103_06264.obstLitRecurrence_ne_optCost_counterexample`, on $n = 2$ with frequencies $p = (1, 2)$, every vector satisfying the literal $i \le k < j$ predicate has $G(1, 2) \ge 5$, whereas the true optimal BST cost (`Cslib.Algorithms.Lean.OptimalBST.optCost`) is $4$. Likewise, in Lemma 7(1) (`main.tex:719`), forbidding $k = i$ from the half-open interval $[i, j)$ leaves an empty candidate root set whenever $j = i + 1$ (`Papers.arxiv_2103_06264.obstNoParent_literal_empty_at_pair`).
   - **Repair:** Replacing $i \le k < j$ with the closed range $i \le k \le j$ yields lattice-linear predicates (`obstPred`, `obstNoParentPred`, `obstSizeBalancedPred`) whose unique least feasible vectors match `Cslib.Algorithms.Lean.OptimalBST.optCost` and the constrained tree optima exactly (`isLeast_obstPred_eq_optCost`, `exists_parallel_obst_rw_algorithm`, `isLeast_obstNoParentCost`, `isLeast_obstSizeBalancedCost`).

2. **Precedence-constrained 0/1 Knapsack recurrence (Lemma 9, `main.tex:877–896`, `arXiv:2103.06264`):**
   - At `main.tex:887`, the `i ≠ a` branch contains a minor typographical substitution writing $w_a \le w$ instead of $w_i \le w$. More substantially, at `main.tex:889–891`, the `i = a` branch conditions inclusion of item $a$ on membership $b \in S(i - 1, w - w_a)$ in a single auxiliary subset table $S$.
   - When $S$ is held fixed independently of $G$, the predicate `knapsackDepFixedSPred` is indeed lattice-linear (`Papers.arxiv_2103_06264.isLatticeLinear_knapsackDepFixedS`, `Papers.arxiv_2103_06264.isLatticeLinear_knapsackDepFixedS_all`).
   - However, under the intended semantics of $S$, two obstructions occur on the concrete 3-item instance $w = (2, 2, 2)$, $v = (2, 3, 10)$, $W = 4$, dependency $x_2 \Rightarrow x_0$ ($b = 0 < a = 2$):
     - If $S$ varies dynamically with the current vector $G$, the single-entry predicate $B(a, W)$ fails lattice-linearity (`Papers.arxiv_2103_06264.not_isLatticeLinear_knapsackDepDynamicS`).
     - Even if $S$ is fixed to record optimal unconstrained subsets on rows $0 \dots a - 1$, every optimal unconstrained subset of $\{0, 1\}$ at capacity $\le 2$ excludes $b = 0$ (since $\{1\}$ has value $3 > 2$), so the least feasible solution of Lemma 9's single-table recurrence gives $G(3, 4) = 5$, whereas the valid subset $\{0, 2\}$ satisfies weight $4 \le 4$ and $x_2 \Rightarrow x_0$ with value $12 > 5$ (`Papers.arxiv_2103_06264.knapsackDepFixedS_suboptimal_counterexample`).
   - **Repair:** Tracking an explicit Boolean bit `hasB` indicating whether item $b$ was selected (`Papers.arxiv_2103_06264.knapsackPrecPred` on `KnapsackPrecIdx n W = Fin (n + 1) × Fin (W + 1) × Bool`) restores both lattice-linearity (`Papers.arxiv_2103_06264.isLatticeLinear_knapsackPrecPred`) and exact combinatorial optimality (`Papers.arxiv_2103_06264.knapsackPrecOptVal_isGreatest`, `Papers.arxiv_2103_06264.isLeast_knapsackPrecPred`).
