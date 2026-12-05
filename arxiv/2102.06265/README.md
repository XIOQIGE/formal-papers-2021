# Fair Robust Assignment using Redundancy (`arXiv:2102.06265`)

## Source & Attribution

- **Title**: *Fair Robust Assignment using Redundancy*
- **Author(s)**: Matthew Malencia, Vijay Kumar, George Pappas, Amanda Prorok
- **Copyright**: Copyright © 2021 Matthew Malencia, Vijay Kumar, George Pappas, Amanda Prorok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06265v1 (`arXiv:2102.06265v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes Matthew Malencia, Vijay Kumar, George Pappas, and Amanda Prorok,
*Fair Robust Assignment using Redundancy* (`arXiv:2102.06265`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axioms.

All sound definitions, problem formulations, truncation equivalences, Algorithm 1 size and
half-interval complexity bounds, and Appendix A results (Definition 2 for marginal decrease,
Definition 3 for supermodularity, and Lemma 1) are proved in full. However, the main
cost-optimality guarantee of **Theorem 1** (`main.tex:281-288`) and the relaxation-factor
formula **Eq. (6)** (`main.tex:293`) do not hold as stated: both are formally refuted under all
standing and local hypotheses of the paper (with a joint non-vacuity witness), and two sharp
repaired theorems covering the valid regimes (unconstrained SATURATE with the task-count factor
`M` and integer-floored threshold, and homogeneous task-local agents under the partition-matroid
constraint) are proved unconditionally under standard Lean axioms.

## Refuted Key Results

- **Theorem 1** (`main.tex:281-288`, `arXiv:2102.06265`) — refuted by
  `Papers.arxiv_2102_06265.theorem_1_refuted_partition_constraint` (all tie-breaking rules and
  all `r : ℝ`, with quantitative cost gap `6 < 10` in
  `Papers.arxiv_2102_06265.theorem_1_refuted_cost_gap`) and
  `Papers.arxiv_2102_06265.theorem_1_refuted_concrete_gra` (concrete executable GRA with
  `paperAlpha`), paired with standing-hypothesis non-vacuity witness
  `Papers.arxiv_2102_06265.theorem_1_standing_hypotheses_nonvacuous` and mutual-independence
  certificate `Papers.arxiv_2102_06265.ceRandomCost_mutually_independent`. Under Problem 1's
  partition-matroid agent-exclusivity constraint (`∀ i, |{j | (i, j) ∈ A ∪ O}| ≤ 1`), the
  cost-optimality guarantee `max_j J_j(A_f) ≤ min_{|A| ≤ N_d - M} max_j J_j(A)` (and a fortiori
  `≤ min_{|A| ≤ N_d} max_j J_j(A)`) fails on a mutually independent, strictly positive
  integer-valued first-come first-to-serve expected-minimum instance satisfying all standing and
  local hypotheses. Downstream results not formalized (depend on refuted Theorem 1): None (no
  subsequent formal theorems in `main.tex` depend on Theorem 1; Section V consists of empirical
  simulations and Appendix A is independent and formalized in full).
- **Eq. (6)** (Theorem 1 proof bound, `main.tex:291-295`, `arXiv:2102.06265`) — refuted by
  `Papers.arxiv_2102_06265.eq_alpha_refuted_unconstrained`. Even when the partition-matroid
  agent-exclusivity constraint is removed entirely, the stated relaxation factor
  `α = 1 + log(max_j J_j(∅) - 1)` fails on a 6-task positive-integer supermodular instance with
  `J_j ∈ {1, 2}` (where `α = 1`, yet unconstrained greedy requires `3 > 2 = OPT`).

## Formalization Notes

1. **Partition-matroid agent conflict in Theorem 1 (`main.tex:281-288`, `arXiv:2102.06265`)**:
   Problem 1 (`main.tex:203-214`) enforces the partition-matroid constraint that each agent may be
   assigned to at most one task (`∀ i, |{j | (i, j) ∈ A ∪ O}| ≤ 1`), whereas Wolsey's
   submodular-cover greedy bound applies to unconstrained ground sets closed under union. On the
   explicit instance in `Theorem1Refutation.lean` (`N = 25` agents, `M = 2` tasks, `N_d = 5`,
   initial assignment `O = {(0, 0), (1, 1)}`, mutually independent positive-integer costs on
   `Fin 2 × Fin 2` with `J_0 ∈ {2, 6, 10, 18}` and `J_1 ∈ {6, 17}`, satisfying
   `N_d ≤ (N - M) / α + M`), the optimal redundant assignment `{(3, 0), (4, 0), (2, 1)}` of size
   `3 = N_d - M` attains worst-case cost `6`. For every threshold `ξ < 10`, greedy uniquely
   selects `(2, 0)` at step 0, locking agent `2` out of task `1` so task `1` remains stuck at
   cost `17 > ξ`. For every threshold `ξ ≥ 10`, greedy stops as soon as `J_0 ≤ 10 ≤ ξ`, never
   assigning both agents `3` and `4` to task `0`. Consequently, for every `r : ℝ` and every
   tie-breaking rule, Algorithm 1 returns an assignment with worst-case cost at least `10 > 6`
   (`Papers.arxiv_2102_06265.theorem_1_refuted_partition_constraint`,
   `Papers.arxiv_2102_06265.theorem_1_refuted_concrete_gra`, and
   `Papers.arxiv_2102_06265.theorem_1_refuted_cost_gap`).

2. **Missing task-count factor `M` in Eq. (6) and non-integer midpoint `ξ` (`main.tex:291-295, 312`,
   `arXiv:2102.06265`)**:
   In the proof of Theorem 1 (`main.tex:291`), the penultimate residual gap
   `\bar{J}(A_{k-1}) - ξ` for the averaged objective
   `\bar{J}(A) = (1 / M) ∑_j max(J_j(A), ξ)` is bounded below by `1` for integer-valued `J_j`.
   Because `\bar{J}` divides by `M`, its minimum positive gap above an integer threshold `ξ` is
   `1 / M` rather than `1` (and for the dyadic non-integer midpoint `ξ = (ξ_min + ξ_max) / 2` in
   Algorithm 1 line 6, the gap can be even smaller). Dropping the agent-exclusivity constraint on
   `M = 6` tasks with `J_j ∈ {1, 2}` yields `paperAlpha = 1 + log(2 - 1) = 1`, yet unconstrained
   greedy takes `3` elements while the optimum takes `2`
   (`Papers.arxiv_2102_06265.eq_alpha_refuted_unconstrained`). Two sharp positive theorems recover
   exact guarantees in the valid regimes:
   - **Unconstrained SATURATE** (`Papers.arxiv_2102_06265.fsra_unconstrained_sharp_repair`):
     without the partition-matroid constraint, flooring `ξ ↦ ⌊ξ⌋₊` in `avgTruncatedCost` and
     setting `α = 1 + log(M * (max_j J_j(∅) - 1))` guarantees both
     `max_j J_j(A_f) ≤ min_{|A| ≤ N_d - M} max_j J_j(A)` and `|A_f| ≤ α (N_d - M)`.
   - **Homogeneous task-local agents with partition matroid**
     (`Papers.arxiv_2102_06265.fsra_homogeneous_exact`): when redundant agents are homogeneous
     and each task cost `J_j(A) = f_j(|{i | (i, j) ∈ A}|)` is antitone, discrete-convex, and
     positive integer-valued with `N_d ≤ N`, partition-constrained GRA is exact (`α = 1`) and
     Algorithm 1 returns an optimal FSRA-feasible assignment.

3. **Standing monotonicity and budget notation (`main.tex:109, 262, 283-286`)**:
   - The claim at `main.tex:262` that lower truncation `max(J_j(A), ξ)` preserves supermodularity
     relies on the standing monotonicity assumption of redundant assignment stated in the abstract
     (`main.tex:109`: additional agents never worsen task costs, i.e., `Antitone (J j)`), which is
     stated explicitly in `Papers.arxiv_2102_06265.IsSupermodular.max_const` and
     `isSupermodular_avgTruncatedCost`.
   - Theorem 1 (`main.tex:283-284`) writes `|A| ≤ N_d` and `|A_f| ≤ α N_d`, whereas Problem 1
     (`main.tex:210`) and Algorithm 1 (`main.tex:314`) use the redundant-agent budget `N_d - M`
     (so total deployment size `|A ∪ O| ≤ N_d` and `|A_f ∪ O| ≤ α N_d` for `α ≥ 1`, proved in
     `Papers.arxiv_2102_06265.fsraAlgorithm_total_card_le`).
   - Algorithm 1's half-interval search executes exactly `⌊log₂(M max_j J_j(∅))⌋ + 1 ≤ 1 + log₂(M max_j J_j(∅))`
     iterations (`Papers.arxiv_2102_06265.fsraAlgorithmIters_eq_log_add_one`), yielding total
     evaluation bound `(1 + log₂(M V)) * B * N * M * S` for any per-call step budget `B`
     (`Papers.arxiv_2102_06265.fsraAlgorithm_evals_le`).

4. **Empirical evaluation (`main.tex:325-384`)**:
   Section V reports Monte Carlo simulation experiments rather than formal theorems; the
   analytical observation at `main.tex:373` that adding redundant agents never worsens either the
   average or maximum task cost is formalized in
   `Papers.arxiv_2102_06265.avg_and_max_improve_of_antitone`.

## Module Structure & Source Correspondence

| Module | Compiled source items (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Supermodularity.lean` | Appendix A Definition 2 (marginal decrease, L409–414), Definition 3 (supermodularity, L416–421), Lemma 1 (L423–432); Expected-min cost (L216, L327, L373) | `marginalDecrease`, `IsSupermodular`, `isSupermodular_iff_neg_isSubmodular`, `isSupermodular_iff_neg_tauCeti_isSubmodular`, `exists_not_isSupermodular_maxCost`, `expectedMinCost`, `isSupermodular_expectedMinCost`, `avg_and_max_improve_of_antitone` |
| `Problem.lean` | Section II Definition 1 (L165–177), Eq. (1) (L167–176); Section III Problem 1 (L203–214), Eq. (2) (L205–213); Section IV.A–B Eq. (3) (L226–232), Eq. (4) (L238–245), Eq. (5) (L264–270) | `IsFairAssignmentFeasible`, `IsFairAssignmentOptimal`, `isFairAssignmentOptimal_iff_min_maxCost`, `IsInitialAssignment`, `IsFSRAFeasible`, `IsFSRAOptimal`, `IsRelaxedFSRAFeasible`, `avgTruncatedCost`, `isSupermodular_avgTruncatedCost`, `isSubproblemFeasible_iff_truncated` |
| `Algorithm.lean` | Section IV.B Algorithm 1 (L302–323), GRA (L274), size & complexity bounds in Theorem 1 (L284–288, L298), Wolsey cover bound (L291–296) | `IsGreedyCoverRun`, `greedyCover`, `gra`, `fsraAlgorithm`, `fsraAlgorithm_card_le`, `fsraAlgorithm_total_card_le`, `fsraAlgorithmIters_eq_log_add_one`, `fsraAlgorithm_evals_le`, `fsraAlgorithm_sound_of_oracle`, `wolsey_greedyCoverRun_real`, `wolsey_greedyCoverRun_int` |
| `Theorem1Refutation.lean` | Section IV.B Theorem 1 (L281–288) and Eq. (6) (L291–295) refutations, standing-hypothesis witness, and sharp repairs | `theorem_1_standing_hypotheses_nonvacuous`, `ceRandomCost_mutually_independent`, `theorem_1_refuted_partition_constraint`, `theorem_1_refuted_concrete_gra`, `eq_alpha_refuted_unconstrained`, `fsra_unconstrained_sharp_repair`, `fsra_homogeneous_exact` |

## Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.Submodular.Basic` (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`,
  `marginalGain`, `isSubmodular_iff_marginalGain_le`, `IsSubmodular.sub_le_sum_marginalGain_of_monotone`,
  `IsSubmodular.min_const`, `isSubmodular_const`, `isSubmodular_sum`)
- `CslibFrontier.Algorithms.Lean.Submodular.Greedy` (`Cslib.Algorithms.Lean.Submodular.scanCandidates`
  and its optimality/membership specification lemmas)
- `TauCeti.Order.Lattice.Submodular` (`TauCeti.IsSubmodular` and `TauCeti.isSubmodular_def`)
