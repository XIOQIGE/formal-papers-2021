# A Note on the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals

Lean 4 formalization of the mathematical theory, bounds, graph and congruence characterizations,
and four exact Hilbert-basis algorithms for homogeneous linear Diophantine equations over $\mathbb{N}$
presented in Valeriu Motroi and Ștefan Ciobâcă, *"A Note on the Performance of Algorithms for
Solving Linear Diophantine Equations in the Naturals"* (`arXiv:2104.05200`, 2021).

All definitions and proofs live inside `namespace Papers.arxiv_2104_05200`, re-exported by
[`Papers/arxiv_2104_05200.lean`](Papers/arxiv_2104_05200/), and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` and no external axioms.

**Scope note:** All mathematical definitions, equivalences, bounds, graph/congruence
characterizations, executable algorithms, soundness/completeness/non-duplication theorems, and
concrete solution witnesses from Sections 1–2 and Equation (6) of Section 4 are formalized.
Empirical C++ wall-clock runtime benchmarks and benchmark plots in Sections 3–4 and Appendix
Figures 1–4 are experimental measurements outside the scope of formal proof. Four small
discrepancies in the paper's Section 2.2 prose, Figure 2 initialization, and Figure 3 pseudocode
are documented with compiling counterexample witnesses and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title:** *A Note on the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals*
- **Author(s):** Valeriu Motroi, Ștefan Ciobâcă
- **Copyright:** Copyright © 2021 Valeriu Motroi, Ștefan Ciobâcă (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2104.05200 (`arXiv:2104.05200v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Role |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2104_05200/Defs.lean) | Equations (1)–(3), signed defect, `AddSubmonoid` of solutions, `Minimal` Hilbert-basis elements, weight bounds, and proposals |
| [`Bounds.lean`](Papers/arxiv_2104_05200/Bounds.lean) | Hilbert-basis generation and uniqueness, sign-directed greedy chains, Lambert's sum bounds, Huet's coordinatewise bounds, and finiteness |
| [`Lexicographic.lean`](Papers/arxiv_2104_05200/Lexicographic.lean) | Lexicographic enumeration (`lexAlg`, Figure 1), Lambert budget pruning (`lexAlgLambert`), `(n - 1)` elimination (`lexAlgElim1`), and `(n - 2)` extended-Euclidean parameterization |
| [`Completion.lean`](Papers/arxiv_2104_05200/Completion.lean) | Fortenbacher completion steps, Guckenbiehl–Herold unique-derivation criterion, repaired BFS completion (`compAlg`, Figure 2), and Section 2.2 / Figure 2 counterexamples |
| [`Graph.lean`](Papers/arxiv_2104_05200/Graph.lean) | Clausen–Fortenbacher defect digraph (`Quiver`), cycle-to-minimal-solution characterization, and defect-indexed BFS solver (`graphAlg = compAlg`) |
| [`Slopes.lean`](Papers/arxiv_2104_05200/Slopes.lean) | Equations (4)–(5), 2D Pareto-minimal characterization, repaired Filgueiras–Tomás Slopes algorithm (`slopesAlg`, Figure 3), four-algorithm agreement, Figure 3 counterexamples, and concrete witnesses (including Equation (6)) |

## Mathematical Content & Source Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2104_05200`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eqs. (1)–(3), homogeneous LDEs and signed weights (`main.tex:114-177`) | `defect`, `IsLdeSolution`, `IsSplitLdeSolution`, `IsWeightSolution`, `isLdeSolution_iff_isWeightSolution`, `isSplitLdeSolution_iff_isWeightSolution` |
| Solution monoid & minimal solutions / Hilbert basis (`main.tex:141-148`) | `solutionSubmonoid`, `IsNonzeroSolution`, `IsMinimalSolution`, `solutionSubmonoid_eq_closure_minimalSolutions`, `minimalSolutions_subset_of_closure_eq`, `finite_minimalSolutions` |
| Huet's coordinatewise bounds (`main.tex:153-157`) | `huet_bound_pos`, `huet_bound_neg`, `huet_bound_split`, `minimalCoordBound`, `coord_le_minimalCoordBound` |
| Lambert's tighter coordinate-sum bounds (`main.tex:157-159`) | `SignedChain`, `exists_signedChain`, `SignedChain.defect_bounds`, `SignedChain.defect_injOn`, `lambert_bound_pos`, `lambert_bound_neg`, `lambert_bound_split` |
| Lexicographic algorithm & online filtering (`main.tex:148-153, 166-184`, Fig. 1 `main.tex:186-209`) | `toLex_lt_of_lt`, `filterMinimal`, `filterMinimal_mem_iff`, `filterMinimal_nodup`, `lexAlg`, `lexAlg_mem_iff`, `lexAlg_nodup`, `lexAlgLambert`, `lexAlgLambert_mem_iff`, `lexAlgLambert_nodup` |
| `(n - 1)` variable elimination & `(n - 2)` extended GCD (`main.tex:159-166`) | `solveLastVar`, `solveLastVar_eq_some_iff`, `lexAlgElim1`, `lexAlgElim1_mem_iff`, `lexAlgElim1_nodup`, `exists_int_sol_twoVar_iff`, `twoVar_int_sol_iff_param`, `twoVar_nat_sol_iff_param` |
| Fortenbacher completion & proposals (`main.tex:211-234`) | `IsProposal`, `IsIrreducibleProposal`, `CompletionStep`, `isProposal_of_completionStep`, `not_le_minimalSolution_of_not_irreducible`, `isMinimalSolution_of_irreducible_step_zero` |
| Guckenbiehl–Herold criterion & unique derivation (`main.tex:234-241`) | `GHStep`, `GHDerivation`, `exists_ghDerivation_of_minimal`, `ghDerivation_unique`, `ghStep_parent_unique`, `prose_gh_rule_incomplete_counterexample` |
| Repaired completion algorithm (`main.tex:243-291`, Fig. 2) | `ghExpand`, `mem_ghExpand_iff`, `ghExpand_nodup`, `compAlg`, `compAlg_mem_iff`, `compAlg_nodup`, `fig2_dual_init_duplicates_counterexample` |
| Clausen–Fortenbacher defect digraph (`main.tex:293-313`) | `DefectNode`, `DefectEdge`, `instQuiverDefectNode`, `walkCount`, `defect_walkCount`, `isWeightSolution_walkCount_cycle`, `exists_cycle_of_isMinimalSolution`, `not_isMinimalSolution_walkCount_iff` |
| Graph-based solver (`main.tex:293-313`) | `GraphState`, `defectStepNode`, `graphAlg`, `graphAlg_eq_compAlg`, `graphAlg_mem_iff`, `graphAlg_nodup` |
| Eqs. (4)–(5) & 2D Pareto frontier (`main.tex:315-337`) | `IsLde3Sol`, `IsLde3IntSol`, `IsLde3Congruence`, `lde3_intSol_iff_congruence`, `lde3_natSol_iff_congruence_of_nonneg`, `IsMinimalHom3Sol`, `IsParetoMinimal2D`, `isMinimalHom3Sol_iff_paretoMinimal2D` |
| Repaired Filgueiras–Tomás Slopes algorithm (`main.tex:339-363`, Fig. 3) | `slopesMultiplier`, `slopesMultiplier_spec`, `slopesInner`, `slopesOuter`, `slopesAlg`, `slopesAlg_mem_iff`, `slopesAlg_pairwise_z_lt_y_gt`, `slopesAlg_nodup`, `four_algorithms_agree_hom3`, `fig3_multiplier_arg_order_counterexample`, `fig3_dy_zero_nonminimal_counterexample`, `slopesAlg_concrete_witness` |
| Eq. (6) 8-variable benchmark equation (`main.tex:477-479`) | `eqToSolveWeights`, `eqToSolve_minimalSolution_witness` |

## Formalization Notes

During formalization of `arXiv:2104.05200`, four minor presentation discrepancies were identified
in the prose and pseudocode of Section 2 (`main.tex`). Each is accompanied by a verified
counterexample theorem under standard Lean axioms and a sharp repair proved sound and complete.

1. **Section 2.2 prose description of the Guckenbiehl–Herold step (`main.tex:237-240`, `arXiv:2104.05200`):**
   The prose states that a proposal $p$ with negative (respectively positive) defect must not be
   incremented at position $i$ if there exists $k > i$ with $w_k > 0$ (respectively $w_k < 0$),
   omitting the requirement $p_k > 0$ (which is present in Figure 2's `if p[i] > 0 break` loop at
   `main.tex:277-278`). Under the literal prose condition, for $w = (1, 1, -1)$ (i.e.,
   $x_0 + x_1 = x_2$), coordinate $0$ can never be incremented because $k = 1 > 0$ satisfies
   $w_1 = 1 > 0$, even though $(1, 0, 1)$ is a minimal solution.
   - **Counterexample witness:** `Papers.arxiv_2104_05200.prose_gh_rule_incomplete_counterexample`
     (defined against `Papers.arxiv_2104_05200.LiteralProseGHStep`).
   - **Repair:** `Papers.arxiv_2104_05200.GHStep` requires $p_k = 0$ for all $k > i$ of the
     same weight sign (matching Figure 2's `break` condition), yielding a unique derivation for
     every minimal solution (`exists_ghDerivation_of_minimal`, `ghDerivation_unique`).

2. **Figure 2 (`CompAlg`) initialization (`main.tex:253-257`, `arXiv:2104.05200`):**
   Figure 2 initializes `pSet` with unit vectors $e_i$ for *all* variables $1 \le i \le n$ (both
   positive and negative weights). Because a minimal solution $s$ with both positive and negative
   support has one valid Guckenbiehl–Herold derivation starting from a positive unit vector and a
   second symmetric derivation starting from a negative unit vector, the unguarded dual
   initialization generates each minimal solution twice.
   - **Counterexample witness:** `Papers.arxiv_2104_05200.fig2_dual_init_duplicates_counterexample`
     (on $x_1 - x_2 = 0$, both $e_0$ and $e_1$ reach the unique minimal solution `(1, 1)` in one
     step).
   - **Repair:** `Papers.arxiv_2104_05200.compAlg` initializes the frontier exclusively with
     unit vectors of positive weight (`0 < w i`), which guarantees exact enumeration without
     duplicates (`compAlg_mem_iff`, `compAlg_nodup`).

3. **Figure 3 (`Slopes`) `multiplier` argument order (`main.tex:347, 359`, `arXiv:2104.05200`):**
   Line 359 defines `multiplier(a, b)` as $m_b$ where $\gcd(a, b) = m_a a + m_b b$ (matching
   Mathlib's `Nat.gcdB a b`), while line 347 invokes `multiplier(b, a)` instead of
   `multiplier(a, b)`. Evaluating line 347 verbatim on $(a, b, c) = (5, 2, 3)$ produces
   $(x, y, z) = (1, 2, 1)$, which does not satisfy $5x = 2y + 3z$.
   - **Counterexample witness:** `Papers.arxiv_2104_05200.fig3_multiplier_arg_order_counterexample`.
   - **Repair:** `Papers.arxiv_2104_05200.slopesAlg` calls `slopesMultiplier a b`
     (`= Nat.gcdB a b`), satisfying `slopesMultiplier_spec`.

4. **Figure 3 (`Slopes`) unguarded emission when `dy = 0` (`main.tex:349`, `arXiv:2104.05200`):**
   Line 349 unconditionally appends $((b y + c z) / a, y, z)$ after setting $y = y_{\max} - d_y$
   and $z = d_z$. When $d_y = 0$, this yields $y = y_{\max}$ and $z = d_z > 0$, which is strictly
   above the left endpoint $(b/\gcd(a,b), y_{\max}, 0)$ and hence non-minimal. On
   $(a, b, c) = (6, 4, 3)$, $d_y = 0$ and the emitted triple $(3, 3, 2) = (2, 3, 0) + (1, 0, 2)$
   is reducible.
   - **Counterexample witness:** `Papers.arxiv_2104_05200.fig3_dy_zero_nonminimal_counterexample`.
   - **Repair:** `Papers.arxiv_2104_05200.slopesAlg` guards the third triple and outer loop on
     `dy ≠ 0`, yielding the exact strictly ordered, duplicate-free set of minimal solutions
     (`slopesAlg_mem_iff`, `slopesAlg_pairwise_z_lt_y_gt`, `slopesAlg_nodup`).
