# Formalization of `arXiv:2105.05250`: *Several special cases of a square problem*

## Formalization Notes

Formalization target: Yang Ji, *Several special cases of a square problem*, [`arXiv:2105.05250v1`](https://arxiv.org/abs/2105.05250) (`Several_special_cases_of_a_square_problem_revised_version.tex`).

### Formalization Notes on Theorem 3

1. **Unconditional Descent Equation Solvability at $n \equiv 1 \pmod 4$ (`Several_special_cases_of_a_square_problem_revised_version.tex`, lines 224–226 and 255–259)**:
   The proof of Theorem 3 reduces the geometric problem to showing that
   $$(a^2 + b^2)^2 + (n a b)^2 = e^2$$
   has no nontrivial integer solutions (with $a$ even, $b$ odd, $\gcd(a, b) = 1$) whenever both $n$ and $n^2 + 4$ are prime. While this holds unconditionally when $n \equiv 3 \pmod 4$ (for example $n = 3, 7, 47, 67, 103, 163, 167, \dots$), the Diophantine equation itself **does** admit nontrivial coprime solutions when $n \equiv 1 \pmod 4$ (even though $n = 5$ and $n^2 + 4 = 29$ are both prime):
   - **Minimal counterexample (`errata_theorem3_descent_eq_counterexample_5`)**: $(n, a, b, e) = (5, 4, 3, 65)$ satisfies $\gcd(4, 3) = 1$, $2 \mid 4$, $3 \equiv 1 \pmod 2$, and
     $$(4^2 + 3^2)^2 + (5 \cdot 4 \cdot 3)^2 = 25^2 + 60^2 = 65^2.$$
     Geometrically (`errata_theorem3_unit_square_two_rational_distances_5`), this produces the interior unit-square point $P = (1/5, 391/600) \in [0, 1]^2$ whose distance to the side $x = 0$ is $1/5$ (ratio $n = 5$) and whose distances to the two adjacent vertices $(0, 0)$ and $(0, 1)$ are the rational numbers $409/600$ and $241/600$ (though the remaining two vertex distances are irrational).
   - **Coprime non-divisible counterexample (`errata_theorem3_descent_eq_coprime_not_dvd_5`)**: $(n, a, b, e) = (5, 312, 35, 112681)$ satisfies $\gcd(312, 35) = 1$, $2 \mid 312$, $35$ odd, $5 \nmid 312^2 + 35^2$, and $(312^2 + 35^2)^2 + (5 \cdot 312 \cdot 35)^2 = 112681^2$. Thus assuming $n \nmid a^2 + b^2$ at a single level is insufficient when $n \equiv 1 \pmod 4$; one needs $n \nmid u^2 + v^2$ across all coprime pairs $(u, v)$ (which holds for all primes $n \equiv 3 \pmod 4$ and fails for all primes $n \equiv 1 \pmod 4$).

2. **Divisor Step $k = n^2 + 4$ (`Several_special_cases_of_a_square_problem_revised_version.tex`, lines 236–246)**:
   From the system
   $$(n^2 + 4)c^2 = k(n^2 a^2 + b^2), \qquad (n^2 + 4)d^2 = k(b^2 - 4a^2)$$
   with $\gcd(c, d) = 1$ and $n^2 + 4$ prime, the proof asserts that $k = n^2 + 4$, claiming that otherwise $c$ and $d$ would share a common factor. In general, $\gcd(c, d) = 1$ only implies $k \mid n^2 + 4$, leaving the prime case $k = 1$ (since $n^2 + 4$ is prime). Indeed, `errata_theorem3_divisor_k_eq_one_counterexample` exhibits $(n, a, b, c, d, k) = (5, 1, 2, 1, 0, 1)$ satisfying both equations with $\gcd(c, d) = 1$ and $k = 1 \ne 29$. Moreover, in the full descent, when $k = 1$ holds in the branch $n \mid v$ (`errata_theorem3_descent_eq_coprime_not_dvd_5`), $(a, b) = (312, 35)$ legitimately descends via $k = 1$ to $(4, 3)$ rather than reaching a contradiction modulo $4$ or $8$.

3. **Amended Statements Formalized**:
   In [`Theorem3AndRemarks.lean`](Papers/arxiv_2105_05250/Theorem3AndRemarks.lean), we formalize:
   - `exists_theorem3_descent_equation`: the faithful geometric reduction to $(a^2 + b^2)^2 + (n a b)^2 = e^2$ for all primes $n$ with $n^2 + 4$ prime.
   - `no_four_rational_distances_of_prime_ratio_mod_four_eq_three` and `no_four_rational_distances_of_prime_ratio_not_dvd`: the sharp amended Theorem 3 proved unconditionally under standard Lean axioms whenever $n \equiv 3 \pmod 4$ (for example $n = 3, 7, 47, 67, 103, 163, 167, \dots$; whether infinitely many primes $n$ have $n^2 + 4$ prime is an open special case of the Bunyakovsky conjecture, as noted in the manuscript's Acknowledgements Note 3) or more generally whenever $n$ divides no primitive sum of two squares.
   - Note that the original geometric conclusion of Theorem 3 might still hold for primes $n \equiv 1 \pmod 4$ (such as $n = 5$), because the surviving solutions $(a, b, e)$ to $(a^2 + b^2)^2 + (n a b)^2 = e^2$ (e.g. $(5, 4, 3, 65)$ and $(5, 312, 35, 112681)$) need not satisfy the remaining two vertex distance equations for $(z - x, z - y)$ and $(z - x, y)$.

## Source & Attribution

- **Title**: *Several special cases of a square problem*
- **Author(s)**: Yang Ji
- **Copyright**: Copyright © 2021 Yang Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05250 (`arXiv:2105.05250v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using `EuclideanSpace ℝ (Fin 2)` and `EuclideanGeometry.IsRationalDistanceSet` from `Mathlib` and `PaperLib`, and `PythagoreanTriple` from `Mathlib.NumberTheory.PythagoreanTriples`.

The geometric reduction and Fermat infinite descent proofs for the diagonals, edges (Theorem 1), midlines (Theorem 2), Remark 1 (whole-plane extensions), and Remark 2 (infinite unit-square family with three rational vertex distances) are formalized unconditionally. For Theorem 3 (side-length equal to $n$ times the distance from $P$ to a side-line, with $n$ and $n^2 + 4$ prime), the reduction to $(a^2 + b^2)^2 + (n a b)^2 = e^2$ is proved unconditionally, and the full infinite descent and non-existence theorem are proved unconditionally under the sharp congruence $n \equiv 3 \pmod 4$ (see `## Formalization Notes` for why the unguarded $n \equiv 1 \pmod 4$ descent step fails and for compiling counterexamples at $n = 5$). The informal probabilistic heuristic in Section 1 and the non-constructive reference remarks in Section 3 / Acknowledgements are prose discussions without theorem statements.

## Module Map

All five modules live under the namespace `Papers.arxiv_2105_05250` in `Papers/arxiv_2105_05250/`:

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2105_05250/Preliminaries.lean) | Square vertices, `IsRationalDistanceSet` bridge, denominator clearing & minimality, parity lemma, diagonal obstruction, double Pythagorean parameterization | `HasFourRationalVertexDistances`, `exists_primitive_integral_square_of_rational`, `no_four_rational_distances_on_diagonal_lines`, `exists_abcd_of_primitive_integral_square` |
| [`Theorem1.lean`](Papers/arxiv_2105_05250/Theorem1.lean) | Fermat's infinite descent for $(a^2 + b^2)^2 + (a b)^2 = e^2$ and Theorem 1 (edge lines & unit-square edges) | `no_solution_sq_add_sq_sq_add_mul_sq`, `no_four_rational_distances_on_edge_lines`, `no_four_rational_distances_on_unit_square_edges` |
| [`Theorem2.lean`](Papers/arxiv_2105_05250/Theorem2.lean) | Midline $4 \mid z$ lemma, Fermat's infinite descent for $(a^2 + b^2)^2 + (2 a b)^2 = e^2$, and Theorem 2 (midlines & unit-square midlines) | `four_dvd_z_of_midline`, `no_solution_sq_add_sq_sq_add_two_mul_sq`, `no_four_rational_distances_on_midlines`, `no_four_rational_distances_on_unit_square_midlines` |
| [`Theorem3Reduction.lean`](Papers/arxiv_2105_05250/Theorem3Reduction.lean) | Reduction of Theorem 3's prime side-to-distance ratio case to $(a^2 + b^2)^2 + (n a b)^2 = e^2$ | `exists_theorem3_descent_equation` |
| [`Theorem3AndRemarks.lean`](Papers/arxiv_2105_05250/Theorem3AndRemarks.lean) | Fermat descent and sharp amended Theorem 3 ($n \equiv 3 \pmod 4$), compiling counterexamples at $n = 5$, and Remark 2 infinite three-rational-distance family | `no_solution_theorem3_eq_of_mod_four_eq_three`, `no_four_rational_distances_of_prime_ratio_mod_four_eq_three`, `errata_theorem3_descent_eq_counterexample_5`, `remark2_infinite_points_with_three_rational_distances` |
