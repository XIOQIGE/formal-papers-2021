# Automating John P. D'Angelo's method to study Complete Polynomial Sequences (`arXiv:2111.02832v1`)

Lean 4 formalization of Shalosh B. Ekhad and Doron Zeilberger, *Automating John P. D'Angelo's method to study Complete Polynomial Sequences* (`arXiv:2111.02832v1`, written November 3, 2021; `main.tex`).

## Source & Attribution

- **Title**: *Automating John P. D'Angelo's method to study Complete Polynomial Sequences*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2021 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02832v1 (`arXiv:2111.02832v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers.arxiv_2111_02832` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- Covers the general framework (multiplicity-threshold distinct-value representations, generating-function coefficient identity, Graham finiteness of the exceptional set, and existence of $\lambda_{j_0, C}(p)$), the full inductive cutoff algorithm and termination theorem (`exists_dangelo_cutoff`), all eight exact binomial-coefficient exceptional values $\lambda_{j_0, 1}\binom{j+k}{k}$ for $k \in \{2, 3, 4, 5\}$ and $j_0 \in \{0, 1\}$, Sprague's theorem $\lambda(j^2) = 128$, Graham's theorem $\lambda(j^3) = 12758$, non-representability of $5134240$ as a sum of distinct positive fourth powers together with Graham's lower bound $\lambda(j^4) > 2400000$, and the general characterization of $\lambda_{j_0, C}(j^k)$ for all $k \ge 1, j_0 \ge 0, C \ge 1$. Higher-degree OEIS A001661 values $\lambda(j^k)$ ($k \in \{4, 5, 6, 7\}$) are covered via the general characterization theorem `largestExceptionalValue_monomial_eq_iff` rather than large-scale search tables.

## Formalization Notes

A few minor clarifications and adjustments were recorded while formalizing the manuscript in Lean 4:

- **Degree hypothesis in `exists_dangelo_cutoff`**: In the section *Formalizing John D'Angelo's algorithm*, the cutoff existence argument notes that $p(N) - p(N - 3)$ and $2p(N - 3) - p(N + 1)$ have positive leading coefficients so that eventually $p(N) - p(N - 3) \ge N_0$ and $2p(N - 3) - p(N + 1) > 0$. For a linear polynomial $p(N) = aN + b$ ($a > 0$), however, the difference $p(N) - p(N - 3) = 3a$ is constant rather than growing with $N$, so it need not exceed an arbitrary threshold $N_0$. Accordingly, `exists_dangelo_cutoff` explicitly assumes `2 ≤ (f : ℚ[X]).natDegree`, which holds for all target polynomial sequences in the paper (powers $j^k$ and binomial polynomials $\binom{j+k}{k}$ with $k \ge 2$).
- **Base-case interval for the inductive step**: In the same section, the base cases for the induction are described informally as "all the integers from $N_0$ to $p(N_1)$." Since $N_0$ itself is the largest exceptional value (not representable in at least $C$ ways), the inductive base cases are precisely the integers in the half-open interval $(N_0, p(N_1)]$, i.e., $N_0 < y \le p(N_1)$, as stated in `dangelo_cutoff_induction` and `largestExceptionalValue_eq_of_dangelo_cutoff`.
- **Minor manuscript typos**:
  - In the Abstract, "outputs the smallest integer not representable" is a slip for "largest integer not representable," matching the definition of $\lambda_{j_0, C}(p)$ throughout the Introduction and Outputs specification.
  - In the Introduction, the prose listing of the $j_0 = 1$ companion sequence prints `233319` (with an extra digit `3`) for $k = 4$, whereas the displayed equation immediately above gives the correct value $\lambda_{1,1}\binom{j+4}{4} = 23319$, confirmed in `largestExceptionalValue_binomial_four_one`.

## Module & Section Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Introduction & Definitions ($\lambda_{j_0, C}(p)$, $S(y)$, $\prod_{j=j_0}^\infty (1+q^{p(j)})$) | `Papers/arxiv_2111_02832/Defs.lean` | `distinctWaysFrom`, `distinctWaysFrom_eq_coeff_genFun`, `IsRepresentableAtLeast`, `exceptionalSet`, `bddAbove_exceptionalSet`, `largestExceptionalValue`, `largestExceptionalValue_eq_iff`, `monomialIntValued`, `binomialSeqPoly` |
| Formalizing John D'Angelo's algorithm (cutoff induction & termination) | `Papers/arxiv_2111_02832/InductiveCutoff.lean` | `distinctWaysFrom_sub_le`, `isRepresentableAtLeast_of_sub_mem`, `existsUnique_interval_index`, `dangelo_step_bounds`, `dangelo_inductive_step`, `dangelo_cutoff_induction`, `largestExceptionalValue_eq_of_dangelo_cutoff`, `exists_dangelo_cutoff` |
| Step 1 & base-case verification (`N₀ < y ≤ p(N₁)`) | `Papers/arxiv_2111_02832/BitmaskVerification.lean` | `prefixReachMask`, `testBit_prefixReachMask_iff`, `intervalMask`, `forall_prefixSubsetSums_of_bitmask`, `largestExceptionalValue_one_eq_of_cert` |
| Introduction ($\lambda_{j_0, 1}\binom{j+k}{k}$ for $k = 2, 3, 4, 5$, $j_0 = 0, 1$) | `Papers/arxiv_2111_02832/BinomialValues.lean` | `largestExceptionalValue_binomial_two_zero` (`33`), `largestExceptionalValue_binomial_two_one` (`50`), `largestExceptionalValue_binomial_three_zero` (`558`), `largestExceptionalValue_binomial_three_one` (`897`), `largestExceptionalValue_binomial_four_zero` (`12659`), `largestExceptionalValue_binomial_four_one` (`23319`), `largestExceptionalValue_binomial_five_zero` (`120838`), `largestExceptionalValue_binomial_five_one` (`291217`) |
| Introduction ($\lambda(j^2) = 128$, $\lambda(j^3) = 12758$, $\lambda(j^4) > 2400000$, OEIS A001661) | `Papers/arxiv_2111_02832/PowerValues.lean` | `largestExceptionalValue_monomial_zero_eq_one`, `largestExceptionalValue_sq_zero`, `largestExceptionalValue_sq_one`, `largestExceptionalValue_cube_zero`, `largestExceptionalValue_cube_one`, `not_isRepresentableAtLeast_pow_four_5134240`, `two_four_hundred_thousand_lt_largestExceptionalValue_pow_four`, `largestExceptionalValue_monomial_eq_iff` |
