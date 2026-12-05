# Faulhaber's Formula, Odd Bernoulli Numbers, and the Method of Partial Sums (`arXiv:2106.14607v1`)

Complete Lean 4 formalization of Ryan Zielinski, *"Faulhaber's Formula, Odd Bernoulli Numbers, and the Method of Partial Sums"* (`arXiv:2106.14607v1`, published in *Integers* 22 (2022) #A78), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, and explicit identities in `main.tex` (`arXiv:2106.14607v1`):

1. **Power sums and the method of partial sums** ([`PowerSums.lean`](Papers/arxiv_2106_14607/PowerSums.lean)):
   - Rational power sums `powerSum m n` ($S_m(n) = \sum_{k=1}^n k^m \in \mathbb{Q}$) and Bernoulli-number polynomials `powerSumPoly m` ($S_m(X) \in \mathbb{Q}[X]$).
   - Small-exponent formulas `(1)` and `(2)` (`powerSum_one_left` through `powerSum_five_left`), the Bernoulli-number formula `(3)` (`powerSum_eq_bernoulli_sum`), and the Bernoulli-polynomial difference formula `(7-1)` (`powerSum_eq_bernoulliPoly_sub`).
   - **Proposition 1** (`powerSum_add_sum_powerSum`): $S_{m+1}(n) + \sum_{k=1}^n S_m(k) = (n + 1) S_m(n)$.
   - **Lemma** (`add_half_mul_powerSum_one_sq`, `add_half_mul_powerSum_two`): quadratic coupling identities linking $(n + 1/2)$, $S_1(n)$, and $S_2(n)$, together with polynomial representations `(7)` of $(S_2(n))^2$ and $(S_{2m}(n))^2$ in $S_1(n)$ (`powerSum_two_sq_eq_poly`, `powerSum_even_sq_eq_poly`).

2. **Partial-sum recurrences and the He–Ricci recurrence** ([`BernoulliRecurrence.lean`](Papers/arxiv_2106_14607/BernoulliRecurrence.lean)):
   - General partial-sum recurrences for $S_{2m+2}(n)$, $S_{2m+3}(n)$, $S_m(n)$, and $S_m(X)$ (`powerSum_recurrence_even_add_two`, `powerSum_recurrence_odd_add_three`, `powerSum_recurrence`, `powerSumPoly_recurrence`, display `(23)`) proved without assuming $B_{2k+1} = 0$.
   - The He–Ricci recurrence `(22)` for Bernoulli polynomials (`he_ricci_bernoulliPoly_recurrence`) and its exact equivalence with `(23)` (`he_ricci_iff_powerSumPoly_recurrence`).

3. **Faulhaber's formula and vanishing of odd Bernoulli numbers** ([`FaulhaberInduction.lean`](Papers/arxiv_2106_14607/FaulhaberInduction.lean)):
   - Necessity of $B_{2m+1} = 0$ from the odd Faulhaber representation (`bernoulli_odd_eq_zero_of_odd_faulhaber`) and the even constant-term identity $c_m / 6 = B_{2m+2}$ (`faulhaber_even_eval_zero_div_six`).
   - **Proposition 2** (`faulhaber_of_odd_bernoulli_eq_zero`): Zielinski's inductive derivation of Faulhaber's formulas `(4)` and `(5)` from $B_{2k+1} = 0$ ($k \ge 1$) via the method of partial sums (`(9)`–`(14)`).
   - **Theorem 1** (`zielinski_cereceda_iff`): the bidirectional Zielinski–Cereceda equivalence between $B_{2m+1} = 0$ and Faulhaber's formulas for $S_{2m}(n)$ and $S_{2m+1}(n)$, plus the unconditional `faulhaber_formula`.

4. **Expansions in $(n + 1/2)$** ([`ShiftedHalfSums.lean`](Papers/arxiv_2106_14607/ShiftedHalfSums.lean)):
   - Quadratic and cubic identities `(15)`–`(16)` in $(n + 1/2)$ (`add_half_sq`, `powerSum_one_eq_add_half`, `powerSum_two_eq_add_half`) and parity polynomial consequences (`powerSum_even_eq_odd_poly_add_half`, `powerSum_odd_eq_even_poly_add_half`).
   - Midpoint evaluation `(20)` of Bernoulli polynomials (`bernoulliPoly_eval_half`: $B_r(1/2) = (2^{1-r} - 1) B_r$) and explicit coefficient expansions `(17)`–`(19)`, `(21)` (`evenHalfCoeff`, `oddHalfCoeff`, `oddHalfConst`, `powerSum_even_eq_sum_add_half`, `powerSum_odd_eq_sum_add_half`).

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, theorems, and explicit identities in `main.tex` (`arXiv:2106.14607v1`, *Integers* 22 (2022) #A78) hold verbatim as stated and are formalized without modification.

## Source & Attribution

- **Title**: *Faulhaber's Formula, Odd Bernoulli Numbers, and the Method of Partial Sums*
- **Author**: Ryan Zielinski
- **Journal reference**: *Integers* 22 (2022) #A78
- **arXiv identifier**: `arXiv:2106.14607v1` (<https://arxiv.org/abs/2106.14607>)
- **Original copyright**: Copyright (c) 2021 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation notice**: This directory contains an AI-generated Lean 4 translation and formalization of the mathematical statements and proofs in `main.tex`. No endorsement by the original author is implied.
