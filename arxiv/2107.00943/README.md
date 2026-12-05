# Discrete Orthogonal Polynomials Associated with Macdonald Function (`arXiv:2107.00943`)

Formalization in Lean 4 of Semyon Yakubovich, *Discrete orthogonal polynomials associated with Macdonald function* (`arXiv:2107.00943`). Every result in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following nine statement discrepancies were identified in Semyon Yakubovich, *Discrete orthogonal polynomials associated with Macdonald function* (`arXiv:2107.00943`, `main.tex`). In items 1–5, the corrected identity is proved in the formalization and the printed formula is disproved on the genuine Macdonald-weight orthogonal polynomial carriers; in items 6–9, the printed formula is disproved on exact rational witnesses (with no non-trivial corrected algebraic identity).

1. **`Eq. (2.30)` (`main.tex`, line 436) — sign of $(2 B_n / a_n) \partial_t a_n$**:
   - **Preprint statement**: Prints $-\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$ inside $\sum_{k=0}^\infty P_n^2(k+1; t, \lambda) \omega_k = \frac{1}{\lambda}\bigl[\partial_t(b_n/a_n + b_{n+1}/a_{n+1}) - \frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}\bigr]$.
   - **Correction**: Substituting $B_n = b_n/a_n - b_{n+1}/a_{n+1}$ into the preceding line (`line 431`) yields $+\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$.
   - **Formalization**: Amended in `tsum_sq_eval_macdonaldOrthoPoly_add_one` (`TwoStepShiftStructural.lean`) and disproved for all $n \ge 0$, $\nu > -1$, $t > 0$, $0 < \lambda < 1$ in `erratum_eq_2_30_counterexample` (`ForwardShiftErrata.lean`).

2. **`Eq. (2.32)` (`main.tex`, line 444) — inherited sign on $(2 B_n / a_n) \partial_t a_n$**:
   - **Preprint statement**: Carries the minus sign from `(2.30)` into $\sum_{j=0}^{n-2} c_{n,j}^2$.
   - **Correction**: Replaces $-\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$ with $+\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$.
   - **Formalization**: Amended in `sum_sq_forwardShiftCoeff` (`TwoStepShiftStructural.lean`) and disproved for all $n \ge 2$, $\nu > -1$, $t > 0$, $0 < \lambda < 1$ in `erratum_eq_2_32_counterexample` (`ForwardShiftErrata.lean`).

3. **`Eq. (2.38)` (`main.tex`, line 484) — coefficient of $a_{n-2}$ in $d_{n,n-2}$**:
   - **Preprint statement**: Prints $(\nu + 2n - 5) a_{n-2} + b_{n-2}$ multiplying $\frac{1}{a_n^2} \frac{\partial a_n}{\partial t}$.
   - **Correction**: Expanding $k(k-1)(k+\nu) P_{n-2}(k-2)$ gives the $k^{n+1}$ coefficient $(\nu - 2n + 3) a_{n-2} + b_{n-2}$ (which agrees with the preprint only at $n = 2$).
   - **Formalization**: Amended in `twoStepShiftCoeff_sub_two` (`TwoStepShiftStructural.lean`) and disproved against the full equation `(2.38)` for all $n \ge 3$ in `erratum_eq_2_38_counterexample_of_le` and at $n = 3$ in `erratum_eq_2_38_counterexample` (`ForwardShiftErrata.lean`).

4. **`Eq. (2.41)` (`main.tex`, line 504) — $(1 / a_n^2) \partial_t a_n$ multiplier in $d_{n,n-1}$**:
   - **Preprint statement**: Prints $+[(\nu + 2(n-1)) a_{n-1} - (\nu - 1 + 2(n-2)^2) b_{n-1} - c_{n-1}] \frac{1}{a_n^2} \frac{\partial a_n}{\partial t}$.
   - **Correction**: Expanding $k(k-1)(k+\nu) P_{n-1}(k-2)$ yields the $k^n$ coefficient $(2(n-1)^2 - \nu(2n-1)) a_{n-1} + (\nu - 2n + 3) b_{n-1} + c_{n-1}$, entering $d_{n,n-1}$ with an overall minus sign.
   - **Formalization**: Amended in `twoStepShiftCoeff_sub_one_series` (`TwoStepShiftStructural.lean`) and disproved against the full equation `(2.41)` at $\nu = 0, n = 2$ for all $t > 0$, $0 < \lambda < 1$ in `erratum_eq_2_41_counterexample` (`ForwardShiftErrata.lean`).

5. **Theorem 3 (`Eq. (2.43)`, `main.tex`, lines 530–537) — $P_{n-2}(x)$ coefficient and Christoffel–Darboux bracket**:
   - **Preprint statement**: Carries $(\nu + 2n - 5) a_{n-2} + b_{n-2}$ from `(2.38)` on `line 532` and prints $P_{n-1}(k; t, \lambda)$ instead of $P_{n-1}(x; t, \lambda)$ inside the Christoffel–Darboux bracket on `line 537`.
   - **Correction**: Uses $(\nu - 2n + 3) a_{n-2} + b_{n-2}$ in the $P_{n-2}(x)$ term and $P_{n-1}(x; t, \lambda) P_{n-2}(k-2; t, \lambda) - P_{n-2}(x; t, \lambda) P_{n-1}(k-2; t, \lambda)$ inside the sum.
   - **Formalization**: Amended in `eval_macdonaldOrthoPoly_add_two` (`TwoStepShiftStructural.lean`) and disproved against the full equation `(2.43)` for all $n \ge 3$, $\nu > -1$, $t > 0$, $0 < \lambda < 1$ in `erratum_thm3_counterexample` and `erratum_eq_2_43_counterexample` (and on the summand bracket at $n = 3, k = 2$ in `erratum_thm3_bracket_counterexample`, `ForwardShiftErrata.lean`).

6. **`Eq. (3.10)` (`main.tex`, line 595) — algebraic relation $a_n b_n B_n + 2 a_{n-1}^2 = 0$**:
   - **Preprint statement**: Claims $a_n b_n B_n + 2 a_{n-1}^2 = 0$.
   - **Correction**: Differentiating $\sum_{k=0}^\infty P_n(k; t, \lambda) P_{n-1}(k; t, \lambda) \omega_k = 0$ with respect to $\lambda$ via `(3.5)` and `(1.19)` yields $-A_n / \lambda + A_n / \lambda = 0$ identically, rather than $(b_n / (2 a_n)) B_n + A_n^2 = 0$.
   - **Formalization**: Disproved at $n = 1, \nu = 0, t = 0, \lambda = 1/4$ (where the left-hand side equals $3/8 \ne 0$) in `erratum_eq_3_10_counterexample` (`RecurrenceAndShift.lean`).

7. **`Eq. (3.11)` (`main.tex`, line 599) — recurrence $B_{n-1} B_n B_{n+1} = A_{n+1}^2 (B_n - B_{n+1})$**:
   - **Preprint statement**: Claims $B_{n-1} B_n B_{n+1} = A_{n+1}^2 (B_n - B_{n+1})$ as a consequence of `(3.10)`.
   - **Formalization**: Disproved at $n = 1, \nu = 0, t = 0, \lambda = 1/4$ (where $B_0 B_1 B_2 = 22/9$ while $A_2^2 (B_1 - B_2) = -80/27$) in `erratum_eq_3_11_counterexample` (`RecurrenceAndShift.lean`).

8. **`Eq. (3.12)` (`main.tex`, line 603) — divided form $(b_n / a_n) B_n + 2 A_n^2 = 0$**:
   - **Preprint statement**: Claims $(b_n / a_n) B_n + 2 A_n^2 = 0$ (dividing `(3.10)` by $a_n^2$).
   - **Formalization**: Disproved at $n = 1, \nu = 0, t = 0, \lambda = 1/4$ (where the left-hand side equals $2/9 \ne 0$) in `erratum_eq_3_12_counterexample` (`RecurrenceAndShift.lean`).

9. **`Eq. (4.14)` (`main.tex`, line 832) — modified-sequence relation $2 (q_n^\nu)^2 + h_n^\nu \beta_n^\nu / \alpha_n^\nu = 0$**:
   - **Preprint statement**: Claims $2 (q_n^\nu)^2 + h_n^\nu \beta_n^\nu / \alpha_n^\nu = 0$ for the modified orthogonal sequence $Q_n^\nu(x; t, \lambda)$ (`(4.1)`).
   - **Correction**: Differentiating $\langle Q_n^\nu, Q_{n-1}^\nu \rangle_{\tilde{\omega}} = 0$ in $t$ and $\lambda$ via `(4.11)` yields $0 = 0$ identically, parallel to `(3.10)`–`(3.12)`.
   - **Formalization**: Disproved at $n = 1, \nu = 0, t = 0, \lambda = 1/3$ (where $2 (q_1^0)^2 + h_1^0 \beta_1^0 / \alpha_1^0 = 1/4 \ne 0$) in `erratum_eq_4_14_counterexample` (`ModifiedPolynomials.lean`).

## Source & Attribution

- **Title**: *Discrete orthogonal polynomials associated with Macdonald function*
- **Author(s)**: Semyon Yakubovich
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.00943 (`arXiv:2107.00943`); arXiv math.CA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, numbered identities, lemmas, theorems, and corollaries in the compiled source (`main.tex`, lines 1–855 up to `\end{document}`), all placed inside `namespace Papers.arxiv_2107_00943`:

- **Section 1 — Macdonald kernel, discrete weight, and general discrete orthonormal polynomials (`(1.1)`–`(1.21)`)**: integral representation, gamma bound, boundary asymptotics at $0$ and $+\infty$, generalized Laguerre formula, Riemann–Liouville right-sided fractional integrals, derivatives, three-term recurrences, Pearson difference equation, PDE/ODE for $\omega_k^\nu(t, \lambda)$, general orthonormal polynomial existence/uniqueness, monomial/Pochhammer/falling-factorial orthogonality equivalences, three-term recurrence, Christoffel–Darboux identity, and $C^1$ parameter differentiability.
- **Section 2 — Moments, composition orthogonality, and shift structural relations (`(2.1)`–`(2.43)`, Lemma 1, Theorems 1–3, Corollaries 1–3)**: power and factorial moments in terms of Stirling numbers of the second kind, composition orthogonality relative to $e^{\lambda x}$, generalized Laguerre integral orthogonality, Charlier composition orthogonality, and one-step and two-step forward-shift structural expansions.
- **Section 3 — $\lambda$-Toda system, parameter shifts $\nu \mapsto \nu + 1$, and backward-difference orthogonality (`(3.1)`–`(3.36)`)**: $\lambda$-differential-difference equations, classical Toda lattice equations, two-term parameter-shift recurrences, quadratic/rational relations between shift connection coefficients, and backward-difference orthogonality.
- **Section 4 — Modified sequence $Q_n^\nu(x; t, \lambda)$ (`(4.1)`–`(4.14)`)**: modified weight $\rho_{k+\nu+1}(\lambda t) \lambda^k / k!$, transport partial differential-difference equations, and the Toda-type first-order PDE system.

Nine algebraic and typographical discrepancies in the source preprint are amended in the main theorems and disproved via explicit counterexamples on the genuine Macdonald-weight polynomial carriers; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2107_00943.lean`](Papers/arxiv_2107_00943/): Top-level module re-exporting all 14 formalization modules.
- [`Papers/arxiv-2107.00943/MacdonaldKernel.lean`](Papers/arxiv_2107_00943/MacdonaldKernel.lean): Macdonald kernel $\rho_\mu(t)$, integral representation `(1.2)`, asymptotics `(1.3)`–`(1.4)`, Laguerre identity `(1.5)`, Weyl fractional integrals `(1.6)`–`(1.8)`, derivatives `(1.9)`, and recurrences `(1.10)`–`(1.11)`.
- [`Papers/arxiv-2107.00943/MacdonaldWeight.lean`](Papers/arxiv_2107_00943/MacdonaldWeight.lean): Discrete weight $\omega_k^\nu(t, \lambda)$, Meixner specialization at $t = 0$, Pearson equation `(1.17)`, partial derivatives `(1.18)`–`(1.19)`, PDE `(1.20)`, ODE `(1.21)`, and moment $t$-differentiability.
- [`Papers/arxiv-2107.00943/DiscreteOrthoBasic.lean`](Papers/arxiv_2107_00943/DiscreteOrthoBasic.lean): Admissible discrete weights on $\mathbb{N}_0$, inner product, Gram–Schmidt monic and orthonormal polynomials, leading/subleading/sub-subleading and recurrence coefficients.
- [`Papers/arxiv-2107.00943/DiscreteOrthoRecurrence.lean`](Papers/arxiv_2107_00943/DiscreteOrthoRecurrence.lean): Orthonormality `(1.1)`, uniqueness, monomial/Pochhammer/falling-factorial orthogonality `(1.12)`–`(1.13)`, three-term recurrence `(1.14)`–`(1.15)`, Christoffel–Darboux formula `(1.16)`, and top three moments `(2.40)`.
- [`Papers/arxiv-2107.00943/DiscreteOrthoParamDeriv.lean`](Papers/arxiv_2107_00943/DiscreteOrthoParamDeriv.lean): Parameter differentiability of discrete orthonormal polynomials and recurrence coefficients.
- [`Papers/arxiv-2107.00943/MacdonaldOrthoBasic.lean`](Papers/arxiv_2107_00943/MacdonaldOrthoBasic.lean): Specialization $P_n^\nu(x; t, \lambda)$ for `macdonaldWeight` and joint $(t, \lambda)$-differentiability.
- [`Papers/arxiv-2107.00943/MomentsAndComposition.lean`](Papers/arxiv_2107_00943/MomentsAndComposition.lean): Moments `(2.1)`–`(2.2)`, **Lemma 1** `(2.3)`–`(2.4)`, operational identities `(2.6)` and `(2.13)`, **Theorem 1** `(2.7)`–`(2.8)`, and **Corollary 1** `(2.10)`–`(2.11)`.
- [`Papers/arxiv-2107.00943/ForwardShiftStructural.lean`](Papers/arxiv_2107_00943/ForwardShiftStructural.lean): Difference operators `(2.15)`, Charlier composition orthogonality `(2.16)`, one-step expansion `(2.17)`–`(2.24)`, **Theorem 2** `(2.25)`, **Corollary 2** `(2.26)`, and **Corollary 3** `(2.28)`.
- [`Papers/arxiv-2107.00943/TwoStepShiftStructural.lean`](Papers/arxiv_2107_00943/TwoStepShiftStructural.lean): Norm-derivative identities `(2.29)`–`(2.32)`, two-step expansion `(2.33)`–`(2.42)`, and **Theorem 3** `(2.43)`.
- [`Papers/arxiv-2107.00943/ForwardShiftErrata.lean`](Papers/arxiv_2107_00943/ForwardShiftErrata.lean): Counterexamples on `macdonaldOrthoPoly` disproving the printed forms of `(2.30)`, `(2.32)`, `(2.38)`, `(2.41)`, and **Theorem 3** `(2.43)`.
- [`Papers/arxiv-2107.00943/RecurrenceAndShift.lean`](Papers/arxiv_2107_00943/RecurrenceAndShift.lean): $\lambda$-differential-difference equations `(3.1)`–`(3.5)`, classical Toda system `(3.6)`–`(3.9)`, and counterexamples to `(3.10)`–`(3.12)`.
- [`Papers/arxiv-2107.00943/ParameterShiftAndBackward.lean`](Papers/arxiv_2107_00943/ParameterShiftAndBackward.lean): Parameter-shift $\nu \mapsto \nu + 1$ recurrences `(3.13)`–`(3.32)` and backward-difference orthogonality `(3.33)`–`(3.36)`.
- [`Papers/arxiv-2107.00943/ModifiedWeight.lean`](Papers/arxiv_2107_00943/ModifiedWeight.lean): Modified weight $\tilde{\omega}_k^\nu(t, \lambda) = \rho_{k+\nu+1}(\lambda t) \lambda^k / k!$, admissibility, differential-difference identities, and moment differentiability.
- [`Papers/arxiv-2107.00943/ModifiedPolynomials.lean`](Papers/arxiv_2107_00943/ModifiedPolynomials.lean): Modified orthogonal polynomials $Q_n^\nu$ `(4.1)`–`(4.5)`, transport PDEs `(4.6)`–`(4.11)`, Toda-type PDE system `(4.12)`–`(4.13)`, counterexample to `(4.14)`, and concrete non-vacuity checks.
