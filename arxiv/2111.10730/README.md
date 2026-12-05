# Two Flows Kowalevski Top as the Full Genus Two Jacobi's Inversion Problem and $\mathrm{Sp}(4, \mathbb{R})$ Lie Group Structure

## Formalization Notes

The following typographical discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2111.10730v1`) were identified and resolved during formalization.

### 1. Printed Coefficients in Appendix A, Eqs. `(A.1)`, `(A.3)`, `(A.5)`, `(A.7)`, and `(A.8)`

- **Source location**: `main.tex`, Appendix A, lines 1126–1197 (Eqs. `(A.1)`, `(A.3)`, `(A.5)`, `(A.7)`, and `(A.8)`).
- **Note**: The 10 linear equations in Appendix A express the vanishing of the 10 independent entries of the $\mathfrak{sp}(4, \mathbb{R})$ matrix $M = \partial_r L - [B_1, L]$ after clearing the denominator $2\lambda$ (and $c_0$ in equations 3, 4, 6, and 7). Specifically, for any $B_1$ parameterized as in Eq. `(3.9)`, the exact entries of $M$ satisfy
  $$(-2\lambda M_{11},\, -2\lambda M_{12},\, -2\lambda c_0 M_{13},\, -2\lambda c_0 M_{14},\, -2\lambda M_{21},\, -2\lambda c_0 M_{23},\, -2\lambda c_0 M_{24},\, -2\lambda M_{33},\, -2\lambda M_{34},\, -2\lambda M_{43}) = (e_1, \dots, e_{10}),$$
  where $e_1 = \dots = e_{10} = 0$ is the corrected linear system. In the printed paper:
  1. Five terms print $\omega_3 c_0$ in place of $\gamma_3 c_0$: in `(A.1)` (`a_{24}(\omega_3 c_0 - 2\omega_2\lambda)`), `(A.3)` (`-a_{33} c_0(\omega_3 c_0 - 2\omega_2\lambda)`), `(A.5)` (`+2 a_{23}(\omega_3 c_0 + 2\omega_2\lambda)`), `(A.7)` (`-a_{33} c_0(\omega_3 c_0 + 2\omega_2\lambda)`), and `(A.8)` (`-a_{13}(\omega_3 c_0 + 2\omega_2\lambda)` and `-a_{24}(\omega_3 c_0 - 2\omega_2\lambda)`).
  2. In `(A.1)` (line 1131), the final term is printed as $+\gamma_3 \omega_3(\omega_1^2 + \omega_2^2)$ rather than $+\gamma_3 \omega_2(\omega_1^2 + \omega_2^2)$ (compare the symmetric Eq. `(A.8)`, line 1196, which prints $-\gamma_3 \omega_2(\omega_1^2 + \omega_2^2)$).
  3. In `(A.7)` (line 1180), the $a_{24}$ term is printed as $+a_{24}(\gamma_1 c_0 + 2 c_0 \lambda)$ rather than $+2 a_{24} c_0(\gamma_1 c_0 + 2\lambda^2)$ (compare the symmetric Eq. `(A.3)`, line 1141, which prints $-2 a_{13} c_0(\gamma_1 c_0 + 2\lambda^2)$).
- **Lean counterexamples & amended formulation**: In [`Papers/arxiv_2111_10730/LaxPairs.lean`](Papers/arxiv_2111_10730/LaxPairs.lean), `appendixAConditions` defines the corrected 10 linear equations, `secondFlow_lax_commutator_iff` proves $\partial_r L = [B_1, L] \iff \mathrm{appendixAConditions}$ for all $c_0 \ne 0$ and $\lambda \ne 0$, and five explicit counterexamples (`appendixA1_printed_typo_counterexample`, `appendixA3_printed_typo_counterexample`, `appendixA5_printed_typo_counterexample`, `appendixA7_printed_typo_counterexample`, `appendixA8_printed_typo_counterexample`) exhibit solutions of $\partial_r L = [B_1, L]$ on which the printed formulas fail.

### 2. Intermediate Typographical Misprint in Eq. `(2.28)`

- **Source location**: `main.tex`, Section 2.1, line 422 (Eq. `(2.28)`).
- **Note**: The first right-hand expression in Eq. `(2.28)` prints $c_0 \omega_3 \gamma_3 (x_1 + x_1)$ instead of $c_0 \omega_3 \gamma_3 (x_1 + x_2)$; the immediately following step in Eq. `(2.28)` uses $(x_1 + x_2)$ and evaluates to $R(x_1, x_2)$.
- **Formalized statement**: Formalized with $(x_1 + x_2)$ in `four_dx₁_mul_dx₂` in [`Papers/arxiv_2111_10730/FirstFlow.lean`](Papers/arxiv_2111_10730/FirstFlow.lean).

### 3. Standing Non-Degeneracy Hypotheses

- Throughout the paper, division by the torque parameter $c_0$ (unnumbered $\widehat{\gamma}_{1,2}$ displays, Eqs. `(2.18)`, `(2.54)–(2.59)`, `(2.63)–(2.72)`) and by the spectral parameter $\lambda$ (Eq. `(3.5)`) assumes $c_0 \ne 0$ and $\lambda \ne 0$; these non-degeneracy assumptions are recorded explicitly as hypotheses `(hc₀ : c₀ ≠ 0)` and `(hlam : lam ≠ 0)` in the corresponding Lean theorems.

## Source & Attribution

- **Title**: *Two Flows Kowalevski Top as the Full Genus Two Jacobi's Inversion Problem and Sp(4,$\mathbb{R}$) Lie Group Structure*
- **Author(s)**: Masahito Hayashi, Kazuyasu Shigemoto, Takuya Tsukioka
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.10730 (`arXiv:2111.10730v1`); DOI: https://doi.org/10.1088/2399-6528/ac5161; J. Phys. Commun. 6(2022)025006
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algebraic identities, differential equations, Lax representations, and Lie-algebraic structural theorems of `arXiv:2111.10730v1` inside `namespace Papers.arxiv_2111_10730`. Every declaration and proof is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external postulates.

Three scope clarifications apply to the formalization:
- **Lie algebra vs. Lie group**: While the paper prose loosely refers to the Lie group isomorphism $\mathrm{Sp}(4, \mathbb{R})/\mathbb{Z}_2 \cong \mathrm{SO}(3, 2)$, the Lean formalization establishes the explicit Lie algebra isomorphism $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$ (`sp4LieEquivSo32`), matching the paper's actual matrix-algebraic construction.
- **Squared Jacobi ODEs and branch-cut choices**: The formalization proves the squared Jacobi differential relations dynamically along both flows (`kowalevskiVar_firstFlow_jacobi_sq`, `kowalevskiVar_secondFlow_jacobi_sq`), while factoring the linear branch-cut sign choices into explicit square-root branch hypotheses in `special_jacobi_inversion_firstFlow` and `full_jacobi_inversion_two_flows`.
- **Closed-form second-flow Lax operator**: Rather than formalizing the truncated power series in Appendix Eqs. `(A.11)–(A.21)`, Lean constructs the exact closed-form canonical solution `kowalevskiLaxB₁Canon` (and its normalized form `kowalevskiLaxB₁Normalized` away from the gauge determinant locus `secondFlowGaugeDet c₀ lam s = 0`).

## Module Structure

- [`Papers/arxiv_2111_10730/FirstFlow.lean`](Papers/arxiv_2111_10730/FirstFlow.lean) (Section 2.1, Eqs. `(2.1)–(2.53)`):
  - Rigid-body parameters `RigidBodyParams`, phase-space states `TopState`, integration constants `KowalevskiParams`, and equivalence `isEulerPoissonSolution_iff_isFirstFlowAt` between the Euler–Poisson equations under $A = B = 2C$, $\zeta_0 = \eta_0 = 0$, $c_0 = -Mg\xi_0 / C$ and the first-flow ODEs `IsFirstFlowAt`.
  - Auxiliary variables `gammaHat₁`, `gammaHat₂` (`hasDerivAt_gammaHat`) and conservation laws along the first flow for energy (`hasDerivAt_energyIntegral`), vertical angular momentum (`hasDerivAt_angMomIntegral`), direction-cosine norm (`hasDerivAt_dirCosineNorm`), and Kowalevski's fourth integral (`hasDerivAt_kowalevskiIntegral`).
  - Complex dynamical variables `xVar₁`, `xVar₂`, `xiVar₁`, `xiVar₂`, polynomials `polyA`, `polyB`, `polyC`, `polyR`, `polyR₁`, `polyR₂`, the polynomial syzygy `polyR_mul_polyR_sub_sq`, elimination equations `omega₃_sq_eq`, `c₀_mul_omega₃_mul_gamma₃_eq`, `c₀_sq_mul_gamma₃_sq_eq`, and `fundamental_xi_rel_of_conserved`.
  - Kowalevski separating variables `kowalevskiVar₁`, `kowalevskiVar₂`, cubic resolvent `polyPhi`, quintic curve polynomial `polyF₅`, partial derivative identities `kowalevskiVar₁Partial₁_sq` through `polyPhi_add_polyPhi_eq`, chain-rule derivatives `hasDerivAt_kowalevskiVar₁` and `hasDerivAt_kowalevskiVar₂`, squared differential relations `kowalevskiVar_firstFlow_jacobi_sq`, and the special genus-two Jacobi inversion theorem `special_jacobi_inversion_firstFlow`.
- [`Papers/arxiv_2111_10730/SecondFlow.lean`](Papers/arxiv_2111_10730/SecondFlow.lean) (Section 2.2, Eqs. `(2.54)–(2.72)`, and Section 2.1, Eqs. `(2.44)–(2.46)`):
  - Second-flow vector field `secondFlowRhs`, ODE predicate `IsSecondFlowAt`, and conservation of all four integrals along the second flow (`hasDerivAt_energyIntegral_secondFlow`, `hasDerivAt_angMomIntegral_secondFlow`, `hasDerivAt_dirCosineNorm_secondFlow`, `hasDerivAt_kowalevskiIntegral_secondFlow`).
  - Commutativity (integrability) of the first and second flows on all six phase-space coordinates (`secondFlow_commutator_ω₁`, `firstFlow_secondFlow_lieBracket_zero`, `twoFlows_integrability_hasDerivAt`).
  - Genus-two hyperelliptic functions `wp22` ($\wp_{22} = s_1 + s_2$) and `wp21` ($\wp_{21} = -s_1 s_2$), complex second-flow derivatives `hasDerivAt_xVar₁_secondFlow` and `hasDerivAt_xVar₂_secondFlow`, and the hyperelliptic PDE integrability relation `wp22_wp21_integrability` ($(c_0 / 2)\,\partial_r \wp_{22} = \partial_t \wp_{21}$).
  - General genus-two Jacobi inversion equivalence `general_jacobi_inversion_equiv`, second-flow complex velocity identities `secondFlow_dx₁_mul_dx₂` and `secondFlow_dx₁_sq_div_plus_dx₂_sq_div`, squared differential relations `kowalevskiVar_secondFlow_jacobi_sq`, and the full genus-two Jacobi inversion theorem `full_jacobi_inversion_two_flows`.
- [`Papers/arxiv_2111_10730/Sp4LieAlgebra.lean`](Papers/arxiv_2111_10730/Sp4LieAlgebra.lean) (Section 3.1, Eq. `(3.3)`):
  - Symplectic structure matrix `symplecticJ` ($J^{\mathsf{T}} = -J$, $J^2 = -I_4$), canonical Lie subalgebra `sp4LieAlgebra := skewAdjointMatricesLieSubalgebra symplecticJ`, and Lie algebra isomorphism `sp4LieAlgebraEquivMathlibJ` with Mathlib's `skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ)`.
  - Ten basis elements `sp4I₁`–`sp4I₁₀` (`sp4Gen`, `sp4BasisElement`), ten-parameter matrix representation `sp4ParamMatrix` (Eqs. `(3.9)–(3.10)`), linear independence `linearIndependent_sp4BasisElement`, spanning `span_sp4BasisElement_eq_top`, `finrank_sp4LieAlgebra` ($\dim_{\mathbb{R}} \mathfrak{sp}(4, \mathbb{R}) = 10$), and explicit Lie algebra isomorphism `sp4LieEquivSo32 : sp4LieAlgebra ≃ₗ⁅ℝ⁆ so32LieAlgebra`.
- [`Papers/arxiv_2111_10730/LaxPairs.lean`](Papers/arxiv_2111_10730/LaxPairs.lean) (Section 3 preamble, Eq. `(3.2)`; Section 3.2, Eqs. `(3.4)–(3.12)`; Appendix A, Eqs. `(A.1)–(A.21)`):
  - AKNS $\mathfrak{sl}(2, \mathbb{R})$ Lax pair `(kdvLaxL, kdvLaxB)` and zero-curvature equivalence `kdv_zero_curvature_iff` with the KdV equation.
  - First-flow Lax pair `(kowalevskiLaxL, kowalevskiLaxB₂)` in `sp4LieAlgebra`, basis expansions `kowalevskiLaxL_eq_basis` and `kowalevskiLaxB₂_eq_basis`, commutator equivalence `firstFlow_lax_commutator_iff`, `Matrix.IsLaxPairAt` formulation `firstFlow_lax_equation`, trace first integrals `firstFlow_lax_trace_first_integral`, and the 8-dimensional subspace theorems (`finrank_span_firstFlowGenA`, `kowalevskiLaxL_mem_span_firstFlow`, `kowalevskiLaxB₂_mem_span_firstFlow`).
  - Second-flow Lax operator `kowalevskiLaxB₁`, corrected 10 linear equations `appendixAConditions` equivalent to $\partial_r L = [B_1, L]$ (`secondFlow_lax_commutator_iff`), universal canonical solution `kowalevskiLaxB₁Canon`, cubic gauge invariance `bracket_add_self_pow_three`, normalized solution `kowalevskiLaxB₁Normalized` with $a_{23} = -1$ and $a_{24} = -2$, `secondFlow_lax_equation`, trace first integrals `secondFlow_lax_trace_first_integral`, and explicit asymmetry witnesses `normalized_B1_asymmetry_witness` ($a_{12} \ne a_{21}$, $a_{33} \ne -a_{11}$).
  - Full 10-dimensional generation of $\mathfrak{sp}(4, \mathbb{R})$ (`span_firstFlow_sup_secondFlow_eq_top`) and $\mathfrak{so}(3, 2)$ (`span_so32_firstFlow_sup_secondFlow_eq_top`) by combining the first- and second-flow Lax generators.
