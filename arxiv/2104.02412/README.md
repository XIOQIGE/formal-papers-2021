# Applying Splitting Methods with Complex Coefficients to the Numerical Integration of Unitary Problems (`arXiv:2104.02412v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of S. Blanes, F. Casas, and A. Escorihuela-Tomàs, *"Applying splitting methods with complex coefficients to the numerical integration of unitary problems"* ([`arXiv:2104.02412v1`](https://arxiv.org/abs/2104.02412), compiled source `Schro-RC-R1tex.tex`).

## Source & Attribution

- **Title:** Applying splitting methods with complex coefficients to the numerical integration of unitary problems
- **Authors:** S. Blanes, F. Casas, A. Escorihuela-Tomàs
- **Copyright / License:** Original paper copyright © 2021 the author(s), licensed under **CC BY 4.0** (`https://creativecommons.org/licenses/by/4.0/`).
- **Source identifier:** [`arXiv:2104.02412v1`](https://arxiv.org/abs/2104.02412)
- **License & legal terms:** [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)). This Lean 4 formalization is an AI-authored adapted work (mathematical definitions, statements, and proofs translated and formalized in Lean 4) provided as-is without warranties under Section 5 of CC BY 4.0, and does not imply endorsement by the original authors.

## Scope & Module Overview

1. **`PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting`** (reusable library module):
   - `NumericalAnalysis.ComplexSplittingScheme` and `NumericalAnalysis.PairSplittingScheme` with `eval`, `conj`, `scale`, `rev`, `compose`, `toPair`.
   - Symmetry & structure predicates: `IsSymmetricConjugate`, `IsPalindromic`, `IsRealA`, `IsRealCoeffs`, `IsConsistent`, `IsPositiveRealPart`.
   - Composition closure (`isSymmetricConjugate_compose_conj`, `isPalindromic_compose_conj`), reversal/adjoint algebraic identities (`eval_mul_rev_eval_neg`, `conj_eval_mul_eval_neg_of_isSymmetricConjugate`, `star_eval_eq_eval_neg_of_isSymmetricConjugate`, `eval_mem_unitary_of_isRealCoeffs`).
   - Order conditions 1–4 (`IsOrder1`–`IsOrder4`), Lie–Trotter (`lieTrotterScheme`, `lieTrotter_isBigO_order1`), Strang (`strangScheme`, `strangScheme_toPair_isOrder2`, `strang_isBigO_order2`), and 3-stage triple composition (`strangCompose3`, `IsTripleCompOrder4`, `strangCompose3_isOrder4_of_isTripleCompOrder4`).
2. **`Papers.arxiv_2104_02412.SU2Algebra`** (`Schro-RC-R1tex.tex:312-508`):
   - Skew-Hermitian Pauli generators `su2GenA`, `su2GenB`, Hamiltonian `su2Ham`, exact propagator `su2Exact`, commutator identity, closed-form Pauli exponentials (`exp_smul_pauli`), processor conjugation formulas (`exp_processorAxis_conj_pauli_left`, `exp_processorAxis_conj_pauli_right`), reflection symmetry `N * S.eval A B h * N = S.eval A B (-h)`, and Pauli decomposition of reflection-symmetric unit-determinant matrices.
3. **`Papers.arxiv_2104_02412.SU2Conjugacy`** (`Schro-RC-R1tex.tex:348-523`):
   - Unitarity of real-coefficient splitting schemes in $\mathrm{SU}(2)$ (`su2_real_splitting_mem_su2`).
   - Second-order trace expansion (`trace_eval_su2Gen_isBigO`) and trace bound `|re(tr(U_app(h)))| < 2` (`trace_re_abs_le_two_of_isConsistent`).
   - **Proposition `propo.1`** (`propo_1`, `propo_1_eigenvalues_unit_circle`, `propo_1_conjugate_to_unitary`, `propo_1_conjugate_to_specialUnitary`): for any symmetric-conjugate consistent splitting scheme, eigenvalues of `U_app(h)` lie on the unit circle for sufficiently small `|h| < h₀`, and `U_app(h)` is conjugate to an explicit matrix in `Matrix.specialUnitaryGroup (Fin 2) ℂ` via the processor `exp (s (C · σ))`.
   - Concrete $H = \sigma_1 + \sigma_2$ non-vacuity witness `su2Example_propo_1_witness` using `Ψ_{SC,c}^{[3]}`.
4. **`Papers.arxiv_2104_02412.SchrodingerRKN`** (`Schro-RC-R1tex.tex:525-619`):
   - 1D and $d$-dimensional position (`posOp1D`, `posOp`), momentum (`momOp1D`, `momOp`), kinetic (`kineticOp1D`, `kineticOp`), and potential (`potOp1D`, `potOp`) operators, CCR (`posOp_momOp_commutator`), and the Runge–Kutta–Nyström commutator vanishing identity `[V, [V, [V, T]]] ψ = 0` (`rkn_commutator_zero_1D`, `rkn_commutator_zero`).
   - Spatial grid discretization (`gridPoint`, `potentialDiag`), split-step Fourier diagonal/conjugated exponential identities (`exp_potentialDiag_mulVec`, `exp_spectral_conj`), Hermitian Strang unitarity and `ℓ²`-norm preservation (`strang_hermitian_mem_unitary`, `strang_hermitian_norm_preserving`), exact matrix ODE (`schrodinger_ode_exact`), and global error bound `‖S^n - E^n‖ ≤ n C Δt^3` (`strang_global_error_bound`).
5. **`Papers.arxiv_2104_02412.ComplexSchemes`** (`Schro-RC-R1tex.tex:206-297, 676-689`):
   - Triple-composition 4th-order schemes (`yoshida4Scheme`, `psiPc4Scheme`, `psiSCc4Scheme`) with fifth-order error comparisons (`yoshida4Gamma_order5_error_gt`, `psiPc4Gamma_order5_error_lt`, `psiSCc4Gamma_order5_error_eq`).
   - Order-3 symmetric-conjugate schemes (`psiSCc3Scheme`, `psiSCr3Scheme`).
   - Real-projection theorem for `\Psi_{SC,c}^{[3]}` on real matrices: imaginary part `O(|h|^4)` (`psiSCc3Scheme_im_isBigO`), order-7 pseudo-symmetry `O(|h|^8)` (`psiSCc3Scheme_realProj_pseudoSymm`), and order-4 real-projection accuracy `O(|h|^5)` (`psiSCc3Scheme_realProj_order4`).
6. **`Papers.arxiv_2104_02412.RealASchemes`** (`Schro-RC-R1tex.tex:697-735`):
   - Four-stage palindromic real-`a` scheme `\Psi_{P,r}^{[4]}` (`psiPr4Scheme`, Eq. `(\ref{split42})`).
   - Five-stage symmetric-conjugate real-`a` scheme `\Psi_{SC,r}^{[4]}` (`Eq. (\ref{split43})`): both the 20-digit floating-point scheme `psiSCr4ApproxScheme` with rigorous `< 10^{-16}` order-condition residual bounds and the exact algebraic scheme `psiSCr4ExactScheme` constructed from the degree-8 root `psiSCr4Root ∈ [0.236, 0.237]` with proven `IsOrder4` and `IsPositiveRealPart`.
   - Eight-stage dual composition `\Xi_{SC,r}^{[4]}` (`xiSCr4Scheme`, Eq. `(\ref{sc4})`).
7. **`Papers.arxiv_2104_02412.DualCompositions`** (`Schro-RC-R1tex.tex:226-245, 692-741`):
   - Six-stage dual composition `\Xi_{P,r}^{[4]}` (`xiPr4Scheme`, Eq. `(\ref{p4})`) and numerical adjoint identities for `\Psi_{SC,r}^{[3]}`.
   - Complete 5-solution classification of Eq. `(\ref{orcon1})` (`isTripleCompOrder4_iff_mem`), equal-`a` 4-stage palindromic uniqueness (`equal_a_palindromic_s4_unique`), and minimal stage count `s ≥ 5` for non-real `s`-stage SC schemes with real `a_j` (`isRealCoeffs_of_isSymmetricConjugate_realA_s4`).

*Notes on scope:* Numerical experiments in Sections 2 and 5 (`Figures/fig1a`–`fig7b` comparing integration errors and stability thresholds on $H = \sigma_1 + \sigma_2$, the quartic oscillator Eq. `(\ref{quartic})`, and the Pöschl–Teller potential Eq. `(\ref{pt1})`, as well as reference to the external optimized real scheme `\Psi_{RKN}^{[4]}` from Blanes–Moan 2002) are empirical simulation plots / external citations rather than numbered mathematical theorems; all mathematical definitions, algebraic identities, proposition/order-condition theorems, error bounds, and scheme classifications are formalized above.

## Formalization Notes

None.
