# Formalization of arXiv:2109.10215

Lean 4 formalization of **Average-Case Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation** by Noah Linden and Ronald de Wolf (`arXiv:2109.10215`, *Quantum* 6, 872, 2022).

## Source & Attribution

- **Title**: *Average-Case Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation*
- **Author(s)**: Noah Linden, Ronald de Wolf
- **Copyright**: Copyright © 2021 Noah Linden, Ronald de Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10215 (`arXiv:2109.10215`); DOI: https://doi.org/10.22331/q-2022-12-07-872
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper shows that verifying an implementation $C$ of the $n$-qubit inverse Quantum Fourier Transform $F_N^{-1}$ ($N = 2^n$) on average over the $N$ Fourier basis states $\ket{\hat{k}} = F_N \ket{k}$ suffices to guarantee worst-case correctness of randomized phase estimation, together with applications to period-finding and amplitude estimation.

All declarations live in `namespace Papers.arxiv_2109_10215` and are exported via `Papers/arxiv_2109_10215.lean`. The formalization builds directly on Mathlib and upstream `Cslib` / `CslibFrontier` quantum and probability primitives (`Cslib.Quantum.qft`, `IsDensityMatrix`, `pureState`, `partialTraceRight`, `rootFidelity`, `POVM.basis`, `PMF.uniformOfFintype`, and Hoeffding's inequality `pi_sum_abs_sub_mean_ge_card_mul`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2109_10215/Defs.lean` | CPTP channels (`QuantumChannel`), squared Uhlmann fidelity (`fidelity`, `infidelity`), Fourier basis product factorization (Eq. (1)), phase states, controlled-$U$ powers (Eq. (2)–(3)), average infidelity `avgInfidelity`, and circle metric `circleDist`. |
| `Papers/arxiv_2109_10215/QFTTesting.lean` | Classical-input / computational-basis-measurement QFT test and Hoeffding estimation guarantee (`testQFT_mixed`, Theorem 1). |
| `Papers/arxiv_2109_10215/FourierConcentration.lean` | Exact Fourier amplitudes of arbitrary phase states, tail concentration on the $2K$-state window (`fewQFTstates`, Proposition 2 and Appendix proof), and symmetry / midpoint lower bound (Appendix Eq. (8)). |
| `Papers/arxiv_2109_10215/PhaseEstimation.lean` | Randomized phase estimation PMFs, exact $n$-bit phase bound (`bound_nbits`, Theorem 3) and superposition extension (Section 3.2), small-support measurement inequality and sharpness (`measuring_small_support`, `measuring_small_support_sharp`, Lemma 4), Eq. (6) window bound, worst-case general phase bound (`bound_general`, Theorem 5), and the $K = 4, \eta \le 0.015$ corollary. |
| `Papers/arxiv_2109_10215/Applications.lean` | Period-finding reduction and amplitude bounds (Section 4.1), Brassard et al. amplitude estimation spectral decomposition and error bounds (Section 4.2), plus unconditional non-degenerate joint-hypothesis witnesses (`noisyInvQft`, `witness_main_theorems_nonvacuous`, `witness_amplitudeEstimation_nonvacuous`). |
| `Papers/arxiv_2109_10215.lean` | Root entry point re-exporting all five submodules. |

## Theorem-to-Source Mapping

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_10215.*`) |
| --- | --- |
| Eq. (1) (`main.tex:125`): product-state form of $F_N \ket{k}$ | `fourierBasis_eq_productState` |
| Theorem 1 (`th:testQFTmixed`, `main.tex:180-199`): average-case QFT verification | `testQFT_mixed`, `testQFT_mixed_hoeffding`, `testQFT_mixed_sample_bound` |
| Eq. (2)–(3) (`main.tex:216-226`): controlled-$U$ action on eigenstate | `controlledPowUnitary_prodState` |
| Proposition 2 (`prop:fewQFTstates`, `main.tex:242-254`, Appendix `main.tex:527-598`) | `fewQFTstates` |
| Appendix Eq. (8) (`main.tex:603-610`): $x = 1/2$ lower bound $8/\pi^2$ | `goodWindow_prob_symm`, `goodWindow_prob_half_ge` |
| Theorem 3 (`th:boundnbits`, `main.tex:305-309`): exact $n$-bit phase estimation | `bound_nbits` |
| Section 3.2 (`main.tex:313-316`): superposition of $n$-bit eigenstates | `partialTraceRight_controlledPowUnitary_superposition`, `bound_nbits_superposition` |
| Lemma 4 (`lem:measuringsmallsupport`, `main.tex:336-355`): small-support operator bound & sharpness | `measuring_small_support_general`, `measuring_small_support`, `measuring_small_support_sharp` |
| Section 3.3 Eq. (6) (`main.tex:380-390`): window error bound | `bound_general_window` |
| Theorem 5 (`th:bound1`, `main.tex:394-402`): general worst-case phase estimation | `bound_general` |
| Section 3.3 (`main.tex:404`): $K = 4, \eta \le 0.015$ numeric bound $< 0.497$ | `bound_general_K4_example` |
| Section 4.1 (`main.tex:413-460`): period-finding with average-case-correct inverse QFT | `shiftUnitary_invQftBasis`, `qft_periodicState_apply`, `norm_sq_qft_periodicState_of_dvd`, `norm_sq_qft_periodicState_ge`, `periodFinding_imperfectQFT_reduction`, `periodFinding_dvd_imperfectQFT` |
| Section 4.2 (`main.tex:462-492`): amplitude estimation with average-case-correct inverse QFT | `orthonormal_groverEigenvectors`, `groverUnitary_eigenvector_pos`, `groverUnitary_eigenvector_neg`, `amplitudeInit_eq_sum_eigenvectors`, `amplitudeEstimation_bound`, `amplitudeEstimation_sin_bound` |

## Modeling Choices

- **Index carrier**: $n$-qubit computational basis states are indexed by `ZMod (2 ^ n)` to match `Cslib.Quantum.qft (2 ^ n)`, with explicit bijection `bitsEquivZMod` to `(Fin n → Bool)` establishing the product-state factorization (Eq. (1)).
- **Domain guard $K \ge 2$**: In `fewQFTstates` (Proposition 2) and `bound_general` (Theorem 5), the hypothesis `2 ≤ K` guards the `1 / (K - 1)` denominator against division by zero at `K = 1`. No extra `2K ≤ 2^n` or `K η ≤ 1/2` assumption is needed: when `2^n ≤ 2K` the good window is all of `ZMod (2^n)`, and when `K η ≥ 1/2` the bound exceeds `1`.
- **Period-finding amplitudes**: For Section 4.1, `norm_sq_qft_periodicState_of_dvd` establishes the exact `r ∣ 2^n` amplitudes, `norm_sq_qft_periodicState_ge` proves the sharp general bound `4p / (π² N)` under `p |δ| r ≤ N / 2` (where `p = periodicCount n r s`), and `periodFinding_imperfectQFT_reduction` proves the `(1 - η)` success-probability reduction for arbitrary good-outcome sets `G`.
