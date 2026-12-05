# Spectral Analysis of Product Formulas for Quantum Simulation (`arXiv:2102.12655`)

Lean 4 (`v4.36.0`) formalization of Changhao Yi and Elizabeth Crosson, *Spectral Analysis of
Product Formulas for Quantum Simulation* (`arXiv:2102.12655`), proved completely (`sorry`-free)
under standard Lean axioms.

## Source & Attribution

- **Title**: *Spectral Analysis of Product Formulas for Quantum Simulation*
- **Author(s)**: Changhao Yi, Elizabeth Crosson
- **Copyright**: Copyright © 2021 Changhao Yi, Elizabeth Crosson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12655 (`arXiv:2102.12655`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all results in Changhao Yi and Elizabeth Crosson's preprint
(`arXiv:2102.12655`, `main.tex`) inside `namespace Papers.arxiv_2102_12655`, building on canonical
`Mathlib`, `TauCeti`, and `CslibFrontier` carriers (`Matrix ι ι ℂ` with the `ℓ²` operator norm,
`EuclideanSpace ℂ ι`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `Cslib.Quantum.pureState`,
`Cslib.Quantum.IsDensityMatrix`, `TauCeti.dysonSeriesLeft`, `oneSubExpNegDivSelf`, and
`NormedSpace.exp` / `NormedSpace.log`).

- **Fidelity, phase, and leakage bounds** (`FidelityPhase.lean`): Eqs. (2), (7) (Appendix A),
  (13), and (D1) (Appendix D).
- **Spectral perturbation theory** (`Perturbation.lean`): Weyl's inequality (Eq. (11)),
  Lemma 1 (projector derivative bound via off-diagonal projection), reduced resolvent and
  Hellmann–Feynman theorem, and smooth interval spectral projectors.
- **Quantum adiabatic theorem** (`Adiabatic.lean`): Lemma 4 (Eqs. (20)–(22), exact constant `7`
  via Kato's parallel-transport intertwining unitary) and the fidelity-error identity.
- **Magnus expansion & Lie–Trotter effective Hamiltonian** (`MatrixLog.lean`, `Magnus.lean`):
  analytic matrix logarithm, Duhamel identities, Lemma 2 (Appendix B), and single-step and
  multi-step operator-norm Trotter bounds.
- **Eigenstate fidelity/phase bounds & subspace leakage** (`EigenstateLeakage.lean`): Appendix C
  overlap decomposition, Corollary 1 ($L$-independent eigenstate fidelity bound and phase bound),
  and Theorem 1 (multi-state subspace leakage rate bound, Appendix D).
- **Special perturbation theory & phase estimation** (`SpecialPerturbation.lean`,
  `PhaseEstimation.lean`): Lemma 3 (Appendix E), all four sufficient conditions (two-layer, real
  symmetric, 1D nearest-neighbor, frustration-free), the three-layer Pauli counterexample,
  Corollary 2 (improved QPE Trotter scaling), and Appendix G (Robust Phase Estimation).
- **Digital Adiabatic Simulation** (`DigitalAdiabatic.lean`): Appendix F special functions,
  Proposition 1 (Trotter error bounds in DAS), and Corollary 3 (analysis and valid-regime repair
  of the optimal evolution time `T_c`; see [Formalization Notes](#formalization-notes)).
- **Non-degenerate witnesses** (`Witnesses.lean`): concrete non-commuting `2 × 2` Pauli
  Hamiltonian witnesses jointly inhabiting the main theorems.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [arxiv_2102_12655.lean](Papers/arxiv_2102_12655/) | Public umbrella exporting all submodules |
| [Defs.lean](Papers/arxiv_2102_12655/Defs.lean) | Hamiltonians, `trotterStep`, `effectiveHamiltonian`, `IsSpectralProj`, `HasSpectralGap`, error metrics, adiabatic evolutions |
| [FidelityPhase.lean](Papers/arxiv_2102_12655/FidelityPhase.lean) | Eqs. (2), (7), (13), (D1); Appendices A and D |
| [Perturbation.lean](Papers/arxiv_2102_12655/Perturbation.lean) | Weyl's inequality (Eq. (11)), Lemma 1, reduced resolvent, Hellmann–Feynman, `intervalSpectralProj` |
| [Adiabatic.lean](Papers/arxiv_2102_12655/Adiabatic.lean) | Lemma 4 (quantum adiabatic theorem with constant `7`) and fidelity-error identity |
| [MatrixLog.lean](Papers/arxiv_2102_12655/MatrixLog.lean) | Matrix logarithm inverse/norm/smoothness, Duhamel identities, right-factor ODE for `trotterStep` |
| [Magnus.lean](Papers/arxiv_2102_12655/Magnus.lean) | Lemma 2 (Magnus expansion bounds, Appendix B) and operator-norm Trotter bounds |
| [EigenstateLeakage.lean](Papers/arxiv_2102_12655/EigenstateLeakage.lean) | Appendix C overlap decomposition, Corollary 1, and Theorem 1 (leakage rate) |
| [SpecialPerturbation.lean](Papers/arxiv_2102_12655/SpecialPerturbation.lean) | Lemma 3 (Appendix E), four sufficient conditions, and three-layer Pauli counterexample |
| [PhaseEstimation.lean](Papers/arxiv_2102_12655/PhaseEstimation.lean) | Corollary 2 (QPE Trotter scaling) and Appendix G (Robust Phase Estimation) |
| [DigitalAdiabatic.lean](Papers/arxiv_2102_12655/DigitalAdiabatic.lean) | Appendix F special functions, Proposition 1, and Corollary 3 analysis & valid-regime repair |
| [Witnesses.lean](Papers/arxiv_2102_12655/Witnesses.lean) | Concrete `2 × 2` Pauli joint-hypothesis witnesses |

## Mapping from Source Paper to Lean Declarations

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2102_12655` | Status |
| :--- | :--- | :--- |
| Eq. (2), Eq. (7), Appendix A (`main.tex:75-110, 432-470`) | `unitary_state_decomposition`, `euclideanStateError_sq_eq`, `fidelity_phase_euclidean_bounds`, `fidelity_phase_euclidean_bounds_of_opNorm`, `abs_phaseError_le_pi_sqrt_two_mul_opNorm` | Formalized |
| Eq. (11) Weyl's inequality (`main.tex:118-121`) | `weyl_eigenvalue_bound` | Formalized |
| Lemma 1 (`main.tex:125-135`) | `spectralProj_deriv_norm_le`, `spectralProj_deriv_norm_le_within`, `spectralProj_norm_sub_le` | Formalized |
| Eq. (13), Eq. (D1), Appendix D (`main.tex:137-143, 548-598`) | `rankOne_projector_norm_sub_eq`, `trace_proj_densityMatrix_ge_one_sub_norm_sub_sq`, `exists_pureState_trace_proj_eq_one_sub_norm_sub_sq`, `leakage_rate_le_four_mul_norm_sub_sq` | Formalized |
| Lemma 2, Appendix B (`main.tex:147-155, 472-512`) | `effectiveHamiltonian_props`, `magnus_effectiveHamiltonian_bounds`, `magnus_effectiveHamiltonian_sharp`, `singleStepOpError_le_magnus`, `trotterOpError_le_magnus` | Formalized |
| Corollary 1, Appendix C (`main.tex:159-171, 514-546`) | `eigenstate_overlap_spectral_decomp`, `eigenstate_trotter_bounds` | Formalized |
| Theorem 1 (`main.tex:173-187`) | `leakage_rate_bound` | Formalized |
| Lemma 3, Appendix E (`main.tex:206-216, 600-649`) | `linear_perturbation_eigenvalue_second_order`, `special_perturbation_energy_bound`, `special_perturbation_local_scaling`, `appendixE_expectation_diff_exceeds_norm` | Formalized (see note 2) |
| Section 2.2 sufficient conditions & counterexample (`main.tex:191-236`) | `inner_firstOrderPerturb_eq_zero_two_layers`, `exists_real_eigenvector_of_real_symmetric`, `inner_firstOrderPerturb_eq_zero_of_real`, `inner_firstOrderPerturb_eq_zero_of_nearest_neighbor`, `frustration_free_exact_trotter`, `three_layer_pauli_counterexample` | Formalized |
| Lemma 4 (`main.tex:255-276`) | `adiabatic_theorem`, `adiabaticError_eq_sqrt_one_sub_fidelity` | Formalized |
| Proposition 1, Appendix F (`main.tex:334-354, 651-718`) | `dasF0_le`, `dasF1_le`, `dasF2_le`, `dasF2Integral_le`, `dasF2_lt_dasF2Integral`, `dasEffectiveHamiltonian_props_and_derivs`, `das_trotter_error_adiabatic_bound`, `das_adiabaticBound_explicit`, `das_trotter_error_explicit` | Formalized (see note 3) |
| Corollary 2 (`main.tex:379-387`) | `qpe_trotter_scaling` | Formalized |
| Corollary 3 (`main.tex:401-415, 719-723`) | `coro_aqc_hyp_implies_eq`, `coro_aqc_optimalTime_violates_step_bound`, `coro_aqc_surrogate_minimization`, `coro_aqc_valid_regime_optimal` | Repaired (see note 1) |
| Appendix G (`main.tex:725-773`) | `rpeAlpha`, `rpeBeta`, `rpe_exact_probs`, `rpe_tan_identity`, `rpe_trotter_prob_bounds`, `rpe_trotter_phase_diff_bound` | Formalized |
| Non-degenerate witnesses | `witness_two_layer_pauli_spectral`, `witness_adiabatic_pauli_path`, `witness_das_pauli_path` | Verified |

## Formalization Notes

1. **Corollary 3 regime hypothesis (`main.tex:402, 720-723`, `arXiv:2102.12655`)**:
   In Corollary 3, the condition `(8 C₀ + 12 D) D ≤ 3 C₁` is imposed so that
   the surrogate minimizer `T_c = 2 M D / (3 C₁)` satisfies Proposition 1's step-size condition
   `(C₀ + 3 D / 2) T < M / 4`, where `C₀ = ‖H_i‖`, `D = ‖H_i - H_f‖`, and `C₁ = ‖[H_i, H_f]‖`.
   However, because `[H_i, H_f] = [H_i, H_f - H_i]`, submultiplicativity of the operator norm
   implies `C₁ ≤ 2 C₀ D` universally (`Papers.arxiv_2102_12655.norm_comm_le_two_mul_norm_mul_sub`),
   so `3 C₁ ≤ 6 C₀ D < (8 C₀ + 12 D) D` whenever `H_i ≠ H_f`. We formalize:
   - `Papers.arxiv_2102_12655.coro_aqc_hyp_implies_eq`: proving under standard Lean axioms that
     `(8 C₀ + 12 D) D ≤ 3 C₁` implies `H_i = H_f` (so `D = C₁ = 0`).
   - `Papers.arxiv_2102_12655.coro_aqc_optimalTime_violates_step_bound`: proving that whenever
     `[H_i, H_f] ≠ 0` and `M > 0`, `(C₀ + 3 D / 2) T_c ≥ M / 3 > M / 4`, illustrated on the
     non-commuting Pauli pair `H_i = -X`, `H_f = -Z` in
     `Papers.arxiv_2102_12655.witness_das_pauli_path`.
   - `Papers.arxiv_2102_12655.coro_aqc_surrogate_minimization`: verifying the exact AM-GM
     minimization of `T ↦ (D + 3 C₁ T / (2 M))² / (T λ³)` at `T_c = 2 M D / (3 C₁)` with minimum
     `6 D C₁ / (M λ³)`.
   - `Papers.arxiv_2102_12655.coro_aqc_valid_regime_optimal`: a repaired valid-regime choice
     `T_opt = M / (8 (C₀ + 3 D / 2))` strictly inside Proposition 1's validity region
     `(C₀ + 3 D / 2) T_opt = M / 8 < M / 4`, yielding
     `𝒢(T_opt, H̃) ≤ 257 D² (C₀ + 3 D / 2) / (M λ³)` and depth
     `M = O(D² (C₀ + D) / (λ³ ε))`.

2. **Appendix E intermediate estimate (`main.tex:623, 636`, `arXiv:2102.12655`)**:
   In the proof of Lemma 3 (`main.tex:623, 636`), the difference
   `⟨ψ(0)⊥ | H | ψ(0)⊥⟩ - ⟨ψ(0) | H | ψ(0)⟩` can attain `2 ‖H‖` rather than `‖H‖`
   (witnessed by `Papers.arxiv_2102_12655.appendixE_expectation_diff_exceeds_norm` on `H = Z`,
   `ψ(0) = |1⟩`, `ψ(0)⊥ = |0⟩`), which would introduce a factor of `2` in the first term of
   `main.tex:636`. Our formal proof in
   `Papers.arxiv_2102_12655.linear_perturbation_eigenvalue_second_order` instead integrates the
   Hellmann–Feynman derivative `E'(s) = Re Tr(P(s) V)` along `H(s) = H + s V` using Lemma 1 and
   the rank-2 trace bound `norm_trace_sub_rankOne_mul_le`, establishing the strictly sharper bound
   `|Ẽ_k - E_k| ≤ 4 ‖V‖² δt² / g + ‖H_eff - (H + δt V)‖` without any `‖H‖ / g²` factor, which
   directly implies Lemma 3 (`Papers.arxiv_2102_12655.special_perturbation_energy_bound` and
   `Papers.arxiv_2102_12655.special_perturbation_local_scaling`).

3. **Appendix F auxiliary function `ℱ₂` (`main.tex:665`, `arXiv:2102.12655`)**:
   Line 665 of `main.tex` writes `ℱ₂(x) = ∑_{j=2}^∞ x^j / j² = ∫_0^x (-ln(1 - u)) du`, whereas
   the integral expands as `∑_{j=2}^∞ x^j / ((j - 1) j)` and is strictly larger on `(0, 1 / 2]`
   (proved in `Papers.arxiv_2102_12655.dasF2_lt_dasF2Integral`). Both functions satisfy the
   stated upper bound `≤ (x² / 2)(1 + x)` on `[0, 1 / 2]`, which we formalize separately as
   `Papers.arxiv_2102_12655.dasF2_le` and `Papers.arxiv_2102_12655.dasF2Integral_le`.
   Our proof of Proposition 1 (`Papers.arxiv_2102_12655.dasEffectiveHamiltonian_props_and_derivs`)
   bypasses `ℱ₂` by bounding `‖H̃'(s)‖` and `‖H̃''(s)‖` directly through the left-factor Duhamel
   identity `oneSubExpNegDivSelf_neg_ad_deriv_log`.
