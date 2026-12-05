# Formalization of `arXiv:2106.13252v1`: *Einstein–Rosen waves and the Geroch group*

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Robert F. Penna, *Einstein–Rosen waves and the Geroch group* (`J. Math. Phys.` 62 (2021), [`arXiv:2106.13252v1`](https://arxiv.org/abs/2106.13252)), from `einsteinrosen.tex`.

## Source & Attribution

- **Title**: *Einstein–Rosen waves and the Geroch group*
- **Author(s)**: Robert F. Penna
- **Copyright**: Copyright © 2021 Robert F. Penna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13252 (`arXiv:2106.13252v1`); DOI: https://doi.org/10.1063/5.0061929; *J. Math. Phys.* 62 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Source Correspondence

### Reusable `PaperLib` Prerequisites

1. [`PaperLib/Analysis/SpecialFunctions/BesselQuadraticSum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/BesselQuadraticSum.lean):
   - Building on the uniform factorial/exponential decay bounds and absolute summability of `J_n` in [`PaperLib/Analysis/SpecialFunctions/JacobiAnger.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/JacobiAnger.lean), proves unconditional summability of `J_n(z)^2`, `J_n(z) J_{n+1}(z)`, `n J_n(z)^2`, and `n (-1)^n J_n(z)^2`.
   - Closed-form evaluations of `∑ n (-1)^n J_n(z)^2 = -(z/2) J_0(z) J_1(z)` and `∑ n J_n(z)^2 = (z^2/2)(J_0(z)^2 + J_1(z)^2) - (z/2) J_0(z) J_1(z)` over `ℂ` and `ℝ`, plus strict positivity/negativity witnesses.
2. [`PaperLib/Analysis/Complex/LaurentResidue.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/LaurentResidue.lean):
   - Strictly positive Laurent parts (`Complex.laurentStrictPosPart`), annular Cauchy residues (`Complex.annularResidue`, valid even at essential singularities), and the Cauchy residue pairing theorem (`TauCeti.HasLaurentSeriesOnAnnulus.hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart`).
3. [`PaperLib/Geometry/Lorentzian/WeylCylindricalMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lorentzian/WeylCylindricalMetric.lean) & [`PaperLib/Geometry/Lorentzian/WeylCylindrical.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lorentzian/WeylCylindrical.lean):
   - Four-dimensional Weyl cylindrical spacetime `Lorentzian.WeylCylindricalSpace = ℝ × (0, ∞) × (ℝ ⧸ 2πℤ) × ℝ` with diagonal Weyl metric `Lorentzian.weylCylindricalMetric`, pseudo-orthonormal tetrad proving Lorentzian `(3, 1)` signature everywhere, commuting coordinate fields `(∂_t, ∂_ρ, ∂_φ, ∂_z)`, Killing symmetry and causal characterizations, full Levi-Civita Christoffel symbols and Ricci components, the vacuum Einstein theorem `Lorentzian.ricciTensor_weylCylindricalMetric_eq_zero`, and explicit Minkowski/non-vacuum benchmarks.

### Paper Modules (`Papers.arxiv_2106_13252`)

Umbrella module: [`Papers/arxiv_2106_13252.lean`](Papers/arxiv_2106_13252/) (`namespace Papers.arxiv_2106_13252`).

1. [`EinsteinRosenMetric.lean`](Papers/arxiv_2106_13252/EinsteinRosenMetric.lean) — **Sections 1–2 (`\eqref{eq:metric}`–`\eqref{eq:gamma}`)**:
   - Potentials `einsteinRosenPsi k t ρ = J_0(k ρ) cos(k t)` and `einsteinRosenGamma k t ρ`, global `C^∞` smoothness, wave-number scaling (`k = 1` and general `k : ℝ`), axis values (`ψ(t, 0) = cos(k t)`, `γ(t, 0) = 0`), `2π / k`-time-periodicity, cylindrical wave & quadrature PDEs, `(3, 1)` Lorentzian metric `einsteinRosenMetric k`, `Ric = 0`, `R = 0`, commuting spacelike Killing fields `∂_φ` and `∂_z`, non-stationarity along `∂_t`, nonvanishing Riemann curvature for `k ≠ 0`, and `einsteinRosenWave_k_one_summary`.
2. [`SpectralLaurent.lean`](Papers/arxiv_2106_13252/SpectralLaurent.lean) — **Section 3 (`\eqref{eq:tau}` & Laurent Recurrences)**:
   - Universal twistor/Weyl spectral parameter `spectralParam t ρ ζ = (ρ / 2)(ζ + ζ⁻¹) - t`, unit-circle spectral Laurent coefficients `spectralLaurentCoeff`, `[0, 2π]` integral representation, index evenness, axis values, exponential/polynomial (`O(n⁻³)`) decay, joint `C^∞` smoothness, and differential recurrences.
3. [`SpectralPDERecovery.lean`](Papers/arxiv_2106_13252/SpectralPDERecovery.lean) — **Section 3 (`\eqref{eq:res}` & Universal PDE Recovery)**:
   - Zero-mode extraction `spectralRecoveredPsi` and Breitenlohner–Maison loop-cocycle Cauchy residue `spectralRecoveredGamma`, quadratic series evaluation, global `C^∞` smoothness, satisfaction of the cylindrical wave equation and Weyl quadrature PDEs (`spectralRecovery_real_pde`), and closed-form quadratic witness (`spectralRecovery_sq_witness`).
4. [`DiagonalMonodromy.lean`](Papers/arxiv_2106_13252/DiagonalMonodromy.lean) — **Section 3 (`\eqref{eq:monodromy}`, lines 132–146, 240)**:
   - Diagonal `SL(2, ℝ)` / `SL(2, ℂ)` embeddings (`diagSL2R`, `diagSL2R_eq_dilation`, `diagonal_SL2R_pos_eq_diagSL2R`, `diagSL2C`), intrinsic Killing Gram and unimodular `SL(2, ℝ)` matrices (`weylKillingGram`, `weylKillingSL2R`), metric potential `weylMetricPsi`, and symmetry-axis boundary limit `weylMetricAxisPsi`.
   - Constructive Maclaurin complexification `diagonalMonodromy` of `t ↦ weylMetricAxisPsi g (-t)` and Identity Theorem uniqueness (`IsDiagonalWeylMonodromy`), proving `minkowskiMonodromy = diagonalMonodromy minkowskiCylindricalMetric = 0`, `diagonalMonodromy (einsteinRosenMetric k) = cos(k τ)`, `diagonalMonodromy nonVacuumWeylMetric τ = -τ`, and Geroch diagonal shift `gerochDiagShift`.
5. [`MonodromyDerivation.lean`](Papers/arxiv_2106_13252/MonodromyDerivation.lean) — **Section 3 (`\eqref{eq:tau}`–`\eqref{eq:gseries}`)**:
   - Spectral-parameter substitution `cos_mul_spectralParam_eq`, Bessel generating expansions at `λ = ± i ζ`, three-way Laurent splitting `m_+ + m_0 + m_-` recovering `ψ_k = m_0`, four-double-sum expansion of `m_- ∂_ζ m_+`, and single-series evaluation of the Breitenlohner–Maison residue `2 Res_{ζ = 0}(m_- ∂_ζ m_+)`.
6. [`AppendixBesselRecovery.lean`](Papers/arxiv_2106_13252/AppendixBesselRecovery.lean) — **Section 3 (`\eqref{eq:bessel1}`–`\eqref{eq:bessel2}`) & Appendix A (`\eqref{eq:piece1}`–`\eqref{eq:drhs}`)**:
   - Appendix A quadratic Bessel sum identities (`bessel_quad_alt_appendix`, `bessel_quad_unsigned_appendix`) via `bessel_quad_alt_piece1`, `bessel_quad_alt_piece2`, and termwise radial differentiation (`hasDerivAt_bessel_quad_unsigned_lhs`, `deriv_bessel_quad_unsigned_lhs`), closed-form evaluation `two_mul_annularResidue_er_eq_gamma`, round-trip extraction `diagonalMonodromy_einsteinRosenRecoveredMetric`, and end-to-end recovery `einsteinRosen_monodromy_recovery` / `einsteinRosen_monodromy_recovery_one`.
7. [`PulseWaves.lean`](Papers/arxiv_2106_13252/PulseWaves.lean) — **Universal Diagonal Recovery & Gravitational Pulse Waves (Abstract, Section 2 lines 127–128, Section 3 lines 134–151, 190, 201–206)**:
   - Universal recovery of `(3, 1)` Lorentzian Ricci-flat Weyl metrics `monodromyWeylMetric` from arbitrary entire real-on-`ℝ` monodromy functions, universal round-trip extraction `diagonalMonodromy_monodromyWeylMetric`, axis-sign disproof `not_forall_recoveredPsiReal_zero_right_eq`, and finite multi-mode gravitational pulse waves `pulseWaveMonodromy` / `pulseWaveMetric` with linear superposition in `ψ`, nonlinear quadratic cross-mode coupling in `γ`, and round-trip monodromy extraction `diagonalMonodromy_pulseWaveMetric`.
8. [`PulseWaveExamples.lean`](Papers/arxiv_2106_13252/PulseWaveExamples.lean) — **Concrete Non-Degenerate Gravitational Pulse-Wave Witnesses**:
   - Non-stationary two-mode harmonic pulse wave (`twoModePulseMetric`, `twoModePulse_summary`) and aperiodic non-stationary Gaussian pulse wave (`gaussianPulseMetric`, `gaussianPulse_summary`), including round-trip extraction `diagonalMonodromy_twoModePulseMetric` and `diagonalMonodromy_gaussianPulseMetric`.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the symmetry-axis monodromy sign subtlety in `einsteinrosen.tex` (`arXiv:2106.13252v1`, line 143 under `\eqref{eq:tau}`), its compiling Lean counterexample (`not_forall_recoveredPsiReal_zero_right_eq`), and the sharp repaired theorems (`recoveredPsiReal_zero_right` and `recoveredPsiReal_zero_right_even`).

### 1. Symmetry-axis monodromy rule for non-even monodromy functions

1. **Source location**: `einsteinrosen.tex` (`arXiv:2106.13252v1`), Section 3 (*The Monodromy Function*), lines 142–145, together with equation `\eqref{eq:tau}` on line 149:
   - Lines 142–144: *"First, evaluate the metric function $\psi(t,\rho)$ at $\rho=0$ to get $\psi(t,0) = \cos t$. Then, complexify $t$ to get $m(\tau) = \cos \tau$, $\tau\in\mathbb{C}$. This rule applies to any diagonal vacuum metric of the form \eqref{eq:metric}. For example, it applies to gravitational pulse waves."*
   - Line 149 (`\eqref{eq:tau}`): $\tau = \frac{\rho}{2}(\zeta + \zeta^{-1}) - t$.

2. **Mathematical counterexample**:
   Setting $\rho = 0$ in `\eqref{eq:tau}` yields $\tau = -t$ (not $\tau = t$). Consequently, the $n = 0$ Laurent coefficient at $\rho = 0$ is $m_0(t, 0) = m(-t)$, so $\psi(t, 0) = m(-t)$. If $m : \mathbb{C} \to \mathbb{C}$ is an arbitrary entire function that is real-valued on $\mathbb{R}$, then `Papers.arxiv_2106_13252.monodromyWeylMetric` constructs a genuine smooth $(3, 1)$ Lorentzian Ricci-flat diagonal Weyl metric of the form `\eqref{eq:metric}`, yet when $m$ is not even, $\psi(t, 0) = m(-t) \ne m(t)$ (equivalently, naively complexifying $t \mapsto \tau$ in $\psi(t, 0)$ yields $m(-\tau)$ rather than $m(\tau)$).

   Concretely, for $m(\tau) = \sin \tau$:
   - $m$ is entire and real-valued on $\mathbb{R}$;
   - `monodromyWeylMetric Complex.sin ...` is a genuine $(3, 1)$ Lorentzian vacuum (`Ric = 0`) diagonal metric of the form `\eqref{eq:metric}`;
   - at $(t, \rho) = (\pi / 2, 0)$, the recovered potential satisfies $\psi(\pi / 2, 0) = \sin(-\pi / 2) = -1 \ne 1 = \sin(\pi / 2)$.

   (All explicit waves in the source paper—$\cos(k\tau)$ and finite cosine pulse-wave superpositions—satisfy $m(-\tau) = m(\tau)$, so $\psi(t, 0) = m(-t) = m(t)$ holds on every example considered in the paper.)

3. **Compiling Lean disproof**:
   `Papers.arxiv_2106_13252.not_forall_recoveredPsiReal_zero_right_eq` in [`PulseWaves.lean`](Papers/arxiv_2106_13252/PulseWaves.lean) formalizes and refutes the unqualified universal statement over all genuine `(3, 1)` Lorentzian Ricci-flat diagonal Weyl metrics arising from real-on-`ℝ` entire monodromy functions:
   ```lean
   theorem not_forall_recoveredPsiReal_zero_right_eq :
       ¬ ∀ (m : ℂ → ℂ) (hm : Differentiable ℂ m) (hm_real : ∀ x : ℝ, (m x).im = 0),
         IsLorentzianMetric 3 (monodromyWeylMetric m hm hm_real) →
         (∀ x : WeylCylindricalSpace,
           (monodromyWeylMetric m hm hm_real).leviCivitaConnection.ricciTensor x = 0) →
         ∀ t : ℝ, recoveredPsiReal m t 0 = (m t).re
   ```

4. **Sharp repaired theorems**:
   - **Unconditional exact axis rule** (zero extra hypotheses): `Papers.arxiv_2106_13252.recoveredPsiReal_zero_right` proves `recoveredPsiReal m t 0 = (m (-t)).re` for every $m : \mathbb{C} \to \mathbb{C}$ and $t \in \mathbb{R}$ (so $m(\tau)$ is the complexification of $t \mapsto \psi(-t, 0)$).
   - **Sharp even-monodromy form**: `Papers.arxiv_2106_13252.recoveredPsiReal_zero_right_even` proves `recoveredPsiReal m t 0 = (m t).re` under the sharp symmetry hypothesis `∀ z : ℂ, m (-z) = m z`, which applies directly to `einsteinRosenMonodromy k` (`einsteinRosenPsi_zero_right_eq_monodromy`), `pulseWaveMonodromy s c k` (`recoveredPsiReal_pulseWaveMonodromy_zero_right`), and `gaussianPulseMonodromy`.
