# Formalization of `arXiv:2106.15068v1`: *"What is the resonant state in open quantum systems?"*

## Source & Attribution

- **Title**: *What is the resonant state in open quantum systems?*
- **Author(s)**: Naomichi Hatano
- **Copyright**: Copyright © 2021 Naomichi Hatano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15068 (`arXiv:2106.15068v1`); DOI: https://doi.org/10.1088/1742-6596/2038/1/012013; arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization of the mathematical definitions, derivations, and
theorems in Naomichi Hatano, *"What is the resonant state in open quantum systems?"*,
`arXiv:2106.15068v1` (`hatano_updated.tex`, DOI
`10.1088/1742-6596/2038/1/012013`), inside `namespace Papers.arxiv_2106_15068`.

All declarations compile with zero `sorry`s using only the **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). Every mathematical equation, spectral classification, PDE/ODE
conservation law, Feshbach reduction, Green's-function contour identity, and biorthogonal
eigenstate identity in Sections 1–3.3 of the compiled LaTeX source is formalized, with six minor
literal discrepancies in the source equations documented, refuted by concrete counterexamples, and
proved in repaired form in [Formalization Notes](#formalization-notes). Schematic illustrations (`fig1`–`fig4`),
experimental commentary in Section 2.2, and prose-only narrative discussion in Sections 1, 2.6, and 4
carry no additional unformalized mathematical claims; their geometric and physical content (`fig2`
Riemann-sheet quadrants, `fig3` survival-probability time-reversal symmetry, `fig4` non-Markovian
memory propagation, and Section 2.6 exterior-lead normalization growth) is captured by the modules
below.

## Module Map

- [`Papers/arxiv_2106_15068.lean`](Papers/arxiv_2106_15068/) — root export importing all eight
  paper modules.
- [`CoupledOscillator.lean`](Papers/arxiv_2106_15068/CoupledOscillator.lean) — **Section 2.1**: coupled-pendulum ODE
  system, matrix representation, normal modes `(1, 1)` and `(1, -1)` with frequencies `\omega^2`
  and `\omega^2 + 2\alpha`, general superposition equivalence, and beat dynamics.
- [`SiegertSpectrum.lean`](Papers/arxiv_2106_15068/SiegertSpectrum.lean) — **Sections 1 and 2.2**: Landauer conductance
  bound, 1D Schrödinger solutions, scattering and Siegert boundary conditions, probability current
  conservation (`|A|^2 = |B|^2 + |C|^2`, `R + T = 1`), absence of real nonzero Siegert eigenstates,
  two-sheeted Riemann surface bijections for `E(k) = \hbar^2 k^2 / (2m)` (`fig2`), and square-well
  scattering amplitudes, quantization branches, and bound-state existence.
- [`TimeReversalSymmetry.lean`](Papers/arxiv_2106_15068/TimeReversalSymmetry.lean) — **Sections 2.2–2.3**: explicit
  square-well continuum scattering witness, complex-conjugation symmetries `k \mapsto -k^*` and
  time-reversal symmetry of survival probability (`fig3`), antilinear commutation identity (Eq.
  `(14)`, ``), symmetry breaking for complex eigenvalues, and explicit `2 \times 2`
  antiunitary witness.
- [`BoundaryMomentumFlux.lean`](Papers/arxiv_2106_15068/BoundaryMomentumFlux.lean) — **Section 2.4**: piecewise
  integration by parts on `[-L, L]` (Eqs. `(16)`–`(17)`), 1D boundary momentum flux (Eq. `(18)`
  /`` repair and counterexample), 3D box divergence theorem (Eq. `(21)`/``
  repair and counterexample), bound-state `L \to \infty` convergence, scattering-state finite-`L`
  flux vanishing vs. `L \to \infty` non-convergence erratum, and Siegert boundary-flux asymptotics.
- [`ExpandingBoxNorm.lean`](Papers/arxiv_2106_15068/ExpandingBoxNorm.lean) — **Sections 2.5–2.6**: expanding-box norm
  `N_n(t)` along `L(t) = L_0 + (\mathrm{Re}(\hbar k_n)/m) t` differentiated via
  `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`, proving `\dot{N}_n(t) = 0`,
  exponential fixed-box decay vs. expanding-box conservation on an explicit resonant square-barrier
  eigenstate, and exterior-lead probability growth for Section 2.6.
- [`FeshbachFormalism.lean`](Papers/arxiv_2106_15068/FeshbachFormalism.lean) — **Section 3.1**: complementary Hilbert-space
  projections, spatial projections on `Lp ℂ 2 volume`, Feshbach Schur-complement nonlinear eigenvalue
  equivalence, repaired Duhamel and non-Markovian Volterra equations (`feshbach_Q_duhamel_eq`,
  `feshbach_nonMarkovian_evolution_ihbar_eq`), and Eqs. `(43)`–`(44)` (``,
  ``) errata counterexamples.
- [`GreenFunctionNonHermitian.lean`](Papers/arxiv_2106_15068/GreenFunctionNonHermitian.lean) — **Section 3.2**: retarded and
  advanced resolvents and effective Feshbach Hamiltonians, strict non-Hermiticity and explicit
  complex-eigenvalue witness, exact flat-space roots `dispRootPlus`/`dispRootMinus` of
  `K^2 = k^2 \pm i\epsilon`, first-order approximation repair (Eq. `(48)`/`` erratum),
  and operator-valued Fourier contour evaluation with `\eta \to 0^+` limits and prefactor errata.
- [`BiorthogonalEigenstates.lean`](Papers/arxiv_2106_15068/BiorthogonalEigenstates.lean) — **Section 3.3**: left/right
  eigenstate duality for `J` and `J†`, biorthogonal vanishing and completeness, biorthonormal
  probability norm vs. standard ket norm, explicit non-Hermitian vs. Hermitian `2 \times 2`
  witnesses, and Jordan exceptional-point breakdown witness.

## Shared Infrastructure

- `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz` (`PaperLib/MeasureTheory/Integral/MovingBoundaryLeibniz.lean`) — general moving-boundary Leibniz differentiation rule used in `ExpandingBoxNorm.lean`.

## Formalization Notes

This file records the minor discrepancies identified during formalization of the compiled source
`hatano_updated.tex` (`arXiv:2106.15068v1`, Naomichi Hatano,
*"What is the resonant state in open quantum systems?"*, DOI `10.1088/1742-6596/2038/1/012013`).
Each item below is accompanied in Lean 4 by both a compiling refutation theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and the repaired mathematical identity used
throughout the formalization.

### 1. Missing factor of `\hbar` in 1D momentum flux (Eq. `(18)` / ``, `hatano_updated.tex:351-357`)

- **Compiled statement**: Eq. `(18)` (``) identifies the imaginary part of
  $[\psi(x)^* \frac{d}{dx}\psi(x)]_{x=-L}^L$ directly with the real part of
  $[\psi(x)^* \hat{p}\psi(x)]_{x=-L}^L$, where $\hat{p} := \frac{\hbar}{i}\frac{d}{dx}$.
- **Discrepancy**: With $\hat{p} = (\hbar/i)\frac{d}{dx}$,
  $\mathrm{Re}([\psi^* \hat{p}\psi]_{-L}^L) = \hbar\,\mathrm{Im}([\psi^* \psi']_{-L}^L)$,
  so a factor of $\hbar$ is omitted (which coincides only in units $\hbar = 1$).
- **Lean formalization (`Papers/arxiv_2106_15068/BoundaryMomentumFlux.lean`)**:
  - Counterexample: `Papers.arxiv_2106_15068.erratum_eq170_missing_hbar` (exhibits $\hbar = 2$ and
    a smooth outgoing wave with `HasSiegertBC ψ 1 1 1 1` at $L = 1$ where the imaginary part is $2$
    while the real momentum flux is $4$).
  - Repaired theorem: `Papers.arxiv_2106_15068.momentumFlux_re_eq_hbar_mul_probCurrent_diff`.

### 2. Omitted factor `\psi(\vec{x})^*` in 3D surface momentum flux (Eq. `(21)` / ``, `hatano_updated.tex:365-369`)

- **Compiled statement**: Eq. `(21)` (``) writes the surface counterpart of the
  volume matrix element $\int_\Omega \psi(\vec{x})^* \nabla^2\psi(\vec{x})\,dV$ as
  $\int_{\partial\Omega} \hat{\vec{p}} \cdot \vec{n}\,dS$.
- **Discrepancy**: Integration by parts on a box $\Omega = [-L, L]^3$ gives
  $\int_\Omega \psi^* \nabla^2\psi\,dV = \int_{\partial\Omega} \psi^*(\nabla\psi \cdot \vec{n})\,dS - \int_\Omega \|\nabla\psi\|^2\,dV$,
  so the integrand of the surface momentum flux must include $\psi(\vec{x})^*$ (and the real part
  of $\int_{\partial\Omega} \psi^* (\hat{\vec{p}}\psi \cdot \vec{n})\,dS$ carries the factor $\hbar$
  noted in Item 1).
- **Lean formalization (`Papers/arxiv_2106_15068/BoundaryMomentumFlux.lean`)**:
  - Counterexample: `Papers.arxiv_2106_15068.erratum_eq200_missing_psi_conj` (evaluates
    $\psi(x, y, z) = 2 + i x^2$ on $[-1, 1]^3$ with $\hbar = 1$, where the true momentum flux has
    real part $32$ while omitting $\psi^*$ yields $16$).
  - Repaired theorems: `Papers.arxiv_2106_15068.box3D_laplacian_ibp`,
    `Papers.arxiv_2106_15068.im_box3D_laplacian_eq`.

### 3. Non-convergence of `L \to \infty` boundary flux and kinetic integral for scattering states (`hatano_updated.tex:371-373`)

- **Compiled statement**: Claims that Eq. `(18)` (``) vanishes in the limit
  $L \to \infty$ for scattering states satisfying $|A|^2 = |B|^2 + |C|^2$, and that one can therefore
  take the limit $L \to \infty$ in $\langle d^2/dx^2 \rangle_L$ (Eq. `(16)` / ``) to
  conclude reality of Eq. `(15)` (``).
- **Discrepancy**: For generic scattering states with $A \ne 0$, $B \ne 0$, and $C \ne 0$, the real
  part $\mathrm{Re}([\psi^* \hat{p}\psi]_{-L}^L)$ and $\mathrm{Im}\langle d^2/dx^2 \rangle_L$
  both vanish *identically* for every finite $L \ge \ell$. However, the full complex boundary term
  $[\psi^* \hat{p}\psi]_{-L}^L = -2i\hbar k\,\mathrm{Im}(B^* A e^{-2ikL})$ oscillates without
  converging to $0$ as $L \to \infty$, and $\mathrm{Re}\langle d^2/dx^2 \rangle_L \to -\infty$
  because $\psi' \notin L^2(\mathbb{R})$, so $\lim_{L \to \infty} \langle d^2/dx^2 \rangle_L$ does
  not exist in $\mathbb{C}$.
- **Lean formalization (`Papers/arxiv_2106_15068/BoundaryMomentumFlux.lean`)**:
  - Counterexamples and refutations:
    `Papers.arxiv_2106_15068.scatteringState_boundaryFlux_and_integral_diverge` and
    concrete square-well witness `Papers.arxiv_2106_15068.erratum_scattering_boundary_and_integral_diverge`.
  - Repaired finite-$L$ theorems: `Papers.arxiv_2106_15068.scatteringState_boundary_eq`,
    `Papers.arxiv_2106_15068.scatteringState_flux_eq_zero`.

### 4. Prefactor `1/(i\hbar)` and propagator sign in Feshbach Duhamel and Volterra equations (Eqs. `(43)`–`(44)` / ``, ``, `hatano_updated.tex:542-552`)

- **Compiled statement**: Solves Eq. `(42)` (``),
  $i\hbar \frac{d}{dt}(Q|\Psi(t)\rangle) = QHP(P|\Psi(t)\rangle) + QHQ(Q|\Psi(t)\rangle)$
  with $Q|\Psi(0)\rangle = 0$, as
  $Q|\Psi(t)\rangle = \int_0^t d\tau\, e^{i QHQ (t-\tau)/\hbar} QHP(P|\Psi(\tau)\rangle)$ (Eq.
  `(43)`, ``), and substitutes this into Eq. `(41)` (``) to obtain
  Eq. `(44)` (``).
- **Discrepancy**: Because the ODE has $i\hbar$ on the left-hand side and $+QHQ$ on the right-hand
  side, variation of constants gives $\frac{1}{i\hbar} \int_0^t d\tau\, e^{-i QHQ (t-\tau)/\hbar} QHP(P|\Psi(\tau)\rangle)$:
  the literal formulas omit the factor $\frac{1}{i\hbar}$ and use the opposite sign $+i$ in the
  propagator exponent.
- **Lean formalization (`Papers/arxiv_2106_15068/FeshbachFormalism.lean`)**:
  - Counterexamples and universal refutations: `Papers.arxiv_2106_15068.erratum_eq420_witness`,
    `Papers.arxiv_2106_15068.erratum_eq420_false`, `Papers.arxiv_2106_15068.erratum_eq430_witness`,
    `Papers.arxiv_2106_15068.erratum_eq430_false`, and
    `Papers.arxiv_2106_15068.erratum_eq420_sign_false` (showing the $+i$ exponent fails even when
    $1/(i\hbar)$ is restored).
  - Repaired theorems: `Papers.arxiv_2106_15068.feshbach_Q_duhamel_eq`,
    `Papers.arxiv_2106_15068.feshbach_nonMarkovian_evolution_eq`,
    `Papers.arxiv_2106_15068.feshbach_nonMarkovian_evolution_ihbar_eq`.

### 5. Missing factor of `1/2` in first-order expansion of `K^2 = k^2 + i\epsilon` (Eqs. `(48)`–`(49)` / ``, `hatano_updated.tex:587-595`)

- **Compiled statement**: Solves $K^2 = k^2 + i\epsilon$ (Eq. `(48)`, ``) via
  $K = k + i\delta\,\mathrm{sgn}\,k$ (Eq. `(49)`) with $\delta = \epsilon / |k|$.
- **Discrepancy**: Squaring $k + i(\epsilon/|k|)\,\mathrm{sgn}\,k$ gives
  $(k^2 - \epsilon^2/k^2) + 2i\epsilon$, whose imaginary part is $2\epsilon \ne \epsilon$ even to
  first order in $\epsilon$. The correct first-order approximation with $O(\epsilon^2)$ residual uses
  $\delta = \epsilon / (2|k|)$, and the exact roots are $\pm \mathrm{dispRootPlus}(k, \epsilon)$.
- **Lean formalization (`Papers/arxiv_2106_15068/GreenFunctionNonHermitian.lean`)**:
  - Refutations: `Papers.arxiv_2106_15068.hatano_approx_sq`,
    `Papers.arxiv_2106_15068.erratum_eq457_approx_false`,
    `Papers.arxiv_2106_15068.erratum_eq457_first_order_false`.
  - Exact and repaired theorems: `Papers.arxiv_2106_15068.dispRootPlus_sq`,
    `Papers.arxiv_2106_15068.eq_dispRootPlus_or_neg_iff`,
    `Papers.arxiv_2106_15068.dispRootPlus_corrected_approx_sq`,
    `Papers.arxiv_2106_15068.dispRootPlus_corrected_approx_bound`.

### 6. Prefactors `\mp i` and damping factors `e^{\mp \eta t / \hbar}` in Fourier-transformed Green's functions (Eqs. `(51)`–`(52)`, `hatano_updated.tex:607-619`)

- **Compiled statement**: States in Eqs. `(51)`–`(52)` that
  $G^{\mathrm{ret}}(t) := \frac{1}{2\pi}\int_{-\infty}^\infty \frac{e^{-iEt/\hbar}}{E - (QHQ - i\eta)}\,dE$
  equals $e^{-i QHQ t/\hbar}$ for $t > 0$ (and $0$ for $t < 0$), and symmetrically for
  $G^{\mathrm{adv}}(t)$ with $t < 0$.
- **Discrepancy**: By Cauchy's residue theorem for a self-adjoint bounded operator $QHQ$ and
  $\eta > 0$, the integral $\frac{1}{2\pi}\int_{-\infty}^\infty e^{-iEt/\hbar}(E - (QHQ - i\eta))^{-1}\,dE$
  converges in operator norm to $(-i) e^{-\eta t/\hbar} e^{-i QHQ t/\hbar}$ for $t > 0$ (and $0$
  for $t < 0$), while $G^{\mathrm{adv}}(t)$ converges to $(+i) e^{\eta t/\hbar} e^{-i QHQ t/\hbar}$
  for $t < 0$ (and $0$ for $t > 0$). Even in the limit $\eta \to 0^+$, the factors $\mp i$ persist.
- **Lean formalization (`Papers/arxiv_2106_15068/GreenFunctionNonHermitian.lean`)**:
  - Refutations: `Papers.arxiv_2106_15068.erratum_retarded_fourier_false`,
    `Papers.arxiv_2106_15068.erratum_advanced_fourier_false`,
    `Papers.arxiv_2106_15068.erratum_retarded_fourier_eta_limit_false`,
    `Papers.arxiv_2106_15068.erratum_advanced_fourier_eta_limit_false`.
  - Repaired theorems: `Papers.arxiv_2106_15068.tendsto_retardedGreensInt_of_neg`,
    `Papers.arxiv_2106_15068.tendsto_retardedGreensInt_of_pos`,
    `Papers.arxiv_2106_15068.tendsto_advancedGreensInt_of_pos`,
    `Papers.arxiv_2106_15068.tendsto_advancedGreensInt_of_neg`,
    `Papers.arxiv_2106_15068.tendsto_retardedGreens_eta_zero_of_pos`,
    `Papers.arxiv_2106_15068.tendsto_advancedGreens_eta_zero_of_neg`.
