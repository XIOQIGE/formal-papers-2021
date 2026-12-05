# Qualitative Properties for the 1-D Impulsive Wave Equation: Controllability and Observability (`arXiv:2106.02868v1`)

## Formalization Notes

All citations below refer to the compiled LaTeX source of Walid Zouhair and Akram Ben Aissa, *Qualitative properties for the $1-D$ impulsive wave equation: controllability and observability*, `arXiv:2106.02868v1` (`Qualitative_Properties_for_the_1_-D_Impulsive_Wave_Equation_Controllability_and_Observability.tex`).

### 1. Spectral Expansion and Normalization in Lemma 3.1 (Section 3, lines 488–496)

- **Source statement**: Lemma 3.1 writes that the eigenfunctions $\Phi^n = (\sin(n\pi x), \lambda_n \sin(n\pi x))^\top$ ($\lambda_n = i n \pi$, $n \in \mathbb{Z}^*$) form an orthonormal basis of $\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$ and represents $\mathcal{A}$ and $(S(t))_{t \in \mathbb{R}}$ as
  $$\mathcal{A}x = \sum_{n=1}^{\infty} \lambda_n \langle x, \phi_n \rangle \phi_n, \qquad S(t)x = \sum_{n=1}^{\infty} e^{-n^2 t} \langle x, \phi_n \rangle \phi_n.$$
- **Discrepancies**:
  1. Under the energy inner product $\langle (u, v)^\top, (\tilde{u}, \tilde{v})^\top \rangle_{\mathcal{H}} = \int_0^1 u_x \overline{\tilde{u}_x}\,dx + \int_0^1 v \overline{\tilde{v}}\,dx$ (Eq. (2.5)), $\|\Phi^n\|_{\mathcal{H}}^2 = (n\pi)^2 \int_0^1 \cos^2(n\pi x)\,dx + (n\pi)^2 \int_0^1 \sin^2(n\pi x)\,dx = (n\pi)^2$, so $\|\Phi^n\|_{\mathcal{H}} = |n|\pi \neq 1$; the orthonormal eigenfunctions are $\phi_n = (|n|\pi)^{-1} \Phi^n$.
  2. The sums range over $n \in \mathbb{Z}^* = \mathbb{Z} \setminus \{0\}$ rather than $n \ge 1$ alone (omitting negative frequencies leaves $\phi_{-1} \neq 0$ orthogonal to the span).
  3. Because $\lambda_n = i n \pi$ is purely imaginary, the unitary wave group multiplier is $e^{\lambda_n t} = e^{i n \pi t}$ of modulus $1$, rather than the heat-semigroup factor $e^{-n^2 t}$.
- **Formalization**: Amended in `Papers.arxiv_2106_02868.lemma_3_1_spectral_representation` and `Papers.arxiv_2106_02868.lemma_3_1_generator_expansion` (`Papers/arxiv_2106_02868/WellPosedness.lean`), accompanied by Lean counterexamples `lemma_3_1_erratum_norm_ne_one`, `lemma_3_1_erratum_missing_negative_modes`, and `lemma_3_1_erratum_group_not_heat_semigroup`.

### 2. Full-Space Controllability vs. Velocity Controllability in Theorem 3.1, Case 1 (Section 3, lines 519–554)

- **Source statement**: Theorem 3.1 (Case 1) states that when $\omega = \Omega$, the single-pulse system (3.9) with velocity impulse $B_\Omega \Upsilon_\tau = (0, \Upsilon_\tau)^\top$ at $\tau \in (0, T)$ is approximately controllable in $\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$ at any time $T > 0$. In the proof (Eq. (3.13), lines 538–543), the adjoint condition $B_\Omega^* \vartheta(\cdot, \tau) = 0$ is written as $\sum_{k \in \mathbb{Z}^*} a_k e^{-\lambda_k \tau} \lambda_k \Phi^k(x) = 0$.
- **Note**: For $B_\Omega : L^2(\Omega) \to \mathcal{H}$, $B_\Omega v = (0, v)^\top$, the Hilbert-space adjoint is velocity projection $B_\Omega^*(u, v)^\top = v$ rather than the identity on $\mathcal{H}$. Consequently, $\operatorname{Ran}(S(T-\tau)B_\Omega) = S(T-\tau)(\{0\} \times L^2(\Omega))$ has infinite codimension in $\mathcal{H}$: the target state $\psi^1 = S(T-\tau)(e_1, 0)^\top \in \mathcal{H}$ lies at $\mathcal{H}$-distance $\ge 1$ from $\psi(T, \Upsilon_\tau, 0)$ for every $\Upsilon_\tau \in L^2(\Omega)$. What holds on $\mathcal{H}$ for $\omega = \Omega$ is exact and approximate controllability of the velocity component (or steering onto the affine subspace $S(T)\psi_0 + S(T-\tau)(\{0\} \times L^2(\Omega))$), whereas full-state approximate controllability holds on the finite-dimensional positive-frequency modal subspace $\operatorname{span}\{\Phi^1, \dots, \Phi^N\}$ (Case 2).
- **Formalization**: `Papers.arxiv_2106_02868.theorem_3_1_case1_full_domain_distance_ge_one` and `Papers.arxiv_2106_02868.not_isImpulseApproxControllable_full_domain` formalize the counterexample in `Papers/arxiv_2106_02868/ImpulseControllability.lean`, while `theorem_3_1_case1_velocity_controllable` proves full-domain velocity controllability and `theorem_3_1_modal_approx_controllable` proves Case 2 on $\operatorname{span}\{\Phi^1, \dots, \Phi^N\}$.

### 3. Domain Restriction and Differentiation Sign in Section 4, Case 1 (lines 652–716)

- **Source statement**: Line 652 introduces the impulse observability inequality (4.22) for all $(\Phi^0, \Phi^1) \in L^2(\Omega) \times H^{-1}(\Omega)$, and line 662 expands $\int_\Omega |\Phi_t(x, \tau)|^2\,dx$ using $(n\pi a_n \cos(n\pi \tau) + b_n \sin(n\pi \tau))^2$ and $\|\Phi^0\|_{L^2}^2 + \|\Phi^1\|_{H^{-1}}^2 = \sum_{n=1}^\infty (a_n^2 + b_n^2 / (n^2 \pi^2))$ (omitting the $1/2$ factor from $\int_0^1 \sin^2(n\pi x)\,dx = 1/2$).
- **Note**: As noted explicitly in lines 692–716 of the paper itself, (4.22) does not hold on all of $L^2(\Omega) \times H^{-1}(\Omega)$ at $\tau = 2$ (for $(\Phi^0, \Phi^1) = (\sqrt{2}\sin(\pi x), 0)$, $\Phi_t(\cdot, 2) = 0$ while $\|(\Phi^0, \Phi^1)\|^2 = 1$). Differentiating (4.20) gives $\Phi_t(x, \tau) = \sum_{n=1}^\infty (-n\pi a_n \sin(n\pi \tau) + b_n \cos(n\pi \tau)) \sin(n\pi x)$, and for the paper's diagonal class $b_n = a_n$ ($\Phi^1 = \Phi^0 \in L^2(\Omega)$) at $\tau = 2$, the observability bound $\int_\Omega |\Phi_t(x, 2)|^2\,dx \ge \frac{1}{2} \|(\Phi^0, \Phi^1)\|_{L^2(\Omega) \times H^{-1}(\Omega)}^2$ holds with constant $1/2$.
- **Formalization**: `Papers.arxiv_2106_02868.not_unrestricted_impulse_observability` and `Papers.arxiv_2106_02868.theorem_4_1_diagonal_impulse_observability` in `Papers/arxiv_2106_02868/ImpulseObservability.lean`.

### 4. HUM Duality Factor and Case 2 Rayleigh Quotient in Section 4 (lines 646–730)

- **Source statement**: Lines 646–651 write $T \int_\omega |\Phi_t(x, \tau)|^2\,dx = \langle \Lambda(\Phi^0, \Phi^1), (\Phi^0, \Phi^1) \rangle_{L^2 \times L^2}$ and define $\|\{\Phi^0, \Phi^1\}\|_F := T^{1/2} (\int_\omega |\Phi_t(x, \tau)|^2\,dx)^{1/2}$; in Case 2, the $N = 1$ Rayleigh quotient (4.25) on $\omega = (0, 1/2)$ is reported as $\approx 0.227$.
- **Note**: In the backward problem (4.21), the Dirac impulse $-\mathbf{1}_\omega \Phi_t(x, \tau)\delta_\tau$ integrates over $(0, T)$ to $\int_\omega |\Phi_t(x, \tau)|^2\,dx$ without a factor $T$. Accordingly, the Lean HUM operator and duality identity (`humOperator`, `inner_humOperator_self`) omit the spurious factor $T$, and `humSemiNorm_sq` states the squared scaling $T \|\mathbf{1}_\omega \Phi_t(\cdot, \tau)\|_{L^2(\omega)}^2$ directly. In addition, restoring the $1/2$ Parseval factor from $\int_0^1 \sin^2(n\pi x)\,dx = 1/2$ in the $L^2(\Omega) \times H^{-1}(\Omega)$ norm makes the Case 2 $N = 1$ Rayleigh quotient (`modalObservabilityQuotient_one_half_interval`) on $\omega = (0, 1/2)$ at $t_1 = 2$ equal $\frac{1/2}{1 + \pi^{-2}} \approx 0.454$ rather than the manuscript's $0.227$.

## Source & Attribution

- **Title**: *Qualitative properties for the 1-D Impulsive Wave Equation: Controllability and Observability*
- **Author(s)**: Walid Zouhair, Akram Ben Aissa
- **Copyright**: Copyright © 2021 Walid Zouhair, Akram Ben Aissa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02868 (`arXiv:2106.02868v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results in Sections 2–4 of `arXiv:2106.02868v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Well-posedness)**: First-order impulsive Cauchy problem (2.4) on $\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$ ($\Omega = (0, 1)$), piecewise-continuous regulated trajectories $\mathcal{PC}([0, T]; \mathcal{H})$ (Definition 2.1), and existence and uniqueness of classical solutions for $(\kappa^0, \kappa^1) \in \mathcal{D}(\mathcal{A})$, $\Upsilon_k \in H^1_0(\Omega)$ and mild solutions for $(\kappa^0, \kappa^1) \in \mathcal{H}$, $\Upsilon_k \in L^2(\Omega)$ (Proposition 2.1).
- **Section 3 (Impulse approximate controllability)**: Subdomain control operator $B_\omega = (0, \mathbf{1}_\omega)^\top$, impulse approximate controllability on $[0, T]$ (Definition 3.1), the four-way Hilbert-space dense-range equivalence (Lemma 3.2), full-domain ($\omega = \Omega$) velocity controllability alongside a counterexample to full-state controllability in $\mathcal{H}$ (Theorem 3.1, Case 1), and approximate impulse controllability on the finite-dimensional positive-frequency modal space $\operatorname{span}\{\Phi^1, \dots, \Phi^N\}$ for any measurable $\omega \subseteq \Omega$ of positive Lebesgue measure via Chebyshev polynomials of the second kind (Theorem 3.1, Case 2).
- **Section 4 (Impulse observability inequality)**: Dual space $L^2(\Omega) \times H^{-1}(\Omega)$, homogeneous wave Fourier representation (4.20), HUM operator $\Lambda$ and duality identity (4.21), unrestricted counterexample and diagonal observability inequality $\int_\Omega |\Phi_t(x, 2)|^2\,dx \ge \frac{1}{2} \|(\Phi^0, \Phi^1)\|_{L^2(\Omega) \times H^{-1}(\Omega)}^2$ for $b_n = a_n$ (Case 1), and the finite-mode observability Rayleigh quotient (4.25) on $\omega = (0, 1/2)$ with exact analytical evaluation for $N = 1$ (Case 2; the paper's numerical plots for larger $N$ are not simulated numerically).

See `## Formalization Notes` for statement discrepancies in the compiled source preprint and their formal repairs.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eq. (2.5)) | [`WaveSpace.lean`](Papers/arxiv_2106_02868/WaveSpace.lean), [`WaveGroup.lean`](Papers/arxiv_2106_02868/WaveGroup.lean) | `RealH10Omega`, `DirichletH10`, `ComplexH10`, `WaveEnergySpace`, `sineBasisR`, `sineBasisC`, `dirichletBasisR` |
| Section 2 (Eq. (2.6)), Section 3 (Lemma 3.1) | [`WaveSpectrum.lean`](Papers/arxiv_2106_02868/WaveSpectrum.lean) | `waveEigenbasis`, `waveEigenfunRaw`, `waveGroupOp`, `waveSemigroup`, `waveGenerator` |
| Section 2 (Def. 2.1, Prop. 2.1), Section 3 (Lemma 3.1) | [`WellPosedness.lean`](Papers/arxiv_2106_02868/WellPosedness.lean) | `waveImpulseOp`, `impulsiveWaveTrajectory`, `classical_impulsiveWave_wellPosed`, `mild_impulsiveWave_wellPosed`, `lemma_3_1_spectral_representation`, `lemma_3_1_generator_expansion` |
| Section 3 (Def. 3.1, Lemma 3.2, Thm. 3.1) | [`ImpulseControllability.lean`](Papers/arxiv_2106_02868/ImpulseControllability.lean) | `subdomainImpulseOp`, `singlePulseTerminalState`, `IsImpulseApproxControllable`, `lemma_3_2_denseRange_tfae`, `theorem_3_1_case1_velocity_controllable`, `chebyshev_sin_coeffs_eq_zero_of_ae_eq_zero`, `theorem_3_1_modal_approx_controllable` |
| Section 4 (Eqs. (4.20)–(4.25)) | [`ImpulseObservability.lean`](Papers/arxiv_2106_02868/ImpulseObservability.lean) | `ComplexHMinus1Omega`, `ObservabilityState`, `homWaveDispAt`, `homWaveVelOp`, `humOperator`, `humSemiNorm`, `theorem_4_1_diagonal_impulse_observability`, `modalObservabilityQuotient` |
