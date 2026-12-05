# Formalization of `arXiv:2106.07022v1` in Lean 4

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source (`conference_101719.tex`) of Ammar Al-Jodah and Marwah Alwan, *Robust Speed Control Methodology for Variable Speed Wind Turbines* (`arXiv:2106.07022v1`), together with the corresponding compiling counterexamples and amended statements in Lean 4.

### 1. Two-Mass to Single-Mass Gearbox Stiffness Reduction (`conference_101719.tex`, lines 61, 100–114, Eqs. (1), (10), (12))

- **Compiled statement**: Starting from the two-mass equations
  $$J_{\mathrm{rot}}\dot{\omega}_{\mathrm{rot}} = \tau_{\mathrm{aero}} - \tau_{\mathrm{low\_speed}} - B_{\mathrm{rot}}\omega_{\mathrm{rot}} - k_{\mathrm{rot}}\theta_{\mathrm{rot}}, \qquad J_{\mathrm{gen}}\dot{\omega}_{\mathrm{gen}} = \tau_{\mathrm{high\_speed}} - \tau_{\mathrm{elec}} - B_{\mathrm{gen}}\omega_{\mathrm{gen}} - k_{\mathrm{gen}}\theta_{\mathrm{gen}}$$
  with gearbox ratio $\eta = \tau_{\mathrm{low\_speed}}/\tau_{\mathrm{high\_speed}} = \omega_{\mathrm{gen}}/\omega_{\mathrm{rot}} = \theta_{\mathrm{gen}}/\theta_{\mathrm{rot}}$, Eq. (10) writes $\eta^2 J_{\mathrm{gen}}\dot{\omega}_{\mathrm{gen}}$ on the left-hand side, Eq. (12) writes the combined stiffness term as $-(k_{\mathrm{rot}} - \eta k_{\mathrm{gen}})\theta_{\mathrm{rot}}$, and line 114 writes $k_t = k_{\mathrm{rot}} + \eta k_{\mathrm{gen}}$ and $J_{\mathrm{gen}} = \eta \tau_{\mathrm{elec}}$ (while Eq. (1) writes $J_{\mathrm{aero}}$ for $P_{\mathrm{aero}}$).
- **Note**: Multiplying the generator dynamics by $\eta$ and substituting $\omega_{\mathrm{gen}} = \eta\omega_{\mathrm{rot}}$, $\theta_{\mathrm{gen}} = \eta\theta_{\mathrm{rot}}$, and $\tau_{\mathrm{high\_speed}} = \tau_{\mathrm{low\_speed}}/\eta$ yields
  $$\eta^2 J_{\mathrm{gen}}\dot{\omega}_{\mathrm{rot}} = \tau_{\mathrm{low\_speed}} - \eta\tau_{\mathrm{elec}} - \eta^2 B_{\mathrm{gen}}\omega_{\mathrm{rot}} - \eta^2 k_{\mathrm{gen}}\theta_{\mathrm{rot}}.$$
  Adding this to the rotor equation gives $J_t = J_{\mathrm{rot}} + \eta^2 J_{\mathrm{gen}}$, $\tau_{\mathrm{gen}} = \eta\tau_{\mathrm{elec}}$, $B_t = B_{\mathrm{rot}} + \eta^2 B_{\mathrm{gen}}$, and $k_t = k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}}$ (with a plus sign and factor $\eta^2$, not $-\eta$ or $+\eta$).
- **Lean 4 formalization**:
  - Counterexample: `Papers.arxiv_2106_07022.two_mass_stiffness_erratum_counterexample` in `Papers/arxiv_2106_07022/TurbineModel.lean` ($\eta = 2$, $k_{\mathrm{rot}} = k_{\mathrm{gen}} = 1$, $\theta_{\mathrm{rot}} = 1$, where $(k_{\mathrm{rot}} + \eta^2 k_{\mathrm{gen}})\theta_{\mathrm{rot}} = 5$ whereas $(k_{\mathrm{rot}} - \eta k_{\mathrm{gen}})\theta_{\mathrm{rot}} = -1$ and $(k_{\mathrm{rot}} + \eta k_{\mathrm{gen}})\theta_{\mathrm{rot}} = 3$).
  - Repaired reduction: `Papers.arxiv_2106_07022.two_mass_to_single_mass_reduction`.

### 2. Proportional-Integral Sliding Surface Definition vs. Derivative (`conference_101719.tex`, lines 130–136, Eqs. (17)–(18))

- **Compiled statement**: Eq. (17) defines $s = k_p \dot{e} + k_i e$ where $e = \omega_{\mathrm{rot}} - \omega_{\mathrm{ref}}$, and Eq. (18) states that differentiating $s$ gives $\dot{s} = k_p(\dot{\omega}_{\mathrm{rot}} - \dot{\omega}_{\mathrm{ref}}) + k_i e$.
- **Note**: Differentiating $s = k_p \dot{e} + k_i e$ yields $\dot{s} = k_p \ddot{e} + k_i \dot{e}$, whereas Eq. (18) is the time derivative of the proportional-integral sliding surface $s = k_p e + k_i \int e$ (which matches the Simulink controller diagram `smc_bd.pdf` and Section I's description of a PI-based sliding surface).
- **Lean 4 formalization**:
  - Counterexample: `Papers.arxiv_2106_07022.sliding_surface_definition_erratum_counterexample` in `Papers/arxiv_2106_07022/SlidingModeObserver.lean` ($e(t) = t^2$, $k_p = k_i = 1$ at $t = 1$, where $\frac{d}{dt}(k_p \dot{e} + k_i e) = 4 \ne 3 = k_p \dot{e} + k_i e$).
  - Amended definition and derivative: `Papers.arxiv_2106_07022.piSlidingSurface` and `Papers.arxiv_2106_07022.piSlidingSurface_hasDerivAt`.

### 3. Adaptive Fuzzy Disturbance Observer State Coupling (`conference_101719.tex`, lines 187–201, Eqs. (32)–(35))

- **Compiled statement**: Eq. (32) defines $\dot{z} = -\sigma z + p(\bar{\omega}, u, \hat{\theta})$ with
  $$p(\bar{\omega}, u, \hat{\theta}) = \sigma \omega_2 + \frac{1}{J_t}\tau_{\mathrm{aero}} - \frac{B_t}{J_t}\omega_1 - \frac{1}{J_t}\tau_{\mathrm{gen}} - \frac{1}{J_t}\hat{d}(\bar{\omega} \mid \hat{\theta}),$$
  Eq. (33) defines $\zeta = x_2 - z$ (where $x_2 = \omega_2 = \dot{\omega}_{\mathrm{rot}}$), and Eq. (35) writes $\dot{\zeta} = -\sigma\zeta + \frac{1}{J_t}(\hat{d}(\bar{\omega} \mid \hat{\theta}) - d(\bar{\omega}))$.
- **Note**: Since $\omega_2 = \dot{\omega}_{\mathrm{rot}} = \frac{1}{J_t}\tau_{\mathrm{aero}} - \frac{B_t}{J_t}\omega_1 - \frac{1}{J_t}\tau_{\mathrm{gen}} - \frac{1}{J_t}d$, substituting into $p(\bar{\omega}, u, \hat{\theta})$ gives $\dot{z} = \sigma(\omega_2 - z) + \omega_2 + \frac{1}{J_t}(d - \hat{d})$, so the true derivative $\dot{\zeta} = \dot{\omega}_2 - \dot{z} = -\sigma\zeta + (\dot{\omega}_2 - \omega_2) + \frac{1}{J_t}(\hat{d} - d)$ differs from Eq. (35) whenever $\dot{\omega}_2 \ne \omega_2$.
- **Lean 4 formalization**:
  - Counterexample: `Papers.arxiv_2106_07022.afdo_observer_definition_erratum_counterexample` in `Papers/arxiv_2106_07022/SlidingModeObserver.lean` ($\sigma = J_t = \omega_2 = 1$, $\dot{\omega}_2 = 0$, $z = d = \hat{d} = 0$, where $\dot{\zeta} = \dot{\omega}_2 - \dot{z} = -2 \ne -1 = -\sigma\zeta + \frac{1}{J_t}(\hat{d} - d)$).
  - Repaired error dynamics and composite Lyapunov stability theorem: `Papers.arxiv_2106_07022.afdo_error_dynamics_state` and `Papers.arxiv_2106_07022.composite_lyapunov_deriv_identity_and_bound`.

### 4. Notation Typo in Sliding-Mode Lyapunov Substitution (`conference_101719.tex`, lines 158–169, Eqs. (24)–(27))

- **Compiled statement**: Eq. (25) prints $\dot{V}_1 = s(-k_1 s - k_s \mathrm{sgn}(s) + \frac{k_p}{J_t}\tilde{d})$ and uses $+\frac{k_p}{J_t}\tilde{d}$ after substituting $u_{\mathrm{eq}}$.
- **Note**: The gain symbol $k_s$ is a typographical variant of $k_2$ (as written in Eqs. (24), (26), and (27)), and the sign $+\frac{k_p}{J_t}\tilde{d}$ corresponds to defining the disturbance estimation error as $\tilde{d} = d - \hat{d}$.
- **Lean 4 formalization**: `Papers.arxiv_2106_07022.smc_sliding_dynamics` and `Papers.arxiv_2106_07022.smc_lyapunov_deriv_bound`.

### 5. Parameter Adaptation Law Sign Between Eqs. (40) and (41) (`conference_101719.tex`, lines 217–229, Eqs. (39)–(41))

- **Compiled statement**: With $\tilde{\theta} = \hat{\theta} - \theta^*$ and constant $\theta^*$, Eq. (40) specifies $\dot{\tilde{\theta}} = -\bar{\gamma}\zeta\psi(\bar{\omega})$ (which cancels the $+\frac{1}{J_t}\zeta\tilde{\theta}^T\psi(\bar{\omega})$ cross-term in $\dot{V}_2$ in Eq. (39)), whereas Eq. (41) drops the minus sign and writes $\dot{\hat{\theta}} = \bar{\gamma}\zeta\psi(\bar{\omega})$.
- **Note**: Because $\dot{\tilde{\theta}} = \dot{\hat{\theta}}$ for constant $\theta^*$, canceling the cross-term in Eq. (39) to obtain Eqs. (42)–(43) requires $\dot{\hat{\theta}} = -\bar{\gamma}\zeta\psi(\bar{\omega})$ as in Eq. (40).
- **Lean 4 formalization**: `Papers.arxiv_2106_07022.composite_lyapunov_deriv_identity_and_bound`.

## Source & Attribution

- **Title**: *Robust Speed Control Methodology for Variable Speed Wind Turbines*
- **Author(s)**: Ammar Al-Jodah, Marwah Alwan
- **Copyright**: Copyright © 2021 Ammar Al-Jodah, Marwah Alwan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07022 (`arXiv:2106.07022v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical modeling, proportional-integral (PI) sliding-mode speed controller, normalized fuzzy basis functions, adaptive fuzzy disturbance observer (AFDO), and Lyapunov stability conditions from Sections II–IV of `arXiv:2106.07022v1`. All declarations are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2106_07022`.

## Module Map

- `Papers/arxiv_2106_07022.lean`: Root export module importing `TurbineModel` and `SlidingModeObserver`.
- `Papers/arxiv_2106_07022/TurbineModel.lean`:
  - Tip-speed ratio $\lambda = \omega_{\mathrm{rot}} R / v_{\mathrm{wind}}$, Slootweg empirical power-coefficient model $C_p(\lambda, \beta)$, aerodynamic power $P_{\mathrm{aero}}$, and aerodynamic torque $\tau_{\mathrm{aero}}$ (`tipSpeedRatio`, `powerCoeff`, `aeroPower`, `aeroTorque`, `aeroTorque_eq`).
  - Exact two-mass to single-mass gearbox drivetrain reduction across transmission ratio $\eta \ne 0$ and single-mass dynamics with lumped disturbance $d$ (`two_mass_to_single_mass_reduction`, `single_mass_lumped_dynamics`).
  - Optimal reference rotor speed $\omega_{\mathrm{ref}} = \lambda^{\mathrm{optimal}} v_{\mathrm{wind}} / R$ preserving $C_p(\lambda, 0) = C_p(\lambda^{\mathrm{optimal}}, 0)$ (`tipSpeedRatio_optimalRotorSpeed`, `powerCoeff_at_optimalRotorSpeed`), Table I simulation constants (`tableOneParams`), and energy capture efficiency (`energyCaptureEfficiency`).
- `Papers/arxiv_2106_07022/SlidingModeObserver.lean`:
  - PI sliding surface $s = k_p e + k_i \int e$, equivalent control $u_{\mathrm{eq}}$, discontinuous and smooth ($\tanh$) switching laws $u_{\mathrm{sw}}$, and closed-loop sliding dynamics (`piSlidingSurface_hasDerivAt`, `equivalentControl`, `switchingControl`, `smoothSwitchingControl`, `smc_sliding_dynamics`).
  - Quadratic Lyapunov derivative bound $\dot{V}_1 \le -k_1 s^2 - \frac{k_p}{J_t}|s|\left(\frac{J_t k_2}{k_p} - |\tilde{d}|\right)$, monotonicity of $V_1 = \frac{1}{2}s^2$, and finite-time reaching of the sliding manifold $s = 0$ (`smc_lyapunov_deriv_bound`, `smc_lyapunov_nonpos_of_gain_cond`, `smc_lyapunov_antitone`, `smc_finite_time_reaching`).
  - Two-input product-inference normalized fuzzy basis $\psi(\bar{\omega}) \in \mathbb{R}^{m \times m}$ on `EuclideanSpace ℝ (Fin m × Fin m)` with non-negativity, unit upper bound, and partition-of-unity properties (`fuzzyBasis`, `fuzzyBasis_nonneg`, `fuzzyBasis_le_one`, `sum_fuzzyBasis_eq_one`).
  - AFDO error dynamics $\dot{\zeta} = -\sigma\zeta + \frac{1}{J_t}\langle\tilde{\theta}, \psi(\bar{\omega})\rangle + \epsilon$, adaptive update law $\dot{\hat{\theta}} = -\bar{\gamma}\zeta\psi(\bar{\omega})$, composite Lyapunov derivative bound
    $$\dot{V}_2 \le -\frac{k_p}{J_t}|s|\left(\frac{J_t k_2}{k_p} - |\tilde{d}|\right) - \frac{\sigma}{2}\left(\zeta^2 - \frac{\epsilon^2}{\sigma^2}\right),$$
    negative semi-definiteness outside the residual ball $\zeta^2 \le \epsilon^2/\sigma^2$, and an intended-domain non-vacuity witness (`afdo_error_dynamics_state`, `composite_lyapunov_deriv_identity_and_bound`, `composite_lyapunov_deriv_nonpos_outside_ball`, `wind_turbine_closed_loop_nonvacuous`).
- `## Formalization Notes`: Statement discrepancies identified in the compiled LaTeX source (`conference_101719.tex`), together with compiling counterexamples and amended formulations.

## Scope

- All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical Simulink trajectory plots and empirical mean-square-error comparisons in Section IV (`Figs. 5–10`) are simulation outputs rather than mathematical propositions and are outside the theorem scope; the analytical definitions, model reductions, control laws, and Lyapunov stability criteria of Sections II–IV are formalized in full.
