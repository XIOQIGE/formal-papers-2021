# An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of Cholera

Lean 4 formalization of Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of Cholera* (`arXiv:2105.12675v1`, `template.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical statement discrepancies and structural adjustments identified in the compiled source of Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of Cholera* (`arXiv:2105.12675v1`, `template.tex`), together with the corresponding Lean 4 counterexamples and adjusted formulations.

### 1. Absorbing-Set Dissipation Rate in Section 2.2 (Theorem 1)

- **Compiled location**: `template.tex`, lines 163–183 (Section 2.2, Theorem 1).
- **Statement in source**: Theorem 1 asserts that
  $$\Omega = \left\{(T, P, W) \in \mathbb{R}_+^3 \;\middle|\; T + P \le \frac{\Lambda}{\mu + \gamma} + 1,\; W \le \frac{\kappa \Lambda}{c(\mu + \gamma)} + 1\right\}$$
  is an absorbing set for the within-host system `(2.1)`, using the differential inequality $\frac{\mathrm{d}(T+P)}{\mathrm{d}t} = \Lambda - \mu T - \gamma P - \delta P W \le \Lambda - (\mu + \gamma)(T + P)$.
- **Note**: On $\mathbb{R}_+^3$, $-\mu T - \gamma P$ is bounded above by $-\min(\mu, \gamma)(T + P)$ rather than $-(\mu + \gamma)(T + P)$. Whenever $\Lambda / \mu > \Lambda / (\mu + \gamma) + 1$ (equivalently $\Lambda \gamma > \mu(\mu + \gamma)$ for positive parameters), the stationary infection-free equilibrium $E_0 = (\Lambda / \mu, 0, 0)$ satisfies all standing positivity assumptions yet never enters $\Omega$. In particular, this occurs on the paper's own simulation parameters $(\Lambda, \mu, \alpha, \gamma, \delta, \varepsilon, \kappa, c) = (1, 0.1, 1, 0.5, 0.3, \varepsilon, \kappa, c)$ (Section 2.3.1, line 305), where $\Lambda / \mu = 10 > \frac{1}{0.6} + 1 \approx 2.67$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2105_12675.Cholera.not_absorbing_withinHostAbsorbingSetOrig` and `Papers.arxiv_2105_12675.Cholera.not_absorbing_withinHostAbsorbingSetOrig_simParams` (`Papers/arxiv_2105_12675/WithinHostDynamics.lean`).
  - Adjusted formulation: Replacing $\mu + \gamma$ by the uniform dissipation rate $m = \min(\mu, \gamma)$ yields the sharp absorbing set `Cholera.withinHostAbsorbingSet` (`Papers/arxiv_2105_12675/WithinHostDefs.lean`), proved to absorb every nonnegative trajectory in finite time in `Cholera.withinHost_eventually_mem_absorbingSet` (`Papers/arxiv_2105_12675/WithinHostDynamics.lean`).

### 2. Hopf Bifurcation Condition in Section 2.3.1 (Proposition 3)

- **Compiled location**: `template.tex`, lines 250–256 (Section 2.3.1, Proposition 3).
- **Statement in source**: Proposition 3 states that the fast subsystem `(2.2)` has a Hopf point whenever
  $$\mu = \Gamma - \frac{\Gamma^4}{\alpha \Lambda^2}, \qquad \Gamma > \mu,$$
  where $\Gamma = \gamma + \delta W$ (whereas line 302 at the end of its proof derives the stronger inequality $\Gamma > 2\mu$).
- **Note**: When $\mu < \Gamma < 2\mu$ and $\mu = \Gamma - \frac{\Gamma^4}{\alpha \Lambda^2}$ (for example $\Lambda = 1$, $\alpha = 1$, $\Gamma = 3 / 4$, $\mu = 111 / 256$, or the Lean witness $\Lambda = 9 / 4$, $\alpha = 2$, $\Gamma = 3 / 2$, $\mu = 1$), the equilibrium $P_1^* = \Gamma^2 / (\alpha \Lambda)$ satisfies $\operatorname{tr}(J) = 0$ but $\det(J) = \Gamma(\Gamma - 2\mu) < 0$. Consequently, $P_1^*$ lies on the lower unstable saddle branch with two real eigenvalues of opposite sign rather than a purely imaginary conjugate pair.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2105_12675.Cholera.hopf_counterexample_gamma_between_mu_and_two_mu` (`Papers/arxiv_2105_12675/WithinHostBifurcation.lean`).
  - Adjusted formulation: The exact necessary and sufficient condition for a Hopf point of `(2.2)` is $\mu = \Gamma - \frac{\Gamma^4}{\alpha \Lambda^2}$ together with $\Gamma > 2\mu$, proved in `Papers.arxiv_2105_12675.Cholera.exists_isFastHopfPoint_iff` (`Papers/arxiv_2105_12675/WithinHostBifurcation.lean`).

### 3. Bounded-Bacterial-Age Renewal Reduction and Persistence Hypothesis in Section 3.5 (Theorem 4)

- **Compiled location**: `template.tex`, lines 536–605 (Section 3.5, Theorem 4).
- **Statement in source**: Theorem 4 asserts global asymptotic stability of the endemic equilibrium of `(3.1)` when $\rho = 0$ and $\mathcal{R}_0 > 1$, by restructuring `(3.1)` into the bounded-bacterial-age system `(3.15)` with maximal environmental bacterial age $\bar{a} < \infty$ and applying the Volterra–Lyapunov result of Meehan–Calsina–Trawicki (2019).
- **Notes and adjustments**:
  - **Bounded-bacterial-age threshold and renewal-kernel derivation**: Truncating environmental bacterial age to $[0, \bar{a}]$ yields the strictly smaller renewal reproduction number $\mathcal{R}_0(\bar{a}) = S_0^* \int_0^{\bar{\tau}} A(\tau)\,\mathrm{d}\tau < \mathcal{R}_0$ (with $\bar{\tau} = \bar{a} + G(\omega_0)$ and $\mathcal{R}_0(\bar{a}) \to \mathcal{R}_0$ as $\bar{a} \to \infty$) and a shifted endemic equilibrium $(S^*_{\bar{a}}, I^*_{\bar{a}}, V^*_{\bar{a}}, B^*_{\bar{a}})$ for `(3.15)`. Accordingly, the sharp threshold for the truncated system is $1 < \mathcal{R}_0(\bar{a})$ rather than $1 < \mathcal{R}_0$. In addition, the formalization repairs four algebraic/calculus slips in the renewal-kernel derivation (`template.tex`, lines 567–595): (i) preserving the $1/g$ Jacobian and survival-kernel factors in the change of variables $\theta = a + G(\omega)$ rather than assuming $g \equiv 1$; (ii) factoring $S(t-\theta)F(t-\theta)$ out of $K_e(\theta)$ and integrating over $a$ rather than $\theta$; (iii) combining the direct and environmental kernels as $A(\tau) = K_h(\tau) + K_e(\tau)$ (with $K_h$ supported on $[0, G(\omega_0)]$) rather than a case split; and (iv) using the full support $[0, \bar{a} + G(\omega_0)]$ rather than $[0, \omega_0]$ in the renewal integral.
  - **Uniform persistence and boundedness hypothesis**: As in the Meehan–Calsina–Trawicki (2019) Volterra–Lyapunov argument, global attractivity to $(S^*_{\bar{a}}, I^*_{\bar{a}}, V^*_{\bar{a}}, B^*_{\bar{a}})$ requires excluding the disease-free boundary and ensuring uniform continuity for Barbalat's lemma. The Lean theorem explicitly assumes a uniform persistence and boundedness hypothesis `hbdd` ($0 < m \le S(t), F(t) \le M$ for $t \ge t_0$).
- **Formalization**:
  - Renewal reduction and adjusted threshold: `Papers.arxiv_2105_12675.Cholera.forceOfInfection_eq_renewal_integral`, `Papers.arxiv_2105_12675.Cholera.renewalReproductionNumber_eq`, and `Papers.arxiv_2105_12675.Cholera.exists_pos_one_lt_renewalReproductionNumber` (`Papers/arxiv_2105_12675/BetweenHostRenewal.lean`).
  - Volterra–Lyapunov global stability under `hbdd`: `Papers.arxiv_2105_12675.Cholera.tendsto_endemic_of_renewal_sol` and `Papers.arxiv_2105_12675.Cholera.betweenHost_boundedBacteria_global_stability` (`Papers/arxiv_2105_12675/BetweenHostGlobalStability.lean`).

## Source & Attribution

- **Title**: *An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of Cholera*
- **Author(s)**: Beryl Musundi
- **Copyright**: Copyright © 2021 Beryl Musundi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12675 (`arXiv:2105.12675v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every formalizable definition, proposition, theorem, and proof argument in the compiled manuscript `template.tex` (lines 1–634) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2105_12675`:

- **Within-host scale (Section 2)**: the 3D compartmental ODE model `(2.1)` with quadratic pathogen Allee effect and slow immune response, forward invariance of the nonnegative orthant, global existence and uniqueness (`Proposition 1`), dissipative absorbing set (`Theorem 1`), fast-subsystem equilibrium and local stability analysis (`Proposition 2`), saddle-node and Hopf bifurcations (`Proposition 3`), singular-limit slow manifold `(2.10)` (restoring the immune-growth factor $\kappa$ in $g(\omega) = \kappa \phi^{-1}(W) - cW$ at line 336 to match system `(2.10)`), analytical verification of the numerical bifurcation parameter thresholds reported in Section 2.3.1, and immune-status coupling to the between-host model.
- **Between-host scale (Section 3)**: the immune-status-structured PDE/ODE system `(3.1)` with direct human-to-human and indirect environmental transmission, characteristic method of lines (`Proposition 4`), mild and classical well-posedness and uniqueness, basic reproduction number $\mathcal{R}_0$, linearized spectral stability of the disease-free equilibrium for $\mathcal{R}_0 < 1$ and instability for $\mathcal{R}_0 > 1$ (`Theorem 2`), existence and uniqueness of the positive endemic equilibrium for $\mathcal{R}_0 > 1$ (`Proposition 5`), linearized spectral stability of the endemic equilibrium when $\rho = 0$, $\beta_e = 0$, and $g(\omega) = 1$ (`Theorem 3`, `endemic_spectral_stability_of_noWaning_direct`), and Volterra renewal reduction with global asymptotic stability of the shifted endemic equilibrium in the permanent-immunity, bounded-bacterial-age regime ($\rho = 0$, $\mathcal{R}_0(\bar{a}) > 1$) via a Volterra–Goh Lyapunov functional (`Theorem 4`).

Numerical trajectory plots in Figures 1–3 (`hpf.png`, `aut.png`, `r4.png`, not bundled in the arXiv source archive) are empirical visualizations outside the formal theorem scope; the exact parameter threshold values quoted in Section 2.3.1 (`δ ≈ 1.201`, `δ ≈ 0.5158`, `W ≈ 1.547`) are formally verified.

The mathematical discrepancies and structural adjustments in `arXiv:2105.12675v1`—the candidate absorbing-set dissipation rate $\mu + \gamma$ instead of $\min(\mu, \gamma)$ in Section 2.2 (`Theorem 1`), the Hopf condition $\Gamma > \mu$ instead of $\Gamma > 2\mu$ in Section 2.3.1 (`Proposition 3`), and the bounded-bacterial-age restructuring `(3.15)` with adjusted threshold $1 < \mathcal{R}_0(\bar{a})$ and explicit persistence/boundedness hypothesis `hbdd` in Section 3.5 (`Theorem 4`)—are documented in `## Formalization Notes` with compiling counterexamples and adjusted formulations.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2105_12675.lean`](Papers/arxiv_2105_12675/) | Umbrella | Re-exports all 12 submodules |
| [`WithinHostDefs.lean`](Papers/arxiv_2105_12675/WithinHostDefs.lean) | §2.1–2.3 | `WithinHostParams`, 3D vector field `withinHostField`, absorbing sets, fast subsystem & Jacobian, equilibria, slow manifold `slowManifoldW`, simulation benchmark |
| [`WithinHostDynamics.lean`](Papers/arxiv_2105_12675/WithinHostDynamics.lean) | §2.2 | Forward orthant invariance, global existence & uniqueness (Proposition 1), absorbing set with rate $\min(\mu, \gamma)$ (Theorem 1), counterexample to $\mu + \gamma$ |
| [`WithinHostBifurcation.lean`](Papers/arxiv_2105_12675/WithinHostBifurcation.lean) | §2.3.1–2.3.2 | Fast equilibria & stability (Proposition 2), saddle-node fold, Hopf characterization & sharpness counterexample (Proposition 3), slow manifold inversion |
| [`WithinHostLink.lean`](Papers/arxiv_2105_12675/WithinHostLink.lean) | §2.3.1–2.3.2 | Numerical bifurcation thresholds (`δ ≈ 1.201`, `δ ≈ 0.5158`, `W ≈ 1.547`), slow immune nullcline & pathogen activation threshold, multiscale coupling `withinHostToBetweenHostParams` |
| [`BetweenHostDefs.lean`](Papers/arxiv_2105_12675/BetweenHostDefs.lean) | §3.1 | `BetweenHostParams`, transit-age coordinate `charAge`, `survivalKernel`, `reproductionNumber`, `dfeCharFn`, `charDensity`, mild & classical solution predicates |
| [`BetweenHostPDE.lean`](Papers/arxiv_2105_12675/BetweenHostPDE.lean) | §3.1 | Characteristic PDE verification & regularity across $t = G(\omega)$ (Proposition 4) |
| [`BetweenHostUniqueness.lean`](Papers/arxiv_2105_12675/BetweenHostUniqueness.lean) | §3.1 | Global uniqueness of mild and classical solutions via Gronwall estimates |
| [`BetweenHostDFEStability.lean`](Papers/arxiv_2105_12675/BetweenHostDFEStability.lean) | §3.2 | Linearized DFE eigenmodes `(3.3)`, characteristic equation `(3.5)`, linearized spectral stability for $\mathcal{R}_0 < 1$ and instability for $\mathcal{R}_0 > 1$ (Theorem 2) |
| [`BetweenHostEndemic.lean`](Papers/arxiv_2105_12675/BetweenHostEndemic.lean) | §3.3 | Existence, positivity, and uniqueness of the endemic equilibrium for $\mathcal{R}_0 > 1$ (Proposition 5) |
| [`BetweenHostEndemicStability.lean`](Papers/arxiv_2105_12675/BetweenHostEndemicStability.lean) | §3.4 | Linearized endemic characteristic equation `(3.12)` and linearized spectral stability when $\rho = 0$, $\beta_e = 0$, $g \equiv 1$ (Theorem 3) |
| [`BetweenHostRenewal.lean`](Papers/arxiv_2105_12675/BetweenHostRenewal.lean) | §3.5 | Age-bounded bacterial density `bacteriaAgeDensity`, Volterra infectivity kernels, $\mathcal{R}_0(\bar{a})$, and renewal integral reduction `(3.15)` |
| [`BetweenHostGlobalStability.lean`](Papers/arxiv_2105_12675/BetweenHostGlobalStability.lean) | §3.5 | Volterra–Goh Lyapunov functional `volterraLyapunov`, dissipation identity, and global stability of the shifted endemic equilibrium for $\rho = 0$ and $\mathcal{R}_0(\bar{a}) > 1$ (Theorem 4) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2105_12675
lake exe axioms --module Papers.arxiv_2105_12675
```
