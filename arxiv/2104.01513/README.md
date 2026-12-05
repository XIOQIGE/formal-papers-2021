# Finite Time Blow-Up for the Heat Flow of H-Surface with Constant Mean Curvature

Lean 4 formalization of Haixia Li, *Finite time blow-up for the heat flow of H-surface with constant mean curvature* (`arXiv:2104.01513v1`, `math.AP`, 2021).

## Source & Attribution

- **Title**: *Finite time blow-up for the heat flow of H-surface with constant mean curvature*
- **Author(s)**: Haixia Li
- **Copyright**: Copyright © 2021 Haixia Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01513v1 (`arXiv:2104.01513v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, variational functionals, intermediate lemmas (`Lemma 1`, `Lemma 2`), the main finite-time blow-up theorem (`Theorem 1`), explicit maximal lifespan bounds, and the comparison remark (`Remark 1`) from the compiled LaTeX source (`main.tex`), together with constructive intended-domain non-vacuity and separation witnesses on disks and disjoint unions of disks in $\mathbb{R}^2$.

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Section-to-Module Mapping

| Paper Reference | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1, (1.1) | Stationary constant mean curvature $H$-surface equation $\Delta u = 2 H_0 u_x \wedge u_y$ and conformality system on $\Omega \subset \mathbb{R}^2$ | `Papers/arxiv_2104_01513/Defs.lean`: `IsHSurface`, `IsConformalMap` |
| Section 1, (1.2), (1.3) | Heat flow of $H$-surface $u_t - \Delta u = -2 H_0 u_x \wedge u_y$ with Dirichlet boundary condition $u|_{\partial\Omega} = 0$ and initial datum $u(0) = u_0$ | `Papers/arxiv_2104_01513/Defs.lean`: `H10Vec3`, `IsRegularHSurfaceFlow` |
| Section 2, (2.1), (2.2) | Potential energy $E(u) = \frac{1}{2}\int_\Omega |\nabla u|^2\,dx\,dy + \frac{2H_0}{3}\int_\Omega u \cdot (u_x \wedge u_y)\,dx\,dy$, Nehari functional $N(u)$, first Dirichlet eigenvalue $\lambda_1(\Omega)$, and $N(u) \le 3 E(u)$ | `Papers/arxiv_2104_01513/Defs.lean`: `potentialEnergy`, `nehariFunctional`, `firstDirichletEigenvalue2D`, `nehariFunctional_le_three_mul` |
| Section 2, Lemma 1 (2.3) | Energy identity $\int_0^t \int_\Omega |u_s|^2\,dx\,dy\,ds + E(u(t)) = E(u_0)$ and monotonicity of $E(u(t))$ | `Papers/arxiv_2104_01513/SpatialIdentities.lean`, `Papers/arxiv_2104_01513/EnergyIdentity.lean`: `energy_identity`, `potentialEnergy_antitone` |
| Section 2, Lemma 2 | Levine's concavity differential inequality $\phi''\phi - (1+\alpha)(\phi')^2 \ge 0$ and finite-time blow-up | `Papers/arxiv_2104_01513/ConcavityBlowUp.lean`: `levine_concavity_inv_pow`, `levine_concavity_lifespan_le`, `levine_concavity_blowUp`, `levine_concavity_tendsto_atTop` |
| Section 2, Theorem 1 (1.2), (2.4) | Finite-time blow-up ($T < +\infty$) whenever $H_0 \ne 0$ and $E(u_0) < \frac{\lambda_1}{6}\|u_0\|_2^2$, via Step 1 ($E(u(t)) \ge 0$ case) and Step 2 (Levine concavity functional $F(t)$ for $E(u(t_0)) < 0$) | `Papers/arxiv_2104_01513/ConcavityBlowUp.lean`, `Papers/arxiv_2104_01513/BlowUpTheorem.lean`: `step1_no_global_of_energy_nonneg`, `theorem_main_lifespan_bound`, `theorem_main` |
| Section 2, Remark 1 | Non-vacuity of Theorem 1 on a bounded open disk and two-way logical independence between $E(u_0) < \frac{\lambda_1}{6}\|u_0\|_2^2$ and the joint energy/volume blow-up condition of Huang–Tan–Wang (2011) | `Papers/arxiv_2104_01513/Examples.lean`, `Papers/arxiv_2104_01513/MultiDiskExamples.lean`: `theorem_main_nonvacuous`, `remark_2_1_unitDisk_joint_separation`, `remark_2_1_huang_not_implies_initial`, `remark_2_1_huang_energy_not_implies_initial`, `remark_2_1_huang_volume_not_implies_initial`, `remark_2_1_initial_not_implies_huang` |

## Formalization Notes

- **`IsRegularHSurfaceFlow` conventions**: The predicate `IsRegularHSurfaceFlow H₀ Omega u₀ T u` in `Papers/arxiv_2104_01513/Defs.lean` makes explicit the regularity, boundary vanishing, and initial continuity assumptions implicit in the paper's notion of a "regular solution" on $\Omega \times [0, T)$:
  - Spatial-temporal regularity: $u(t) \in C^2(\Omega; \mathbb{R}^3) \cap C(\overline{\Omega}; \mathbb{R}^3)$ with $D^2 u(t) \in L^2(\Omega)$, $u_t(t) \in C^1(\Omega; \mathbb{R}^3) \cap C(\overline{\Omega}; \mathbb{R}^3)$, continuous extensions of $D u(t)$ and $D u_t(t)$ to $\overline{\Omega}$, joint continuity of $u, Du, u_t, Du_t$ on $(0, T) \times \overline{\Omega}$, and integrability of $s \mapsto \int_\Omega \|u_t(s, x)\|^2\,dx$ on $(0, t]$ for all $t \in [0, T)$.
  - Boundary and initial conditions: $u(t)|_{\partial\Omega} = 0$ and $u_t(t)|_{\partial\Omega} = 0$ for $t \in (0, T)$, $u_{\mathrm{Sob}}(0) = u_0 \in H_0^1(\Omega; \mathbb{R}^3)$, continuity of $t \mapsto u_{\mathrm{Sob}}(t)$ in $H_0^1(\Omega; \mathbb{R}^3)$ on $[0, T)$, and right-continuity of $t \mapsto \mathrm{tripleVolumeIntegral}(u_{\mathrm{Sob}}(t))$ at $t = 0$.
  - Domain and lifespan: `IsRegularHSurfaceFlow` is parameterized over arbitrary bounded open $\Omega \subseteq \mathbb{R}^2$ and $H_0 \in \mathbb{R}$, with global existence ($T = +\infty$) represented by universal quantification $\forall T > 0,\, \mathrm{IsRegularHSurfaceFlow}\; H_0\; \Omega\; u_0\; T\; u$. As in the paper, local PDE existence is assumed as a hypothesis via `IsRegularHSurfaceFlow` rather than constructed.
- **`tripleVolumeIntegral` conventions**: `tripleVolumeIntegral u` defines $\int_\Omega u \cdot (u_x \wedge u_y)\,dx\,dy$ as the Bochner integral over $\Omega$ of the pointwise inner product between the Sobolev value representative `sobolevValVec u` and the cross product of the weak partial derivatives `sobolevPartialXVec u`, `sobolevPartialYVec u`. On $C^1(\Omega; \mathbb{R}^3) \cap H_0^1(\Omega; \mathbb{R}^3)$ maps, `tripleVolumeIntegral_eq_setIntegral_of_contDiffOn` identifies it with the classical integral. Under the subcritical initial energy assumption $E(u_0) < \frac{\lambda_1}{6}\|u_0\|_2^2$, `ne_zero_of_init` shows $H_0 \ne 0$ and $u_0 \ne 0$ (and hence `tripleVolumeIntegral u₀ ≠ 0`).
