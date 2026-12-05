# Stability of Highly-Twisted Skyrmions from Contact Topology

Lean 4 formalization of Yichen Hu and Thomas Machon, *"Stability of highly-twisted Skyrmions from contact topology"* (`arXiv:2102.13126v1`, 2021).

## Overview

This formalization establishes the contact-topological stability mechanism for two-dimensional chiral Skyrmions and $n\pi$-twisted Skyrmions (including zero-charge $2\pi$-Skyrmioniums) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with reusable Euclidean contact-topology and spherical area-pullback foundations in `PaperLib/`.

All compiled mathematical definitions, symmetry properties, cylindrical contact equivalences, Gray-stability constructions, $z$-symmetry Jacobian scaling laws, unconditional planar nodal-curve isotopies, vacuum-separation obstructions, regional and total Skyrmion charge formulas, the $\mathbb{N}$-valued nodal twist invariant, and smooth compactly supported $n\pi$-Skyrmion and $2\pi$-Skyrmionium witnesses are formalized in `namespace Papers.arxiv_2102_13126` and exported via `Papers/arxiv_2102_13126.lean`.

## Source & Attribution

- **Title:** Stability of highly-twisted Skyrmions from contact topology
- **Authors:** Yichen Hu, Thomas Machon
- **Source:** [https://arxiv.org/abs/2102.13126](https://arxiv.org/abs/2102.13126) (`arXiv:2102.13126v1`, 2021)
- **Copyright & License:** Original paper copyright (c) 2021 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties (CC BY 4.0 §5):** Provided "as is" without warranties or representations of any kind.
- **Modifications & Non-Endorsement:** This Lean 4 formalization is an AI-authored adaptation translating and verifying the mathematical definitions, constructions, and claims in Lean 4; no endorsement by the original authors or arXiv is implied.

## Formalization Notes

Four minor mathematical discrepancies in `main.tex` (`arXiv:2102.13126v1`) were identified during formalization, documented with concrete $S^2$-valued counterexamples, and paired with sharp repairs under standard Lean axioms:

1. **Spin reversal vs. spatial inversion (`main.tex:188-189`, `arXiv:2102.13126v1`):**
   The local twisting energy density $e_{\mathrm{DM}}(x,y,z) = d\,\mathbf{v}\cdot(\nabla\times\mathbf{v})$ is described as breaking both time-reversal and spatial inversion symmetry. Because $e_{\mathrm{DM}}$ is quadratic in $\mathbf{v}$, pure spin reversal $\mathbf{v} \mapsto -\mathbf{v}$ actually leaves `Papers.arxiv_2102_13126.bulkDMDensity` and `Papers.arxiv_2102_13126.thinFilmDMDensity` invariant (`Papers.arxiv_2102_13126.bulkDMDensity_neg`, `Papers.arxiv_2102_13126.thinFilmDMDensity_neg`, witness `Papers.arxiv_2102_13126.exists_unitSphere_bulkDMDensity_timeReversal_invariant`). Negation occurs under spatial inversion (`Papers.arxiv_2102_13126.bulkDMDensity_spatial_inversion_axial`, witness `Papers.arxiv_2102_13126.exists_unitSphere_bulkDMDensity_inversion_breaking`), combined space-and-spin inversion (`Papers.arxiv_2102_13126.bulkDMDensity_spatial_inversion_polar`), or linear Zeeman coupling (`Papers.arxiv_2102_13126.zeemanVerticalCoupling_neg`).

2. **Boundary degeneracy in the global cylindrical Gray extension (`main.tex:213-219`, `\eqref{eq:gray}`, `arXiv:2102.13126v1`):**
   Extending Gray's isotopy $G_t : S_0 \times \mathbb{R} \to S_0 \times \mathbb{R}$ by the identity across $\partial S_0 \times \mathbb{R}$ to produce a global conformal pullback $\phi_t^* \alpha_t = \lambda_t \alpha_0$ on $M \times \mathbb{R}$ requires boundary-collar stationarity near $\partial S_0$: because $\mathbf{v} = \mathbf{e}_z$ outside $S_t$, `EuclideanSpace.blochHelicity` vanishes identically on $\partial S_t$ (`Papers.arxiv_2102_13126.blochHelicity_eq_zero_on_frontier`, `Papers.arxiv_2102_13126.not_isContactFormAt_on_frontier`), and `Papers.arxiv_2102_13126.exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback` constructs an explicit smooth $S^2$-valued isolated chiral Skyrmion family for which no global $C^2$ or smooth conformal pullback exists across $\partial S_0 \times \mathbb{R}$. The sharp repairs hold on any open interior domain (`Papers.arxiv_2102_13126.exists_openChiralDomain_gray_isotopy`) and globally on `openCylinder M` under boundary-collar stationarity (`Papers.arxiv_2102_13126.exists_cylindrical_gray_isotopy`, `Papers.arxiv_2102_13126.collar_pullback_eq_of_stationary`). Crucially, all downstream structural stability results—planar isotopy of $\Gamma_t$ and $v_z$-sign domains (`Papers.arxiv_2102_13126.structural_stability_nodal_isotopy`), invariance of the $\mathbb{N}$ nodal count (`Papers.arxiv_2102_13126.nodalCurveCount_invariant`), vacuum separation (`Papers.arxiv_2102_13126.vacuum_separation_obstruction`), and Section 3 Skyrmion charge conservation—hold unconditionally without collar stationarity.

3. **Levi-Civita factor of $2$ in the charge-density coordinate sum (`main.tex:249`, `\eqref{eq:dens}`, `arXiv:2102.13126v1`):**
   Writing the pullback of the normalized spherical area form $\omega$ as $\frac{1}{4\pi}\epsilon_{abc} v^a \epsilon^{ij} \partial_i v^b \partial_j v^c$ without the $\frac{1}{2!}$ antisymmetrization factor equals `2 * skyrmionChargeDensity v p` everywhere (`Papers.arxiv_2102_13126.leviCivitaDoubleSumChargeDensity_eq_two_mul`), giving `-2` rather than `-1` on `isolatedPiSkyrmion` (`Papers.arxiv_2102_13126.leviCivitaDoubleSumCharge_isolatedPiSkyrmion_closedBall_one`). The normalized spherical area-form pullback is formalized by `Papers.arxiv_2102_13126.skyrmionCharge` and `Papers.arxiv_2102_13126.skyrmionChargeDensity_eq_smoothForm_mpullback`.

4. **Orientation sign and $\tau$-independence of regional $n\pi$-Skyrmion charges (`main.tex:253`, `arXiv:2102.13126v1`):**
   The regional charges of an $n\pi$-twisted Skyrmion are stated as $\sigma\tau/2$ (outer band), $0$ (inner bands), and $\sigma\tau(-1)^{n-1}/2$ (central disc) in terms of the twisting-density sign $\tau \in \{-1,1\}$. Under the standard orientation of $\mathbb{R}^2$ and $S^2$, the exact regional charges are `-(σ * w) / 2`, `0`, and `-(σ * w * (-1)^(n - 1)) / 2`, determined by the background pole sign $\sigma$ and equatorial azimuthal winding number $w \in \mathbb{Z}$ (`Papers.arxiv_2102_13126.skyrmionCharge_outerBand`, `Papers.arxiv_2102_13126.skyrmionCharge_innerBand`, `Papers.arxiv_2102_13126.skyrmionCharge_centralDisc`, `Papers.arxiv_2102_13126.skyrmionCharge_nested_closedBall`), and are invariant under flipping the Bloch helicity sign $\tau$ (`Papers.arxiv_2102_13126.skyrmionCharge_neg_xy`, witness `Papers.arxiv_2102_13126.exists_isolatedPiSkyrmion_opposite_helicity_same_charge`).

## Module Structure

### Reusable Foundations (`PaperLib/`)

| Module | Contents |
| --- | --- |
| `PaperLib.Geometry.Contact.CylindricalLift` | 3D Euclidean curl, cylindrical lifts, Bloch/Néel helicity operators, simultaneous $\mathrm{SO}(3)/\mathrm{SO}(2)$ invariance, boundary vanishing |
| `PaperLib.Geometry.Contact.MetricDualForm` | Metric-dual $1$-forms on $\mathbb{R}^3$ and open cylinders, contact equivalences ($\alpha \wedge d\alpha \neq 0 \iff \mathbf{v}\cdot\nabla'\times\mathbf{v}\neq 0$), conformal pullback determinant identity |
| `PaperLib.Geometry.Contact.LevelSetIsotopy` | Regular-value criterion from nonzero Bloch helicity, compactly supported level-set isotopies, equivariant cylindrical Gray stability, vertical pullback scaling |
| `PaperLib.Geometry.Sphere.AreaPullback` | Spherical area-pullback density, orientation-preserving change of variables, punctured-sphere primitive, Stokes disc/annulus winding formulas, homotopy invariance |

### Paper Formalization (`Papers/arxiv_2102_13126/`)

| Module | Source Coverage (`main.tex`) | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2102_13126.Defs` | `main.tex:180-243`, `\eqref{eq:energy}` | `openCylinder`, `planarLiftDiffeomorph`, `kineticEnergy`, `bulkDMDensity`, `thinFilmDMDensity`, `totalSkyrmionEnergy`, `IsIsolatedChiralSkyrmionPole`, `IsIsolatedChiralSkyrmion`, `nodalZeroSet`, `skyrmionCurveSet`, `stereographicBlochField`, `isolatedPiSkyrmion` |
| `Papers.arxiv_2102_13126.EnergySymmetry` | `main.tex:180-212`, `\eqref{eq:energy}` | `bulkDMDensity_simultaneous_so3`, `bulkDMDensity_spatial_inversion_axial`, `bulkDMDensity_neg`, `thinFilmDMDensity_simultaneous_so2`, `totalSkyrmionEnergy_simultaneous_so2`, `thinFilmDMDensity_quarterTurn`, `isContactForm_cylindricalLift_iff_thinFilmDMDensity_ne_zero`, `isIsolatedChiralSkyrmion_isolatedPiSkyrmion` |
| `Papers.arxiv_2102_13126.BoundaryDegeneracy` | `main.tex:204, 213-219`, `\eqref{eq:gray}` | `blochHelicity_eq_zero_on_frontier`, `mpullback_planarLiftDiffeomorph_eq_vertical_off_interior`, `not_isContactFormAt_on_frontier`, `exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback` |
| `Papers.arxiv_2102_13126.StructuralStability` | `main.tex:213-240`, `\eqref{eq:gray}`, `\eqref{eq:jac}`, `\ref{fig:diffeo}` | `exists_openChiralDomain_gray_isotopy`, `exists_cylindrical_gray_isotopy`, `collar_pullback_eq_of_stationary`, `inverse_jacobian_block_triangular`, `fibered_pullback_z_component_scaling`, `z_component_sign_iff`, `cylindrical_gray_z_component_scaling` |
| `Papers.arxiv_2102_13126.NodalIsotopy` | `main.tex:240-243`, `\ref{fig:anatomy}` | `structural_stability_nodal_isotopy`, `vacuum_separation_obstruction`, `vacuum_separation_obstruction_unitVertical` |
| `Papers.arxiv_2102_13126.SkyrmionCharge` | `main.tex:245-253`, `\eqref{eq:dens}` | `skyrmionCharge`, `skyrmionChargeDensity_eq_smoothForm_mpullback`, `leviCivitaDoubleSumChargeDensity_eq_two_mul`, `skyrmionCharge_transported_closedBall_eq_of_equatorial_or_polar`, `skyrmionCharge_transported_annulus_eq_of_equatorial_or_polar`, `skyrmionCharge_outerBand`, `skyrmionCharge_innerBand`, `skyrmionCharge_centralDisc`, `skyrmionCharge_nested_closedBall`, `exists_isolatedPiSkyrmion_opposite_helicity_same_charge` |
| `Papers.arxiv_2102_13126.SkyrmionWitnesses` | `main.tex:245, 253`, `\ref{fig:whatisit}`, `\ref{fig:anatomy}` | `rationalPairField`, `blochHelicity_rationalPairField`, `evenTwistedSkyrmion`, `smoothSkyrmionium`, `isIsolatedChiralSkyrmion_smoothSkyrmionium`, `skyrmionCharge_smoothSkyrmionium_regions`, `exists_smooth_nested_nPi_skyrmion` |
| `Papers.arxiv_2102_13126.TwistInvariant` | `main.tex:155, 240-245` | `nodalCurveCount`, `nodalCurveCount_invariant`, `no_chirality_preserving_transition_of_nodalCurveCount_ne`, `nodalCurveCount_concentricSpheres`, `nodalCurveCount_isolatedPiSkyrmion`, `nodalCurveCount_smoothSkyrmionium`, `smoothSkyrmionium_separated_from_vacuum`, `nonvacuity_structural_stability_nodal_isotopy`, `nonvacuity_exists_cylindrical_gray_isotopy` |
| `Papers.arxiv_2102_13126` | Umbrella export | Re-exports all eight modules above |
