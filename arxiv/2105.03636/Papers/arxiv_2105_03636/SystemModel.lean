module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.SystemModel.Geometry
public import Papers.arxiv_2105_03636.SystemModel.Channel

/-!
# Three-Dimensional UAV-RIS Geometry, Cascaded Channel Model, and Instantaneous SNR

Umbrella module re-exporting the UAV-RIS system model of `arXiv:2105.03636v1` under standard
Lean axioms across two specialized leaf modules:

- `Papers.arxiv_2105_03636.SystemModel.Geometry`: 3D spherical and planar coordinate maps
  (`sphericalVec`, `exists_sphericalVec_eq`, `relElevation`, `relAzimuth`, `planarProj`,
  `planarEmbed`, `planarProjMatrix`), link distances and path-loss power gains (`d1`, `d2`,
  `pathLength`, `beta1`, `beta2`), Euler $\mathrm{SO}(3)$ rotation matrices (`rotX`, `rotY`,
  `rotZ`, `rotMatrix`), and absolute RIS element positions (`risElementPos`).
- `Papers.arxiv_2105_03636.SystemModel.Channel`: propagation unit direction (`propDir`),
  incoming and outgoing plane-wave matrix-product and spatial-frequency phases (`phiRPlaneWave`,
  `vR`, `phiR`, `phiTPlaneWave`, `vT`, `phiT`), pure-yaw equivalence and nonzero-pitch discrepancy
  witnesses (`phiRPlaneWave_eq_phiR_of_roll_pitch_zero`, `exists_phiRPlaneWave_ne_phiR`,
  `phiTPlaneWave_eq_phiT_of_roll_pitch_zero`, `exists_phiTPlaneWave_ne_phiT`), array response
  vectors (`aR`, `aT`), cascaded BS-RIS-target channels and baseband received signal
  (`channelBSRIS`, `channelRISTarget`, `effectiveChannel`, `receivedSignal`), passive RIS
  constraints with polar amplitude/phase recovery (`IsPassiveRISMatrix`, `IsPassiveRISVec`,
  `risAmplitude`, `risPhase`, `risPhasePos`), and instantaneous SNR factorization (`snr`,
  `snr_eq_factored`, `snr_diagonal_eq`).

## Source correspondence

Formalizes Section III (``), including `\eqref{eq:channel_bs_ris}` and
`\eqref{eq:channel_ris_w}`, together with the instantaneous SNR formulation and passive RIS
constraints of Section IV.A (``, `\eqref{eq:snr_2}`, Problem `\ref{eq:Prob}`)
of Placido Mursia, Francesco Devoti, Vincenzo Sciancalepore, and Xavier Costa-Pérez,
"RISe of Flight: RIS-Empowered UAV Communications for Robust and Reliable Air-to-Ground Networks",
`arXiv:2105.03636v1`.

## Formalization Notes

In Section III (`main.tex` lines 294–341 of `arXiv:2105.03636v1`), the incoming and outgoing
plane-wave phase shifts $\phi_i^R(\boldsymbol{q}, \boldsymbol{r})$ and
$\phi_i^T(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r})$ coincide with the spatial-frequency
expressions $\boldsymbol{v}_R^{\mathrm{T}} \overline{\boldsymbol{c}}_i^{(\Omega)}$ and
$\boldsymbol{v}_T^{\mathrm{T}} \overline{\boldsymbol{c}}_i^{(\Omega)}$ under pure yaw rotation
$\psi_x = \psi_y = 0$, whereas for nonzero pitch or simultaneous roll and pitch the 3D matrix
product differs from the decoupled spatial-frequency formula (`exists_phiRPlaneWave_ne_phiR`,
`exists_phiTPlaneWave_ne_phiT`). Both the matrix-product definitions and the spatial-frequency
model used throughout Sections IV, V, and Appendix A are formalized here, together with both the
$(-\pi, \pi]$ principal argument (`risPhase`) and $(0, 2\pi]$ phase (`risPhasePos`).
-/
