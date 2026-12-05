module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.SystemModel.Channel
public import Papers.arxiv_2103_08871.SystemModel.AqnmSignal
public import Papers.arxiv_2103_08871.SystemModel.Scattering

/-!
# System Model for RIS-Aided Massive MIMO with Low-Resolution DACs

This module re-exports the Section II downlink system model of Dai, Wang, Pan, Zhi, Ren, and
Wang (`arXiv:2103.08871v2`) across three focused submodules:

* `Papers.arxiv_2103_08871.SystemModel.Channel`: ULA steering vectors, diagonal RIS
  phase-shift and reflection matrices, LoS/Rician channels, and cascaded channels
  $\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G}$, $\mathbf{F} = (\mathbf{F}^H)^H$.
* `Papers.arxiv_2103_08871.SystemModel.AqnmSignal`: AQNM distortion factor $\rho(b)$, linear
  gain $\alpha = 1 - \rho$, quantization noise covariance $\mathbf{R}_{\mathbf{n}_q \mathbf{n}_q}$,
  and four-term downlink received-signal decomposition.
* `Papers.arxiv_2103_08871.SystemModel.Scattering`: canonical product proper complex Gaussian
  scattering space (`CanonicalScatteringSpace`, `canonicalScatteringMeasure`,
  `canonicalGtilde`, `canonicalHtilde`) and mutual independence results.

## Source correspondence

* Eq. (1): `ricianChannelG` (BS-to-RIS Rician channel $\mathbf{G} \in \mathbb{C}^{N \times M}$,
  via `InformationTheory.ricianChannel`).
* Eq. (2): `ricianUserVecH` and `ricianChannelH` (RIS-to-user Rician channels $\mathbf{h}_k$).
* Eq. (3): `losChannelG`, `losUserVec`, `losChannelH` (LoS components $\bar{\mathbf{G}}$,
  $\bar{\mathbf{h}}_k$).
* Eq. (4): `ulaSteeringVec` (ULA steering vector $\mathbf{a}_X(\vartheta)$, via
  `InformationTheory.steeringVector`).
* Section II, RIS reflection matrix: `risReflectionMatrix` and `risPhaseMatrix` ($\mathbf{\Phi}$,
  via `InformationTheory.phaseShiftDiag`).
* Eq. (5) (``): `unquantizedTransmit` ($\mathbf{x} = \mathbf{W}\mathbf{s}$).
* Eq. (6) (``), Eq. (7) (``) & Table I: `aqnmDistortionFactor`
  ($\rho$), `aqnmLinearGain` ($\alpha = 1 - \rho$), `aqnmQuantCov`
  ($\mathbf{R}_{\mathbf{n}_q \mathbf{n}_q}$), and `aqnmQuantizedSignal`
  ($\mathbf{x}_q = \alpha \mathbf{x} + \mathbf{n}_q$).
* Eq. (8) & Eq. (9) (``): `cascadedChannelFH`
  ($\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G} \in \mathbb{C}^{K \times M}$),
  `cascadedChannelF` ($\mathbf{F} \in \mathbb{C}^{M \times K}$), `cascadedUserRowH`,
  `cascadedUserVecF`, `downlinkReceivedVec`, and `userReceivedSignal`.

## Formalization notes

None.
-/
