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

public import Papers.arxiv_2103_08871.ChannelMoments.EntryMoments
public import Papers.arxiv_2103_08871.ChannelMoments.VectorMoments
public import Papers.arxiv_2103_08871.ChannelMoments.QuantNoise

/-!
# Rician Cascaded Channel Moments for RIS-Aided Massive MIMO

This module re-exports the exact second- and fourth-order expectations of the Rician cascaded
base-station (BS)--reconfigurable intelligent surface (RIS)--user channel
$\mathbf{F} = (\mathbf{H}^H \mathbf{\Phi} \mathbf{G})^H \in \mathbb{C}^{M \times K}$ under
maximum ratio transmission (MRT) precoding $\mathbf{W} = \mathbf{F} / \sqrt{T_r}$ and the
additive quantization noise model (AQNM), following Dai, Wang, Pan, Zhi, Ren, and Wang
(`arXiv:2103.08871v2`, Section III) across three focused submodules:

* `Papers.arxiv_2103_08871.ChannelMoments.EntryMoments`: entrywise second- and fourth-order
  expectations and cross-user fourth moments
  (`integrable/expectation_norm_sq_cascadedChannelF_entry`, `expectation_norm_sq_cascadedUserVecF`,
  `expectation_norm_sq_cascadedChannelF_entry_eq_div`,
  `integrable/expectation_norm_pow_four_cascadedChannelF_entry`,
  `integrable/expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry`).
* `Papers.arxiv_2103_08871.ChannelMoments.VectorMoments`: desired-signal fourth moment
  $E_k^{\mathrm{signal}}$, multi-user interference moment $I_{ki}$, and Gram-trace expectation
  $E_k^{\mathrm{noise}}$ (`integrable/expectation_norm_pow_four_cascadedUserVecF`,
  `integrable/expectation_norm_sq_dotProduct_cascadedUserVecF`,
  `integrable/expectation_trace_cascadedChannelF`).
* `Papers.arxiv_2103_08871.ChannelMoments.QuantNoise`: deterministic MRT trace cancellation
  (`mrt_aqnmQuantCov_quadraticForm`) and exact AQNM quantization noise expectation
  $I_k^{\mathrm{DAC}}$ (`integrable/expectation_aqnmQuantNoise_term`).

All results are proved under standard Lean axioms.

## Source correspondence

* Section III, Eq. (10) (MRT precoding $\mathbf{W} = \mathbf{F} / \sqrt{T_r}$):
  `mrt_aqnmQuantCov_quadraticForm`.
* Section III, Theorem 1 (`\delta_c`, `\psi_c(\mathbf{\Phi})`): `deltaFactor`,
  `effectiveLoSCoeff`, and `effectiveLoSCoeff_eq_sum`.
* Eq. (15) (``, $E_k^{\mathrm{signal}}$):
  `expectation_norm_pow_four_cascadedUserVecF`.
* Eq. (16) (``, $I_{ki}$):
  `expectation_norm_sq_dotProduct_cascadedUserVecF`.
* Eq. (17) (``) & Eq. (20) (``, $I_k^{\mathrm{DAC}}$):
  `mrt_aqnmQuantCov_quadraticForm` and `expectation_aqnmQuantNoise_term`.
* Eq. (21) (``,
  $\mathbb{E}\{|\mathbf{f}_{km}|^2\} = \frac{1}{M}\mathbb{E}\{\|\mathbf{f}_k\|^2\}$):
  `expectation_norm_sq_cascadedChannelF_entry`, `expectation_norm_sq_cascadedUserVecF`, and
  `expectation_norm_sq_cascadedChannelF_entry_eq_div`.
* Eq. (22) (``, $\mathbb{E}\{|\mathbf{f}_{km}|^4\}$):
  `expectation_norm_pow_four_cascadedChannelF_entry`.
* Eq. (18) (``) & Eq. (23) (``, $E_k^{\mathrm{noise}}$):
  `expectation_trace_cascadedChannelF`.

## Formalization notes

* In Eq. (15) (``, `IRS-DAC.tex:370`, `arXiv:2103.08871v2`), $E_k^{\mathrm{signal}}$
  writes $K_G^2$ in place of $K_k^2$ in the $N^2(K_G^2 + 2 K_G K_k + 2 K_G + 2 K_k + 1)$ term
  (`expectation_norm_pow_four_cascadedUserVecF`).
* In Eq. (16) (``, `IRS-DAC.tex:383, 385`, `arXiv:2103.08871v2`), the third
  term writes $|\psi_k(\mathbf{\Phi})|^2$ in place of $|\psi_i(\mathbf{\Phi})|^2$
  (`IRS-DAC.tex:383`) and the sixth term writes $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$
  in place of $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2$ (`IRS-DAC.tex:385`)
  (`expectation_norm_sq_dotProduct_cascadedUserVecF`).
* In Eq. (17) (``) and Eq. (20) (``,
  `IRS-DAC.tex:393–411, 455–457`) of `arXiv:2103.08871v2`, Eq. (20) factors the cross-user
  expectation $\mathbb{E}[|\mathbf{f}_{km}|^2 |\mathbf{f}_{im}|^2]$ for $i \neq k$ as
  $\mathbb{E}[|\mathbf{f}_{km}|^2]\mathbb{E}[|\mathbf{f}_{im}|^2]$ despite the shared
  BS-to-RIS channel $\mathbf{G}$, and Eq. (17) omits the resulting cross-user covariance terms
  (`expectation_aqnmQuantNoise_term`).
-/

public section

namespace Papers.arxiv_2103_08871

end Papers.arxiv_2103_08871
