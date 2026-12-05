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

public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Coupling
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Measures
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.MixedEval
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Mixed
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Quad
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Independence

/-!
# Proper Complex Gaussian Moment Helpers for Cascaded Rician Channels

This module re-exports the scaling factor `deltaFactor`, the effective line-of-sight RIS coupling
`effectiveLoSCoeff`, and exact second- and fourth-order proper complex Gaussian moment and
column-independence lemmas (`arXiv:2103.08871v2`, Section III).
-/
