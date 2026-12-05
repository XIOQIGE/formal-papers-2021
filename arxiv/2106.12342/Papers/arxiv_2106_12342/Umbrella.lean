/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2106_12342.CharacteristicRoots
public import Papers.arxiv_2106_12342.FrequencyBounds
public import Papers.arxiv_2106_12342.FrequencyEstimates
public import Papers.arxiv_2106_12342.LinearEstimates
public import Papers.arxiv_2106_12342.LowFrequencyBounds
public import Papers.arxiv_2106_12342.Preliminaries

/-!
# Pitt Inequality for the Linear Structurally Damped $\sigma$-Evolution Equations

Formalization of Khaldi Saïd, *"Pitt inequality for the linear structurally damped
$\sigma$-evolution equations"*, `arXiv:2106.12342v1` (2021), under standard Lean axioms.

## Modules

* `Papers.arxiv_2106_12342.Preliminaries`: spatial and `L²` carriers (`Space n`, `L2Space n`),
  Plancherel Fourier transform `fourierL2`, fractional Laplacian `fractionalLaplacianLp`, Sobolev
  spaces `H^s(ℝⁿ)`, radial power-weighted Lebesgue spaces `L^{ρ, m}(ℝⁿ)`, critical exponent
  `p_crit` (Equation (1.5)), Pitt's inequality (Lemma 2.1, Equation (2.1)), Hausdorff–Young
  inequality (Remark 2.2, Equation (2.2)), and product Hölder inequality (Lemma 2.3).
* `Papers.arxiv_2106_12342.CharacteristicRoots`: characteristic equation roots `λ₁, λ₂`,
  frequency-space solution kernels `K₀, ∂_t K₀, K₁, ∂_t K₁` (Equation (3.1)), ODE verification,
  and low- and high-frequency pointwise asymptotic bounds (Equation (3.2)).
* `Papers.arxiv_2106_12342.FrequencyEstimates`: radial exponential `L^∞` and `L^{2m/(2 - m)}`
  scaling estimates (Section 3, lines 281–290) and ball-truncation extensions of Pitt's
  inequality and Hausdorff–Young from Schwartz functions to `L²(ℝⁿ)`.
* `Papers.arxiv_2106_12342.FrequencyBounds`: uniform Sobolev exponential decay bounds on
  non-low frequencies (`lowFreqCutoff σ δ ≤ ‖ξ‖`, Section 3, line 314) and low-frequency radial
  multiplier combiners.
* `Papers.arxiv_2106_12342.LowFrequencyBounds`: low-frequency (`‖ξ‖ ≤ lowFreqCutoff σ δ`) $L^2$
  decay estimates for `u₀` and `u₁` via Hausdorff–Young and Pitt's inequality (Section 3,
  lines 267–312).
* `Papers.arxiv_2106_12342.LinearEstimates`: physical-space $L^2(\mathbb{R}^n)$ solution
  `evolutionSol` and time derivative `evolutionSolDeriv`, Proposition (``,
  Equation (1.3)), Theorem 1.1 (``, Equations (1.6)–(1.11)), Remark 1.2,
  and Corollary (Equations (1.12)–(1.17)).
-/

namespace Papers.arxiv_2106_12342

end Papers.arxiv_2106_12342
