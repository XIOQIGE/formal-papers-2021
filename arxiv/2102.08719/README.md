# The Square Integrable Representations on Generalized Weyl-Heisenberg Groups

Lean 4 formalization of Fatemeh Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg groups* (`arXiv:2102.08719v1`, `ssquar.int._GWH.tex`).

## Source & Attribution

- **Title**: *The square integrable representations on generalized Weyl-Heisenberg groups*
- **Author(s)**: Fatemeh Esmaeelzadeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.08719 (`arXiv:2102.08719v1`); arXiv math.RT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All definitions, constructions, lemmas, theorems, corollaries, remarks, and examples from Sections 2, 3, and 4 of `ssquar.int._GWH.tex` (`arXiv:2102.08719v1`) are formalized inside `namespace Papers.arxiv_2102_08719` on canonical locally compact group, semidirect product, Pontryagin duality, Plancherel, and $L^2$-space carriers from `Mathlib`, `TauCeti`, and `PaperLib`, strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three statement discrepancies in `arXiv:2102.08719v1` are accompanied by formal counterexamples under standard Lean axioms and repaired formulations (see `## Formalization Notes` below):
1. Section 2 (`ssquar.int._GWH.tex:63`): the modular function of $G_\tau$ has exponent $\delta_H(h)^{-1}$ rather than $\delta_H(h)$ (`counterexample_modularCharacter_gTau_sec2`, `modularCharacter_gTau_eq`).
2. Section 3.2 (`ssquar.int._GWH.tex:225–226, 238–247`): the Fourier transform of $\psi \circ \theta_{(h,k)^{-1}}$ transforms via the dual shear $(k', n') \mapsto (\tau_{h^{-1}}(k' k^{n'}), n')$ with factor $\delta_H(h)$ (`coeFn_plancherel_twistPullback`), and admissibility of $\psi$ for $\rho$ is characterized sharply by essential boundedness of `quasiRegularWeight` on $(K \times \mathbb{Z}, \mu_K \times \mathrm{count})$ rather than a pointwise condition (`counterexample_theorem_3_6_ii`, `isWaveletVector_quasiRegularRep_iff`).
3. Section 4 Example 4.2 (`ssquar.int._GWH.tex:267`): the Schrödinger representation on $\mathbb{H}(E(n))$ requires the central circle factor $z$ (`counterexample_example42_omitted_z`, `coeFn_euclideanSchrodingerRep`).

## Formalization Notes

Each statement discrepancy below was identified while formalizing Fatemeh Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg groups* (`arXiv:2102.08719v1`, `ssquar.int._GWH.tex`), and is backed by a compiling counterexample theorem and repaired formulation inside `namespace Papers.arxiv_2102_08719` under standard Lean axioms.

1. **Modular Character of $G_\tau$ (Section 2, `ssquar.int._GWH.tex:63`)**:
   - *Compiled source statement*: Section 2 (`ssquar.int._GWH.tex:63`) writes $\Delta_{G_\tau}(h, k) = \delta_H(h)\,\Delta_H(h)\,\Delta_K(k)$, where $\delta_H : H \to (0, \infty)$ satisfies $d\mu_K(k) = \delta_H(h)\,d\mu_K(\tau_h(k))$.
   - *Discrepancy*: Because $d\mu_K(\tau_h(k)) = \delta_H(h)^{-1}\,d\mu_K(k)$ (i.e. `mulEquivHaarChar (τ h) = (deltaH τ h)⁻¹`), right translation by $(h_0, k_0)$ scales the left Haar measure $d\mu_{G_\tau}(h, k) = \delta_H(h)\,d\mu_H(h)\,d\mu_K(k)$ by $\delta_H(h_0)^{-1}\,\Delta_H(h_0)\,\Delta_K(k_0)$ rather than $\delta_H(h_0)\,\Delta_H(h_0)\,\Delta_K(k_0)$. Notably, the reciprocal factor $\delta_H(h)^{-1}$ does appear in Section 3.2 (`ssquar.int._GWH.tex:211`).
   - *Formal witness and repair*: `Papers.arxiv_2102_08719.counterexample_modularCharacter_gTau_sec2` exhibits $x = (1, 0)$ in the dyadic affine group $\mathbb{Z} \times_\tau \mathbb{R}$, where $\Delta_{G_\tau}(x) = 2$ while $\delta_H(1)\,\Delta_H(1)\,\Delta_K(0) = 2^{-1}$; `Papers.arxiv_2102_08719.modularCharacter_gTau_eq` proves $\Delta_{G_\tau}(k, h) = \delta_H(h)^{-1}\,\Delta_H(h)$ (for abelian $K$, where $\Delta_K = 1$).

2. **Plancherel Twist Formula and Theorem 3.6(ii) (Section 3.2, `ssquar.int._GWH.tex:225–226, 238–247`)**:
   - *Compiled source statements*: Inside the proof of Theorem 3.6(ii) (`ssquar.int._GWH.tex:238`), the paper writes $\widehat{(\psi \circ \theta)}(k', n') = \delta_H^{-1}(h)\,\hat{\psi}(k', n') \circ \theta_{(h,k)^{-1}}$ and carries an inverted $\delta_H^{-1}(h)$ factor into Eq. (3.6) (`ssquar.int._GWH.tex:240–243`). Theorem 3.6(ii) (`ssquar.int._GWH.tex:225–226`) states that $\psi \in L^2(\widehat{K} \times \mathbb{T})$ is a wavelet vector if $\int_{H \times_\tau K} |\hat{\psi}(k', n') \circ \theta_{(h,k)^{-1}}|^2\,d\mu_{H \times_\tau K}(h, k) < \infty$, leaving $(k', n') \in K \times \mathbb{Z}$ unquantified and factoring the weight out of $\int_K \sum_{n' \in \mathbb{Z}} |\hat{f}(k', n')|^2 (\cdots)\,d\mu_K(k')$ in `ssquar.int._GWH.tex:247`.
   - *Discrepancy*: Pushing $\psi \circ \theta_{(h,k)^{-1}}$ through the Plancherel transform on $\widehat{K} \times \mathbb{T}$ yields the dual shear $(k', n') \mapsto (\tau_{h^{-1}}(k' k^{n'}), n')$ (`dualShear`) with scaling factor $\delta_H(h)$ rather than $\delta_H(h)^{-1}$. Squaring gives $\delta_H(h)^2$, which combines with $\delta_H(h)^{-1}$ from the fiberwise Plancherel identity (`lintegral_cwtQuasiRegular_fiber`) and $\delta_H(h)^{-1}\,d\mu_{G_\tau}(h, k) = d\mu_H(h)\,d\mu_K(k)$ to give the exact $L^2(\mathbb{H}(G_\tau))$-norm identity against `quasiRegularWeight`. Moreover, `quasiRegularWeight τ μK μH ψ (k', n')` depends nontrivially on $(k', n')$, so finiteness at a particular $(k', n')$ (or even on all $n' \ne 0$) does not imply $W_\psi f \in L^2(\mathbb{H}(G_\tau))$.
   - *Formal witnesses and repair*: `Papers.arxiv_2102_08719.coeFn_plancherel_twistPullback` establishes the exact Plancherel formula for $\psi \circ \theta_{(h,k)^{-1}}$ with factor $\delta_H(h)$ and dual shear `(τ h⁻¹ (k' * k ^ n'), n')`; `Papers.arxiv_2102_08719.lintegral_cwtQuasiRegular_sq_eq` proves the exact Plancherel–Tonelli identity for $\|W_\psi f\|_{L^2(\mathbb{H}(G_\tau))}^2$; `Papers.arxiv_2102_08719.counterexample_theorem_3_6_ii` constructs a nonzero $\psi \in L^2(\widehat{\mathbb{R}} \times \mathbb{T})$ for $H = \{1\}$, $K = \mathbb{R}$ whose wavelet weight vanishes identically for every $(k', n')$ with $n' \ne 0$ (in particular at $(1, 1)$), yet $\int_{\mathbb{H}(G_\tau)} |W_\psi \psi|^2 = \infty$ so $\psi$ is not a wavelet vector; `Papers.arxiv_2102_08719.memLp_cwtQuasiRegular_iff_essSup_lt_top` and `Papers.arxiv_2102_08719.isWaveletVector_quasiRegularRep_iff` characterize admissibility of $\psi \ne 0$ by essential boundedness `essSup (quasiRegularWeight τ μK μH ψ) (μK.prod Measure.count) < ⊤`, with non-vacuity verified in `Papers.arxiv_2102_08719.exists_waveletVector_quasiRegularRep`.

3. **Omitted Central Factor $z$ in Example 4.2 (Section 4, `ssquar.int._GWH.tex:267`)**:
   - *Compiled source statement*: Example 4.2 (`ssquar.int._GWH.tex:267`) writes $\pi(\sigma, x, \omega, z)f(\xi) = e^{2\pi i x(\xi - \omega)} f((\xi - \omega)_{\sigma^{-1}})$, omitting the central factor $z \in \mathbb{T}$ (without $z$, the operator family fails multiplicativity on $\mathbb{H}(E(n))$).
   - *Formal witness and repair*: `Papers.arxiv_2102_08719.counterexample_example42_omitted_z` proves on $E(2)$ that every bounded linear operator family $\pi_0$ satisfying the literal $z$-omitted formula on line 267 fails multiplicativity ($\pi_0(g_1 g_2) f \ne \pi_0(g_1)(\pi_0(g_2) f)$ for explicit $g_1, g_2 \in \mathbb{H}(E(2))$ and any nonzero $f \in L^2(\mathbb{R}^2)$) and disagrees with `euclideanSchrodingerRep 2` at $z = -1$; `Papers.arxiv_2102_08719.coeFn_euclideanSchrodingerRep` restores `(z : ℂ)` matching Section 3.1 Eq. (3.1).

4. **Typographical & Null-Set Clarifications**:
   - Line 73 (`ssquar.int._GWH.tex:73`): the multiplication display writes ${\omega_2}_{h_1}(k)$ for ${\omega_2}_{h_1}(k_1)$ and the inversion display omits index `1` on $k, \omega, z$ and prints $\tau_{h_1}^{-1}$ for $\tau_{h_1^{-1}}$; the exact group laws are formalized in `mkGWH_mul` and `mkGWH_inv`.
   - Line 262 (`ssquar.int._GWH.tex:262`): writes $\hat{\tau_\sigma}((\omega)$ with a doubled parenthesis; line 264 (`ssquar.int._GWH.tex:264`) prints $\sigma_{\sigma_2}$ for $\sigma_1 \sigma_2$ in the first coordinate of $\mathbb{H}(E(n))$ multiplication (`gwhEuclidean_mul`).
   - Lines 195–197 (Remark 3.5): the cancellation step in the proof of irreducibility for $H = \mathbb{R}^+$, $K = \mathbb{R}$ quantifies over $a, \omega$ after restricting to a positive-measure set on which $\bar{f}(\xi) \ne 0$ modulo null-set order; `isIrreducible_schrodingerRep` and `isIrreducible_affineSchrodingerRep` prove unconditional irreducibility cleanly via the $h = 1$ Plancherel–Tonelli argument.

## Module Structure

| Module | Source Section | Main Formalized Content |
| :--- | :--- | :--- |
| [`Papers.arxiv_2102_08719`](Papers/arxiv_2102_08719/) | Full paper | Top-level module re-exporting all six formalization modules |
| [`GroupStructure`](Papers/arxiv_2102_08719/GroupStructure.lean) | Section 2 | `GTau`, `deltaH`, `gTauHaarMeasure`, `modularCharacter_gTau_eq`, `dualAction`, `dualGTau`, `gwhTwist`, `GWHGroup`, `mkGWH_mul`, `mkGWH_inv`, `gwhHaarMeasure_eq_map_prod`, `counterexample_modularCharacter_gTau_sec2` |
| [`SchrodingerRep`](Papers/arxiv_2102_08719/SchrodingerRep.lean) | Section 3.1 | `schrodingerRep`, `continuous_schrodingerRep_apply`, Theorem 3.1 (`schrodingerRep_orthogonality_iff_compactSpace`), Corollary 3.2 (`isIrreducible_schrodingerRep_of_compactSpace`), `IsWaveletVector`, `IsSquareIntegrableRep`, `IsAdmissibleWavelet`, `waveletConstant`, `cwtSchrodinger`, Corollary 3.3 (`isSquareIntegrable_schrodingerRep_iff_compactSpace`), `witness_realReflection_schrodingerRep` |
| [`SchrodingerRemarks`](Papers/arxiv_2102_08719/SchrodingerRemarks.lean) | Section 3.1 (Remarks 3.4–3.5) | Unitary-equivalence transfer lemmas, Remark 3.4 (`dualSchrodingerRep`, `plancherelEquiv_dualSchrodingerRep`), unconditional irreducibility (`isIrreducible_schrodingerRep`, `isIrreducible_dualSchrodingerRep`), Remark 3.5 counterexamples (`exists_noncompact_trivialRight_isIrreducible_schrodingerRep`, `affineSchrodingerRep`, `witness_affinePos_counterexample_converse_cor32`) |
| [`QuasiRegularRep`](Papers/arxiv_2102_08719/QuasiRegularRep.lean) | Section 3.2 (Eq. (3.5), Thm. 3.6(i), Eq. (3.6)) | `twistPullback`, `quasiRegularRep`, `continuous_quasiRegularRep_apply`, `dualShear`, `coeFn_plancherel_twistPullback`, Eq. (3.5) (`coeFn_plancherel_quasiRegularRep`), `cwtQuasiRegular`, Theorem 3.6(i) (`cwtQuasiRegular_eq_integral`), `lintegral_cwtQuasiRegular_fiber` |
| [`QuasiRegularWeight`](Papers/arxiv_2102_08719/QuasiRegularWeight.lean) | Section 3.2 (Thm. 3.6(ii)) | `quasiRegularWeight`, `quasiRegularWeight_independent_of_rep`, `lintegral_cwtQuasiRegular_sq_eq`, `memLp_cwtQuasiRegular_iff_essSup_lt_top`, `isWaveletVector_quasiRegularRep_iff`, `counterexample_theorem_3_6_ii`, `exists_waveletVector_quasiRegularRep` |
| [`Examples`](Papers/arxiv_2102_08719/Examples.lean) | Section 4 (Examples 4.1–4.3) | Example 4.1 (`StandardWeylHeisenberg`, `standardWeylRep`, `isIrreducible_standardWeylRep`), Example 4.2 (`soAction`, `EuclideanGroup`, `euclideanSchrodingerRep`, `counterexample_example42_omitted_z`), Example 4.3 (`ClassicalHeisenberg`, `heisenbergSchrodingerRep`), `examples_nonvacuity` |

## Upstream Reusable Modules

- `PaperLib.MeasureTheory.Group.SemidirectProduct`: automorphism Haar scaling, semidirect-product Haar measures, modular characters, compactness vs. finite Haar measure (`compactSpace_iff_haar_univ_lt_top`).
- `PaperLib.Analysis.Fourier.PontryaginPlancherel`: Pontryagin–Plancherel duality (`plancherelEquiv`), automorphism modulus inversion (`mulEquivHaarChar_congr`), Plancherel biduality, and Euclidean instances.
- `PaperLib.Analysis.Fourier.CompactCirclePlancherel`: Plancherel equivalence `prodCirclePlancherelEquiv` on $L^2(\widehat{K} \times \mathbb{T}) \simeq_{\mathrm{li}} L^2(K \times \mathbb{Z})$.

## Verification

```bash
lake build
lake exe runLinter --no-build
```
