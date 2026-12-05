# Formalization of *Fourier majorants that match norms* (`arXiv:2105.11642v1`)

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of John J. F. Fournier's paper *Fourier majorants that match norms* (`arXiv:2105.11642v1`).

## Formalization Notes

All 18 compiled statements (Theorems 2.1, 4.1, 4.2, A.1, Lemma A.2, and Remarks 2.2–2.5, 3.1–3.4, 4.3–4.6, A.3) in John J. F. Fournier, *Fourier majorants that match norms* (`arXiv:2105.11642v1`, `main.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one clarification in the definition of the Appendix A dual test set $R(c)$:

- **Support condition in $R(c)$ (Appendix A, Lemma A.2 & Theorem A.1)**: In the prose definition of $R(c)$ preceding Eq. (A.1), the requirement that $\widehat{w}$ vanish almost everywhere where $c = 0$ is left implicit, though the proof of Lemma A.2 relies on it in Eq. (A.2) (to deduce $\int_{\mathbb{R}^n} \widehat{w}|c| \le \int_{\mathbb{R}^n} \widehat{w}\widehat{F}$ for a partial majorant $F$ whose transform only dominates $|c|$ where $c \ne 0$) and in the final step asserting that every function in $R(c)$ has a transform whose distributional support is contained in the distributional support of $c$. In `Papers.arxiv_2105_11642.EuclideanDual`, `EuclideanDualSet` makes this intended condition explicit (`∀ᵐ ξ, (c : E → ℂ) ξ = 0 → d ξ = 0`), under which Lemma A.2 and Theorem A.1 hold as stated.
- **Minor prose slips in `main.tex`**: In Remark 3.2, "minimizes $\Phi_f(H)$" refers to minimizing $\|H\|_{2j}$; in the prose following Eq. (A.2), $h$ stands for the function $h'$ introduced immediately before it; in the support-localization step of Theorem A.1, $k_n$ and $k$ stand for their Fourier transforms $\widehat{k_n}$ and $\widehat{k}$; and in Remark A.3, "minimal majorant $G$" refers to the minimal majorant $F$. The Lean formalization uses the intended objects directly in each case.

## Source & Attribution

- **Title**: *Fourier majorants that match norms*
- **Author(s)**: John J. F. Fournier
- **Copyright**: Copyright © 2021 John J. F. Fournier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11642 (`arXiv:2105.11642v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, equations, lemmas, theorems, and remarks in the compiled LaTeX source (`main.tex`, Sections 1–4 and Appendix A) are formalized under standard Lean axioms:

1. **Lower & Upper Majorant Duality (Section 1)**:
   - Exported via `PaperLib.Analysis.Fourier.MajorantLower` (building on `PaperLib.Analysis.Fourier.Majorant`): `AddCircle.HasLowerMajorantProperty`, $L^2$ and $L^1$ lower majorant properties (`AddCircle.hasLowerMajorantProperty_two`, `AddCircle.hasLowerMajorantProperty_one`), $L^{2k}$ and $L^\infty$ upper majorants (`AddCircle.IsFourierMajorant.pow_of_memLp`, `AddCircle.IsFourierMajorant.eLpNorm_pow_two_mul_le`, `AddCircle.IsFourierMajorant.eLpNorm_top_le`), and $L^p$ symmetric partial-sum convergence and Parseval duality (`AddCircle.tendsto_eLpNorm_circlePartialSum_sub`, `AddCircle.tendsto_sum_fourierCoeff_mul_conj`, `AddCircle.norm_lim_sum_fourierCoeff_le`).
2. **Duality Conjugation & Positive-Definite $L^{2j}$ Cones (Sections 2–3)**:
   - `Papers.arxiv_2105_11642.DualConjugation`: conjugate exponents $p = 2j/(2j-1)$ and $p' = 2j$, linearized upper majorant inequality Eq. (2.2) (`tsum_norm_fourierCoeff_mul_re_le`), duality conjugation maps `dualConjugate` ($g = |f|^{1/(2j-1)}\mathrm{sgn}(f)$) and `primalPower` ($f = (g\overline{g})^{j-1}g$), norm identity `eLpNorm_primalPower`, positive-definite cones `posDefSet` ($PD^{2j}$), `posDefSuppSet` ($PD_f^{2j}$), `dualConstraintSet` ($PD^{2j}_{(g,f)}$), and functional `phiFunctional` ($\Phi_f$).
3. **Dual Maximizers on the Circle (Sections 2–3)**:
   - `Papers.arxiv_2105_11642.CircleMaximizer`: positivity of $\widehat{(G\overline{G})^{j-1}G}$ (`isFourierMajorant_primalPower_self`), existence and uniqueness of the dual maximizer (`existsUnique_dualMaximizer`), polynomial derivative Eq. (3.2) (`hasDerivAt_norm_add_smul_fourier`), over-majorization Eq. (3.3) (`over_majorize_maximizer`), and **Theorem 2.1 (`theorem_maximizer`)**.
   - `Papers.arxiv_2105_11642.CircleRemarks`:
     - **Remark 2.2**: `dualMaximizer_one_ae_eq_exactMajorantL2`.
     - **Remarks 2.3–2.4**: `dualMaximizer_eq_exactMajorantL2_of_eLpNorm_eq`, `IsSidonBjSet`, `eLpNorm_exactMajorantL2_eq_of_isSidonBjSet`.
     - **Remark 3.1**: `dualMaximizer_minimizes_norm`.
     - **Remark 3.2, Eq. (3.4)**: `normRatio_ge_one`, `minimalMajorant_characterization`.
     - **Remark 3.3 & Remark 2.5**: `exists_same_norm_majorant_add_of_normRatio_gt_one`.
     - **Remark 3.4**: `fourierCoeff_eq_zero_of_unconstrained_minimizer`.
4. **Convolution on $\mathbb{Z}$, Discrete Groups, and Trace Ideals (Section 4)**:
   - `Papers.arxiv_2105_11642.DiscreteConvolution`:
     - **Theorem 4.1**: `theorem_powers_of_g` and trigonometric-polynomial specialization `theorem_powers_of_g_trigPoly`.
     - **Theorem 4.2**: `theorem_light_int` on `AddMonoidAlgebra ℂ ℤ`.
     - **Remark 4.3**: `hasDerivAt_discreteGramPow_zero` and `hasDerivAt_groupGramPow_one`.
   - `Papers.arxiv_2105_11642.GroupConvolution`:
     - **Remarks 4.4–4.5**: `convolution_hoelder_int` and `convolution_hoelder_group`.
     - **Remark 4.6**: `schatten_trace_hoelder`.
   - `Papers.arxiv_2105_11642.GroupMajorant`:
     - **Remark 4.5**: `theorem_light_group` on `MonoidAlgebra ℂ Γ` for arbitrary discrete groups $\Gamma$.
5. **Majorization on Nondiscrete Duals $\mathbb{R}^n$ (Appendix A)**:
   - `Papers.arxiv_2105_11642.EuclideanDual`: nonnegative tempered distributions (`IsNonnegTemperedDist`), Euclidean majorants (`IsEuclideanMajorant`), partial majorants (`IsPartialMajorant`), dual test cone $R(c)$ (`EuclideanDualSet`), infimum $K_p(c)$ (`euclideanDualInf`), existence and uniqueness of norm minimizers in $\overline{R(c)}$ (`existsUnique_norm_minimizer_closure_euclideanDualSet`), distributional support inclusion (`dsupport_fourier_subset_of_mem_closure_euclideanDualSet`), and directional derivative of $L^{p'}$ norms (`hasDerivAt_lpNorm_rpow`).
   - `Papers.arxiv_2105_11642.EuclideanMajorant`:
     - **Lemma A.2**: `exists_isPartialMajorant_iff_pos` and `lemma_continuous_norm`.
     - Pointwise integer majorant power $G^j \overline{G}^{j-1}$ (`lpIntegerMajorantPowerLp`) and iterated sumset $j S + (j - 1)(-S)$ (`iterateSumSet`).
   - `Papers.arxiv_2105_11642.EuclideanConvolution`: Euclidean iterated convolutions (`complexConvPow`, `realConvPow`), $L^{2j}$ upper majorant bound (`eLpNorm_fourierInv_le_of_norm_le`), dual infimum lower bound $1/\|f\|_p \le K_p(\widehat{f})$ (`one_div_norm_le_euclideanDualInf`), and $L^p$ continuity of $G \mapsto G^j \overline{G}^{j-1}$ (`tendsto_lpIntegerMajorantPowerLp`).
   - `Papers.arxiv_2105_11642.EuclideanFullMajorant`:
     - **Theorem A.1**: `theorem_euclidean_majorant`.
     - **Remark A.3**: `exists_same_norm_euclidean_majorant`.

## Formalization Conventions

- **Circle parameterization (`Sections 1–4`)**: Functions on the circle are formalized on `AddCircle T` with `[Fact (0 < T)]` and normalized Haar probability measure `haarAddCircle` (specializing to $[-\pi, \pi)$ at `T = 2 * Real.pi` and $[0, 1)$ at `T = 1`).
- **Discrete group algebras (`Section 4`)**: Finitely supported sequences on $\mathbb{Z}$ and on an arbitrary discrete group $\Gamma$ are formalized in `AddMonoidAlgebra ℂ ℤ` and `MonoidAlgebra ℂ Γ`, respectively.
- **Euclidean $L^p$ and tempered distributions (`Appendix A`)**: Functions on $\mathbb{R}^n$ are formalized on any finite-dimensional real inner product space $E$ with Lebesgue measure `volume`, using `MeasureTheory.Lp`, `SchwartzMap`, and `Distribution.TemperedDistribution` (`𝓢'(E, ℂ)`).

## Module Map

- `Papers/arxiv_2105_11642.lean` — Top-level export aggregating all ten modules.
- `Papers/arxiv_2105_11642/DualConjugation.lean` — Conjugate exponents, linearized bound, duality maps, and $PD^{2j}$ cones.
- `Papers/arxiv_2105_11642/CircleMaximizer.lean` — Dual maximizer theorem (`Theorem 2.1`) and variational proof (`Section 3`).
- `Papers/arxiv_2105_11642/CircleRemarks.lean` — Structural remarks on exact majorants, Sidon $B_j$ sets, norm ratio, and supports (`Remarks 2.2–2.5, 3.1–3.4`).
- `Papers/arxiv_2105_11642/DiscreteConvolution.lean` — Reformulation for $L^{2j}$ powers, integer convolution, and derivative counterparts (`Theorems 4.1–4.2, Remark 4.3`).
- `Papers/arxiv_2105_11642/GroupConvolution.lean` — Noncommutative convolution Hölder inequalities and Schatten $C_{2j}$ trace Hölder inequality (`Remarks 4.4–4.6`).
- `Papers/arxiv_2105_11642/GroupMajorant.lean` — Discrete group majorant theorem for arbitrary groups (`Remark 4.5`).
- `Papers/arxiv_2105_11642/EuclideanDual.lean` — Euclidean dual test cones $R(c)$, $K_p(c)$, and variational tools (`Appendix A`).
- `Papers/arxiv_2105_11642/EuclideanMajorant.lean` — Partial Euclidean majorants matching norms (`Lemma A.2`), integer majorant power, and iterated sumsets.
- `Papers/arxiv_2105_11642/EuclideanConvolution.lean` — Euclidean iterated convolutions, $L^{2j}$ upper majorant bound, dual infimum lower bound, and $L^p$ continuity (`Appendix A`).
- `Papers/arxiv_2105_11642/EuclideanFullMajorant.lean` — Full Euclidean majorants matching norms and support localization (`Theorem A.1, Remark A.3`).
