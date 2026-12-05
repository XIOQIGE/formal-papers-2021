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

public import Papers.arxiv_2105_03636.GaussianPerturbation.Correlation
public import Papers.arxiv_2105_03636.GaussianPerturbation.SmallAngle
public import Papers.arxiv_2105_03636.GaussianPerturbation.InclinationAndErrorBound

/-!
# Gaussian Orientation Perturbations and Spatial Correlation

Umbrella module re-exporting the stochastic orientation perturbation model, differential phase
geometry, spatial correlation matrix $\widetilde{\mathbf{A}}$, small-angle complex Gaussian
expectation approximation, deterministic inclination phase expansion, and $O(\sigma^3)$ error
bound for a UAV-mounted reconfigurable intelligent surface (RIS) in `arXiv:2105.03636v1` under
standard Lean axioms across three specialized leaf modules:

- `Papers.arxiv_2105_03636.GaussianPerturbation.Correlation`: direction-cosine differences
  (`eta1`, `eta2`, `eta3`), differential spatial frequency and phase (`tildeV`, `tildePhi`,
  `tildeA`, `tildePhi_eq_phase_diff`, `tildePhi_sub_eq`), three-axis independent zero-mean Gaussian
  perturbation law (`perturbationMeasure`, `iIndepFun_perturbationMeasure`,
  `hasLaw_coord_perturbationMeasure`), and exact spatial correlation matrix (`tildeAMatrix`,
  `isHermitian_tildeAMatrix`, `posSemidef_tildeAMatrix`, `posSemidef_conj_tildeAMatrix`,
  `expectation_norm_sq_dotProduct_tildeA`, `tildeAMatrix_zero_var`).
- `Papers.arxiv_2105_03636.GaussianPerturbation.SmallAngle`: second-order small-angle phase
  polynomial (`tildePhiSubSmallAngle`, `tildePhiSubSmallAngle_eq_sum_axes`,
  `cexp_tildePhiSubSmallAngle_eq_prod`), global cubic remainder estimate
  (`abs_tildePhi_sub_sub_tildePhiSubSmallAngle_le`, `norm_cexp_tildePhi_sub_cexp_smallAngle_le`),
  closed-form univariate and three-axis complex Gaussian expectations
  (`integral_gaussianReal_cexp_quadratic`, `tildeAMatrixSmallAngleExact`,
  `integral_cexp_tildePhiSubSmallAngle`), Hermitian/PSD properties, and Appendix A.1 comparisons
  (`tildeAMatrixPaperApprox`, `tildeAMatrixPaperLiteral`, `coeffByPaper`,
  `exists_tildeAMatrixSmallAngleExact_ne_paperApprox`,
  `exists_tildeAMatrixSmallAngleExact_ne_paperLiteral`, `exists_coeffBy_ne_coeffByPaper`).
- `Papers.arxiv_2105_03636.GaussianPerturbation.InclinationAndErrorBound`: azimuth-shifted
  direction-cosine differences (`eta1Inclined`, `eta2Inclined`), exact deterministic inclination
  phase expansion (`tildePhi_add_inclination_eq`, `integral_perturbationMeasure_shift`), physical
  counterexamples to the printed sign (`inclinedPhaseDiffPaper`,
  `exists_inclinedPhaseDiffPaper_ne_exact`,
  `exists_inclinedPhaseDiffPaper_ne_exact_nondegenerate`), third absolute Gaussian moment
  (`integral_abs_pow_three_gaussianReal`), and expectation-level $O(\sigma^3)$ error bound
  (`norm_tildeAMatrix_sub_smallAngleExact_le`).

## Source correspondence

Formalizes Section III (`main.tex` lines 205–208), Section IV.B (lines 411–435), Section V.A
(lines 527–547), and Appendix A.1 (lines 874–890 and 1009–1054, excluding the commented draft block
on lines 892–1007) of `arXiv:2105.03636v1`.

## Formalization Notes

1. **Appendix A.1, lines 1024 and 1052–1053 (`arXiv:2105.03636v1`)**:
   Lines 1052–1053 print squared quadratic coefficients $(a_{i,\ell}^{(x)})^2 \sigma_x^2$,
   $(a_{i,\ell}^{(y)})^2 \sigma_y^2$, and $(a_{i,\ell}^{(z)})^2 \sigma_z^2$ instead of the linear
   factors from line 1048, and line 1024 prints $b_{i,\ell}^{(y)} = \frac{2\pi}{\lambda}\eta_2
   \Delta x_{i,\ell}$ instead of $\frac{2\pi}{\lambda}\eta_3 \Delta x_{i,\ell}$
   (`exists_tildeAMatrixSmallAngleExact_ne_paperApprox`,
   `exists_tildeAMatrixSmallAngleExact_ne_paperLiteral`, `exists_coeffBy_ne_coeffByPaper`).
2. **Section V.A, lines 540–545 (`arXiv:2105.03636v1`)**:
   The displayed formula for $\tilde{\phi}_i - \tilde{\phi}_\ell$ under inclination prints a minus
   sign instead of a plus sign before $\frac{2\pi}{\lambda}[\cdots](x_i - x_\ell)$
   (`exists_inclinedPhaseDiffPaper_ne_exact`,
   `exists_inclinedPhaseDiffPaper_ne_exact_nondegenerate`).
-/
