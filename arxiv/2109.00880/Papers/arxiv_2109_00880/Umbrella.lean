module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, Chacko V M, "On a generalized
   Birnbaum Saunders Distribution", arXiv:2109.00880, https://arxiv.org/abs/2109.00880. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00880.Univariate
public import Papers.arxiv_2109_00880.Bivariate
public import Papers.arxiv_2109_00880.Multivariate

/-!
# On a Generalized Birnbaum–Saunders Distribution

Formalization under standard Lean axioms of the mathematical theory in:

* Beenu Thomas and Chacko V. M., *On a generalized Birnbaum Saunders Distribution*,
  `arXiv:2109.00880v1` (`arXiv:2109.00880`, submitted September 1, 2021),
  https://arxiv.org/abs/2109.00880.

## Scope and Mathematical Coverage

Every mathematical definition, theorem, probability density derivation, marginal integral,
reciprocal transformation law, and maximum likelihood equation in Sections 2–5 of
`arXiv:2109.00880v1` is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external pillars or conditional assumptions. The empirical aluminum
fatigue-life data fit and numerical Kolmogorov–Smirnov summary in Section 5.1 (Tables 1–2, lines
379–419) and narrative summary remarks in Sections 1 and 5.2 contain no formal theorems and are
documented in `Papers/arxiv_2109_00880/README.md`.

## Section-to-Module Mapping

* `Papers.arxiv_2109_00880.Univariate` (`Papers/arxiv_2109_00880/Univariate.lean`):
  Sections 2.1 and 3 (`main.tex` lines 110–126 and 171–256) — univariate $\nu$-Birnbaum–Saunders
  forward and inverse diffeomorphisms (`xiNu`, `nuBSTransform`, `nuBSInvTransform`), Borel
  probability measure (`nuBSMeasure`), cumulative distribution function (`cdf_nuBSMeasure_of_pos`,
  Equation `\label{1}`), probability density function (`nuBSPDFReal`, `nuBSMeasure_eq_withDensity`,
  Equation `\label{2}`), classical $\nu = 1/2$ Birnbaum–Saunders specialization (`bsMeasure`,
  `bsPDFReal`), strict unimodality on $(0, \infty)$ for $0 < \nu \le 1$ (`unimodal_nuBSPDFReal`,
  `existsUnique_mode_nuBSPDFReal`), moment transformation and finite real-order power moments
  (`nuBSMomentTransform`, `nuBSMomentTransform_quadratic_eq_zero`, `integrable_rpow_nuBSMeasure`,
  `integral_rpow_two_mul_nuBSMeasure`), reciprocal invariance (`map_inv_nuBSMeasure`,
  `HasLaw.inv_nuBSMeasure`, Theorem 1), and sample likelihood, log-likelihood, partial derivatives,
  and closed-form $\alpha$-maximizer (`nuBSLikelihood`, `nuBSLogLikelihood`, `nuBSMLEAlpha`,
  `hasDerivAt_nuBSLogLikelihood_alpha`, `hasDerivAt_nuBSLogLikelihood_beta`,
  `hasDerivAt_nuBSLogLikelihood_nu`, `nuBSLogLikelihood_lt_at_nuBSMLEAlpha`).
* `Papers.arxiv_2109_00880.Bivariate` (`Papers/arxiv_2109_00880/Bivariate.lean`):
  Sections 2.2 and 4 (`main.tex` lines 128–148 and 257–353) — standard bivariate normal law with
  correlation $\rho \in (-1, 1)$ (`bivCorrMatrix`, `bivStdNormalMeasure`, `bivStdNormalPDFReal`),
  bivariate $\nu$-Birnbaum–Saunders probability measure (`bivNuBSMeasure`), joint cumulative
  distribution function (`multivariateCdf_bivNuBSMeasure_of_pos`), joint probability density via
  the two-dimensional Jacobian determinant (`bivNuBSPDFReal`, `bivNuBSMeasure_eq_withDensity`),
  classical $\nu_1 = \nu_2 = 1/2$ specialization (`bvbsMeasure`, `bvbsPDFReal`), univariate
  marginals and marginal density integrals (`map_fst_bivNuBSMeasure`, `map_snd_bivNuBSMeasure`,
  `setIntegral_Ioi_snd_bivNuBSPDFReal`, Theorem 2), simultaneous and single-coordinate reciprocal
  laws (`map_inv_both_bivNuBSMeasure`, `map_inv_fst_bivNuBSMeasure`, `map_inv_snd_bivNuBSMeasure`,
  Theorem 3), and bivariate sample likelihood and log-likelihood (`bivNuBSLikelihood`,
  `bivNuBSLogLikelihood`, `log_bivNuBSLikelihood_eq`).
* `Papers.arxiv_2109_00880.Multivariate` (`Papers/arxiv_2109_00880/Multivariate.lean`):
  Sections 2.3 and 5 (`main.tex` lines 149–170 and 354–369, Definition 1) — positive-definite
  correlation matrices (`IsCorrelationMatrix`), coordinatewise $\nu$-Birnbaum–Saunders
  diffeomorphisms and Fréchet Jacobians on `EuclideanSpace ℝ (Fin m)` (`mvNuBSTransformVec`,
  `mvNuBSInvTransformVec`, `det_fderiv_mvNuBSTransformVec`), $m$-variate $\nu$-Birnbaum–Saunders
  and $p$-variate Birnbaum–Saunders probability measures (`mvGenNuBSMeasure`, `mvNuBSMeasure`,
  `mvBSMeasure`), joint cumulative distribution functions (`multivariateCdf_mvNuBSMeasure_of_pos`,
  `multivariateCdf_mvBSMeasure_of_pos`), joint Lebesgue probability densities
  (`mvNuBSMeasure_eq_withDensity`, `mvBSMeasure_eq_withDensity`, `mvBSPDFReal_of_pos_sqrt`),
  coordinate and subvector marginals (`map_eval_mvNuBSMeasure`, `map_comp_mvGenNuBSMeasure`),
  subset-reciprocal and full-reciprocal transformations (`map_subsetInv_mvNuBSMeasure`,
  `map_allInv_mvNuBSMeasure`), dimension-one compatibility (`map_fin_one_mvNuBSMeasure`), and a
  concrete $3$-dimensional correlated witness (`exampleCorrMatrix3_mvNuBS_witness`).

## Formalization Notes Summary

Nine statement and display discrepancies in `arXiv:2109.00880v1` (most notably the exponent
$\nu^{-1}$ vs. $\nu$ in Theorem 1, the correlation sign $+\rho$ vs. $-\rho$ under single-coordinate
inversion in Theorem 3 Parts 2–3, the signs and $(\nu - 1)$ factor in the $\beta$-score equation of
Section 3.3.1, and display/grouping typographical slips in Section 2.2, Equation `\label{2}`,
Section 3.1, and Section 4.0.1) are documented with repaired theorems and concrete counterexamples
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_00880

/-- Joint compatibility bridge between the equishape bivariate specialization (`bivNuBSMeasure` at
$\nu_1 = \nu_2 = \nu$) and the $2$-dimensional case of `mvNuBSMeasure` ($m = 2$). -/
theorem bivNuBSMeasure_eq_mvNuBSMeasure (α₁ β₁ α₂ β₂ ν ρ : ℝ) :
    bivNuBSMeasure α₁ β₁ ν α₂ β₂ ν ρ =
      mvNuBSMeasure 2 ![α₁, α₂] ![β₁, β₂] (bivCorrMatrix ρ) ν := by
  rw [bivNuBSMeasure_def, mvNuBSMeasure_def, mvGenNuBSMeasure_def, bivStdNormalMeasure_def]
  congr 1
  ext z i
  fin_cases i <;> simp [bivNuBSInvTransform_apply_zero, bivNuBSInvTransform_apply_one,
    mvNuBSInvTransformVec_apply]

end Papers.arxiv_2109_00880
