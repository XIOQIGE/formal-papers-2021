module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgui Gning, Aladji Babacar Niang, Modou
   Ngom, Gane Samb Lo, "Moments estimators and omnibus chi-square tests for some usual
   probability laws", arXiv:2112.04589 (v1), https://arxiv.org/abs/2112.04589. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04589.FepAndOmnibus
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
public import TauCeti.Probability.Distributions.FisherSnedecor.Moments

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Section 2.4 & Section 4.4: Fisher Law Moment Estimators, Omnibus Test, and Errata Counterexample

This module formalizes Section 2.4 (Theorem 4, lines 462–531) and its
proof in Section 4.4 (lines 1006–1138) from Gning, Niang, Ngom, and Lo (`arXiv:2112.04589v1`) on
the canonical Fisher–Snedecor distribution carrier
`TauCeti.Probability.fisherSnedecorMeasure a b`:

1. **Density, Moments, and Variance (lines 466–481)**: `fisherSnedecorPDFReal_eq_div_add_rpow`,
   `moment_one_fisherSnedecorMeasure`, `moment_two_fisherSnedecorMeasure`,
   `variance_fisherSnedecorMeasure`, `memLp_id_fisherSnedecorMeasure`,
   `memLp_h2_fisherSnedecorMeasure`, and the sharp `8 < b` `L²` boundary
   (`not_memLp_h2_fisherSnedecorMeasure_of_le_eight`, `not_memLp_fisherH_of_four_lt_le_eight`).
2. **Moment Equations and Estimators (lines 483–487 & 1010–1048)**: `fisher_b_eq_of_moments`,
   `fisher_a_eq_of_moments`, `fisher_a_substitution_eq`, `fisherEstA`, and `fisherEstB`.
3. **Section 4.4 Intermediate Quantities, Influence Functions, and FEP Linearizations
   (lines 1008–1138)**: `fisherAlpha`, `fisherBeta`, `fisherL1`, `fisherL2`, `fisherL3`, `fisherH`,
   `fisherL`, and in-probability FEP linearizations of eqs. (4.11)–(4.16) and
   $(\hat{a}_n, \hat{b}_n)$.
4. **Asymptotic Covariance Matrix and Theorem 4 (`\label{asympt_Fisher_01}`, lines 493–531)**:
   `fisherCovMatrix`, `posDef_fisherCovMatrix`, `tendstoInDistribution_fisherEst`,
   `fisherOmnibusChiSq`, and `tendstoInDistribution_fisherOmnibusChiSq`.
5. **Source Discrepancy Counterexamples (`README.md#formalization-notes`) and Active Non-Vacuity
   Witness**:
   `fisherPaperPDF`, `fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen`,
   `fisher_a_substitution_paper_ne_two_ten`, `fisherPaperBeta`, `fisherPaperH`,
   `moments_fisherSnedecorMeasure_two_ten`, `variance_fisherPaperH_ne_fisherH_two_ten`,
   `posDef_fisherPaperCovMatrix_two_ten`,
   `not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten`, and
   `exists_fisherEst_witness_and_counterexample`.

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §2.4 (lines 462–487): `fisherSnedecorPDFReal_eq_div_add_rpow`,
  `moment_one_fisherSnedecorMeasure`, `moment_two_fisherSnedecorMeasure`,
  `variance_fisherSnedecorMeasure`, `fisher_b_eq_of_moments`, `fisher_a_eq_of_moments`,
  `fisherEstA`, `fisherEstB`.
- §2.4 Theorem 4 (`\label{asympt_Fisher_01}`, lines 493–531):
  `fisherCovMatrix`, `posDef_fisherCovMatrix`, `tendstoInDistribution_fisherEst`,
  `fisherOmnibusChiSq`, `tendstoInDistribution_fisherOmnibusChiSq`.
- §4.4 (lines 1006–1138): `fisher_a_substitution_eq`, `fisherAlpha`, `fisherBeta`, `fisherL1`,
  `fisherL2`, `fisherL3`, `fisherH`, `fisherL`, `tendsto_fep_linearization_fisherL1`,
  `tendsto_fep_linearization_fisherL2`, `tendsto_fep_linearization_fisherDenom`,
  `tendsto_fep_linearization_fisherEstA`, `tendsto_fep_linearization_fisherEstB`.
- Threshold sharpness and source-discrepancy counterexamples:
  `not_memLp_h2_fisherSnedecorMeasure_of_le_eight`, `not_memLp_fisherH_of_four_lt_le_eight`,
  `fisherPaperPDF`, `fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen`,
  `fisher_a_substitution_paper_ne_two_ten`, `fisherPaperBeta`, `fisherPaperH`,
  `variance_fisherPaperH_ne_fisherH_two_ten`,
  `not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten`.

## Formalization Notes

- Line 464 describes $Z_1 \sim \gamma(a, 1/2)/a$ and $Z_2 \sim \gamma(b, 1/2)/b$ instead of
  $\gamma(a/2, 1/2)/a$ and $\gamma(b/2, 1/2)/b$.
- Line 467 prints the PDF numerator factor as $a^{1/2} b^{1/2}$ instead of $a^{a/2} b^{b/2}$
  (`fisherPaperPDF`); refuted at `(a, b, x) = (4, 16, 1)` in
  `fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen`.
- Lines 480 and 493 omit the fourth-moment hypothesis $b > 8$ needed for
  $h_2 \in L^2(\mathcal{F}(a, b))$; `Fisher.lean` proves Theorem 4 for $b > 8$ and sharpness at
  $b \le 8$.
- Line 1026 prints $-2 b^4$ in the denominator of the $\hat{a}_n$ substitution instead of
  $-2 b^2$; refuted at `(2, 10)` in `fisher_a_substitution_paper_ne_two_ten` (lines 1046–1047
  cancel correctly).
- Line 1082 omits $n^{-1/2}$ before $\mathbb{G}_n(h_1)$, line 1095 writes
  $\eqref{fisher_04}/\eqref{fisher_06}$ for difference, and lines 1110–1111 write
  $o_{\mathbb{a}}(n^{-1/2})$ and place $\mathbb{G}_n(H)$ inside the denominator.
- Lines 508, 514, and 1069–1137 propagate four algebraic sign and factor typos into
  `fisherPaperBeta` and `fisherPaperH`, refuted at `(2, 10)` in
  `not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### 1. Section 2.4: Fisher–Snedecor Density, Moments, and Variance (lines 466–481) -/

section MomentsAndVariance

/-- Fisher–Snedecor density on $x > 0$ with denominator $(b + a x)^{(a + b) / 2}$ (line 467). -/
theorem fisherSnedecorPDFReal_eq_div_add_rpow {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    fisherSnedecorPDFReal a b x =
      a ^ (a / 2) * b ^ (b / 2) * Real.Gamma ((a + b) / 2) * x ^ (a / 2 - 1) /
        (Real.Gamma (a / 2) * Real.Gamma (b / 2) * (b + a * x) ^ ((a + b) / 2)) := by
  rw [fisherSnedecorPDFReal_of_pos ha hb hx]
  have h1 : 0 < 1 + a * x / b := by positivity
  have hdiv : (a / b) ^ (a / 2) = a ^ (a / 2) / b ^ (a / 2) := Real.div_rpow ha.le hb.le _
  have hba : b + a * x = b * (1 + a * x / b) := by field_simp [hb.ne']
  have hpow : (b + a * x) ^ ((a + b) / 2) =
      b ^ (a / 2) * b ^ (b / 2) * (1 + a * x / b) ^ ((a + b) / 2) := by
    rw [hba, Real.mul_rpow hb.le h1.le, add_div, Real.rpow_add hb]
  have hneg : (1 + a * x / b) ^ (-((a + b) / 2)) = ((1 + a * x / b) ^ ((a + b) / 2))⁻¹ :=
    Real.rpow_neg h1.le _
  have hb_a : b ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hb_b : b ^ (b / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have h1_p : (1 + a * x / b) ^ ((a + b) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  have hΓa : Real.Gamma (a / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓb : Real.Gamma (b / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hdiv, hpow, hneg]; field_simp [hb_a, hb_b, h1_p, hΓa, hΓb]

/-- First raw moment $\mu = \mathbb{E}[X] = \frac{b}{b - 2}$ of $\mathcal{F}(a, b)$ (line 474). -/
@[simp, grind =] theorem moment_one_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    moment id 1 (fisherSnedecorMeasure a b) = b / (b - 2) := by
  simpa only [moment_def, Pi.pow_apply, id_eq, pow_one] using
    integral_id_fisherSnedecorMeasure ha hb

/-- Second raw moment $m_2 = \frac{b^2(a + 2)}{a(b - 2)(b - 4)}$ of $\mathcal{F}(a, b)$. -/
@[simp, grind =] theorem moment_two_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    moment id 2 (fisherSnedecorMeasure a b) = b ^ 2 * (a + 2) / (a * (b - 2) * (b - 4)) := by
  simpa only [moment_def, Pi.pow_apply, id_eq] using integral_sq_fisherSnedecorMeasure ha hb

/-- Variance $\sigma^2 = \frac{2 b^2(a + b - 2)}{a(b - 2)^2(b - 4)}$ of $\mathcal{F}(a, b)$. -/
theorem variance_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    Var[id; fisherSnedecorMeasure a b] =
      2 * b ^ 2 * (a + b - 2) / (a * (b - 2) ^ 2 * (b - 4)) :=
  variance_id_fisherSnedecorMeasure ha hb

theorem variance_fisherSnedecorMeasure_pos {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    0 < Var[id; fisherSnedecorMeasure a b] := by
  rw [variance_fisherSnedecorMeasure ha hb]
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b - 2 := by linarith
  have hb4 : 0 < b - 4 := by linarith
  have hab2 : 0 < a + b - 2 := by linarith
  positivity

/-- For $a > 0$ and $b > 4$, `id` ($h_1$) belongs to $L^2(\mathcal{F}(a, b))$. -/
theorem memLp_id_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    MemLp id 2 (fisherSnedecorMeasure a b) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    ((integrable_pow_fisherSnedecorMeasure_iff ha (by linarith) 2).mpr (by norm_num; linarith))

theorem memLp_h1_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    MemLp h1 2 (fisherSnedecorMeasure a b) := by
  rw [funext h1_apply]; exact memLp_id_fisherSnedecorMeasure ha hb

/-- For $a > 0$ and $b > 8$, $h_2(x) = x^2$ belongs to $L^2(\mathcal{F}(a, b))$. -/
theorem memLp_h2_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    MemLp h2 2 (fisherSnedecorMeasure a b) := by
  have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  have heq : (fun x : ℝ ↦ h2 x ^ 2) = fun x : ℝ ↦ x ^ 4 := by ext x; simp only [h2_apply]; ring
  rw [heq]
  exact (integrable_pow_fisherSnedecorMeasure_iff ha (by linarith) 4).mpr (by norm_num; linarith)

end MomentsAndVariance

/-! ### 2. Section 2.4 & Section 4.4: Parameter Recovery and Moment Estimators -/

section Estimators
variable {Ω : Type*}
theorem moment_one_fisherSnedecorMeasure_sub_one {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    moment id 1 (fisherSnedecorMeasure a b) - 1 = 2 / (b - 2) := by
  rw [moment_one_fisherSnedecorMeasure ha hb]
  have hb2 : b - 2 ≠ 0 := by linarith
  field_simp [hb2]; ring
theorem moment_one_fisherSnedecorMeasure_gt_one {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    1 < moment id 1 (fisherSnedecorMeasure a b) := by
  rw [← sub_pos, moment_one_fisherSnedecorMeasure_sub_one ha hb]
  exact div_pos two_pos (by linarith)
theorem two_sub_moment_one_fisherSnedecorMeasure {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    2 - moment id 1 (fisherSnedecorMeasure a b) = (b - 4) / (b - 2) := by
  rw [moment_one_fisherSnedecorMeasure ha hb]
  have hb2 : b - 2 ≠ 0 := by linarith
  field_simp [hb2]; ring
theorem moment_one_fisherSnedecorMeasure_lt_two {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    moment id 1 (fisherSnedecorMeasure a b) < 2 := by
  rw [← sub_pos, two_sub_moment_one_fisherSnedecorMeasure ha (by linarith)]
  exact div_pos (by linarith) (by linarith)
/-- Exact recovery of denominator degrees of freedom $b = \frac{2 \mu}{\mu - 1}$ (line 1013). -/
theorem fisher_b_eq_of_moments {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    2 * moment id 1 (fisherSnedecorMeasure a b) /
      (moment id 1 (fisherSnedecorMeasure a b) - 1) = b := by
  rw [moment_one_fisherSnedecorMeasure_sub_one ha hb, moment_one_fisherSnedecorMeasure ha hb]
  have hb2 : b - 2 ≠ 0 := by linarith
  field_simp [hb2]
/-- Section 4.4 substitution for $b - 2$ when $b = \frac{2 \bar{x}}{\bar{x} - 1}$ (line 1039). -/
theorem fisher_b_sub_two_eq {xBar : ℝ} (hx : xBar ≠ 1) :
    2 * xBar / (xBar - 1) - 2 = 2 / (xBar - 1) := by
  have hx1 : xBar - 1 ≠ 0 := sub_ne_zero.mpr hx; field_simp [hx1]; ring
/-- Section 4.4 substitution for $b - 4$ when $b = \frac{2 \bar{x}}{\bar{x} - 1}$ (line 1040). -/
theorem fisher_b_sub_four_eq {xBar : ℝ} (hx : xBar ≠ 1) :
    2 * xBar / (xBar - 1) - 4 = (-2 * xBar + 4) / (xBar - 1) := by
  have hx1 : xBar - 1 ≠ 0 := sub_ne_zero.mpr hx; field_simp [hx1]; ring
/-- Section 4.4 algebraic substitution deriving $\hat{a}_n$ (lines 1025–1048). -/
theorem fisher_a_substitution_eq {xBar sSq : ℝ} (hx : xBar ≠ 1) :
    let b := 2 * xBar / (xBar - 1)
    2 * b ^ 2 * (b - 2) / (sSq * (b - 2) ^ 2 * (b - 4) - 2 * b ^ 2) =
      16 * xBar ^ 2 / (8 * sSq * (2 - xBar) - 8 * xBar ^ 2 * (xBar - 1)) ∧
    16 * xBar ^ 2 / (8 * sSq * (2 - xBar) - 8 * xBar ^ 2 * (xBar - 1)) =
      2 * xBar ^ 2 / (sSq * (2 - xBar) - xBar ^ 2 * (xBar - 1)) := by
  have hx1 : xBar - 1 ≠ 0 := sub_ne_zero.mpr hx
  dsimp only; rw [fisher_b_sub_two_eq hx, fisher_b_sub_four_eq hx]
  have hnum : 2 * (2 * xBar / (xBar - 1)) ^ 2 * (2 / (xBar - 1)) =
      (16 * xBar ^ 2) / (xBar - 1) ^ 3 := by field_simp [hx1]; ring
  have hden : sSq * (2 / (xBar - 1)) ^ 2 * ((-2 * xBar + 4) / (xBar - 1)) -
      2 * (2 * xBar / (xBar - 1)) ^ 2 =
      (8 * sSq * (2 - xBar) - 8 * xBar ^ 2 * (xBar - 1)) / (xBar - 1) ^ 3 := by
    field_simp [hx1]; ring
  refine ⟨by rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 3 hx1)], ?_⟩
  have h8num : 16 * xBar ^ 2 = 8 * (2 * xBar ^ 2) := by ring
  have h8den : 8 * sSq * (2 - xBar) - 8 * xBar ^ 2 * (xBar - 1) =
      8 * (sSq * (2 - xBar) - xBar ^ 2 * (xBar - 1)) := by ring
  rw [h8num, h8den, mul_div_mul_left _ _ (by norm_num)]
/-- Plug-in moment estimator $\hat{a}_n$ for $a$ (line 486; line 1047). -/
def fisherEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * (sampleMean X n ω) ^ 2 /
    (sampleVariance X n ω * (2 - sampleMean X n ω) -
      (sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1))

theorem fisherEstA_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherEstA X n ω = 2 * (sampleMean X n ω) ^ 2 /
      (sampleVariance X n ω * (2 - sampleMean X n ω) -
        (sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1)) := by rfl

@[simp, grind =] theorem fisherEstA_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherEstA X n ω = 2 * (sampleMean X n ω) ^ 2 /
      (sampleVariance X n ω * (2 - sampleMean X n ω) -
        (sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1)) := by rfl

/-- Plug-in estimator $\hat{b}_n = \frac{2 \overline{X}_n}{\overline{X}_n - 1}$ (line 486). -/
def fisherEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * sampleMean X n ω / (sampleMean X n ω - 1)

theorem fisherEstB_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherEstB X n ω = 2 * sampleMean X n ω / (sampleMean X n ω - 1) := by rfl

@[simp, grind =] theorem fisherEstB_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherEstB X n ω = 2 * sampleMean X n ω / (sampleMean X n ω - 1) := by rfl

end Estimators

/-! ### 3. Section 4.4: Intermediate Quantities ($\alpha, \beta, L_1, L_2, L_3$), Influence
Functions ($H, L$), and FEP Linearizations (lines 1008–1138) -/

section FepLinearizations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Asymptotic denominator limit $\alpha = (2 - \mu)\sigma^2 - \mu^2(\mu - 1)$ (line 1123). -/
def fisherAlpha (a b : ℝ) : ℝ :=
  (2 - moment id 1 (fisherSnedecorMeasure a b)) * Var[id; fisherSnedecorMeasure a b] -
    (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
      (moment id 1 (fisherSnedecorMeasure a b) - 1)

theorem fisherAlpha_def (a b : ℝ) :
    fisherAlpha a b =
      (2 - moment id 1 (fisherSnedecorMeasure a b)) * Var[id; fisherSnedecorMeasure a b] -
        (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
          (moment id 1 (fisherSnedecorMeasure a b) - 1) := by rfl

/-- Closed-form simplification $\alpha = \frac{2 b^2}{a(b - 2)^2}$ for $a > 0, b > 4$. -/
theorem fisherAlpha_eq {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    fisherAlpha a b = 2 * b ^ 2 / (a * (b - 2) ^ 2) := by
  have hb2 : 2 < b := by linarith
  rw [fisherAlpha_def, two_sub_moment_one_fisherSnedecorMeasure ha hb2,
    moment_one_fisherSnedecorMeasure_sub_one ha hb2,
    moment_one_fisherSnedecorMeasure ha hb2, variance_fisherSnedecorMeasure ha hb]
  have hb2_ne : b - 2 ≠ 0 := by linarith
  have hb4_ne : b - 4 ≠ 0 := by linarith
  field_simp [ha.ne', hb2_ne, hb4_ne]; ring

theorem fisherAlpha_pos {a b : ℝ} (ha : 0 < a) (hb : 4 < b) : 0 < fisherAlpha a b := by
  rw [fisherAlpha_eq ha hb]
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b - 2 := by linarith
  positivity

/-- Exact recovery $a = \frac{2 \mu^2}{\alpha}$ from $\mu$ and $\sigma^2$ (lines 1047, 1111). -/
theorem fisher_a_eq_of_moments {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 / fisherAlpha a b = a := by
  rw [moment_one_fisherSnedecorMeasure ha (by linarith), fisherAlpha_eq ha hb]
  have hb0 : b ≠ 0 := by linarith
  have hb2 : b - 2 ≠ 0 := by linarith
  field_simp [ha.ne', hb0, hb2]

/-- Repaired $h_1$-coefficient $\beta = -\sigma^2 - 2\mu(2 - \mu) - \mu(3\mu - 2)$ (line 1124). -/
def fisherBeta (a b : ℝ) : ℝ :=
  -Var[id; fisherSnedecorMeasure a b] -
    2 * moment id 1 (fisherSnedecorMeasure a b) *
      (2 - moment id 1 (fisherSnedecorMeasure a b)) -
    moment id 1 (fisherSnedecorMeasure a b) *
      (3 * moment id 1 (fisherSnedecorMeasure a b) - 2)

theorem fisherBeta_def (a b : ℝ) :
    fisherBeta a b = -Var[id; fisherSnedecorMeasure a b] -
      2 * moment id 1 (fisherSnedecorMeasure a b) *
        (2 - moment id 1 (fisherSnedecorMeasure a b)) -
      moment id 1 (fisherSnedecorMeasure a b) *
        (3 * moment id 1 (fisherSnedecorMeasure a b) - 2) := by rfl

/-- Influence function $L_1(x) = -\sigma^2 h_1(x) + (2 - \mu)(h_2(x) - 2\mu h_1(x))$ (line 1069). -/
def fisherL1 (a b x : ℝ) : ℝ :=
  -Var[id; fisherSnedecorMeasure a b] * h1 x +
    (2 - moment id 1 (fisherSnedecorMeasure a b)) *
      (h2 x - 2 * moment id 1 (fisherSnedecorMeasure a b) * h1 x)

theorem fisherL1_def (a b x : ℝ) :
    fisherL1 a b x = -Var[id; fisherSnedecorMeasure a b] * h1 x +
      (2 - moment id 1 (fisherSnedecorMeasure a b)) *
        (h2 x - 2 * moment id 1 (fisherSnedecorMeasure a b) * h1 x) := by rfl

@[simp, grind =] theorem fisherL1_apply (a b x : ℝ) :
    fisherL1 a b x = -Var[id; fisherSnedecorMeasure a b] * h1 x +
      (2 - moment id 1 (fisherSnedecorMeasure a b)) *
        (h2 x - 2 * moment id 1 (fisherSnedecorMeasure a b) * h1 x) := by rfl

/-- Influence function $L_2(x) = \mu(3\mu - 2) h_1(x)$ for $\overline{X}_n^2(\overline{X}_n - 1)$
(eq. (4.16) `\label{fisher_06}`, line 1092). -/
def fisherL2 (a b x : ℝ) : ℝ :=
  moment id 1 (fisherSnedecorMeasure a b) *
    (3 * moment id 1 (fisherSnedecorMeasure a b) - 2) * h1 x

theorem fisherL2_def (a b x : ℝ) :
    fisherL2 a b x = moment id 1 (fisherSnedecorMeasure a b) *
      (3 * moment id 1 (fisherSnedecorMeasure a b) - 2) * h1 x := by rfl

@[simp, grind =] theorem fisherL2_apply (a b x : ℝ) :
    fisherL2 a b x = moment id 1 (fisherSnedecorMeasure a b) *
      (3 * moment id 1 (fisherSnedecorMeasure a b) - 2) * h1 x := by rfl

theorem fisherL2_eq_expand (a b x : ℝ) :
    fisherL2 a b x = (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 * h1 x +
      (moment id 1 (fisherSnedecorMeasure a b) - 1) *
        (2 * moment id 1 (fisherSnedecorMeasure a b) * h1 x) := by rw [fisherL2_def]; ring

/-- Denominator influence function $L_3(x) = \beta h_1(x) + (2 - \mu) h_2(x)$
(lines 1098, 1104, 1130). -/
def fisherL3 (a b x : ℝ) : ℝ :=
  fisherBeta a b * h1 x + (2 - moment id 1 (fisherSnedecorMeasure a b)) * h2 x

theorem fisherL3_def (a b x : ℝ) :
    fisherL3 a b x =
      fisherBeta a b * h1 x + (2 - moment id 1 (fisherSnedecorMeasure a b)) * h2 x := by rfl

@[simp, grind =] theorem fisherL3_apply (a b x : ℝ) :
    fisherL3 a b x =
      fisherBeta a b * h1 x + (2 - moment id 1 (fisherSnedecorMeasure a b)) * h2 x := by rfl

theorem fisherL3_eq_sub (a b x : ℝ) : fisherL3 a b x = fisherL1 a b x - fisherL2 a b x := by
  rw [fisherL3_def, fisherL1_def, fisherL2_def, fisherBeta_def]; ring

/-- Repaired first-parameter influence function
$H(x) = \frac{4\mu}{\alpha} h_1(x) - \frac{2\mu^2}{\alpha^2} L_3(x)$ for $\hat{a}_n$
(repaired from lines 1110 and 1117). -/
def fisherH (a b x : ℝ) : ℝ :=
  (4 * moment id 1 (fisherSnedecorMeasure a b) / fisherAlpha a b) * h1 x -
    (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 / (fisherAlpha a b) ^ 2) * fisherL3 a b x

theorem fisherH_def (a b x : ℝ) :
    fisherH a b x = (4 * moment id 1 (fisherSnedecorMeasure a b) / fisherAlpha a b) * h1 x -
      (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 / (fisherAlpha a b) ^ 2) *
        fisherL3 a b x := by rfl

@[simp, grind =] theorem fisherH_apply (a b x : ℝ) :
    fisherH a b x = (4 * moment id 1 (fisherSnedecorMeasure a b) / fisherAlpha a b) * h1 x -
      (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 / (fisherAlpha a b) ^ 2) *
        fisherL3 a b x := by rfl

/-- Expanded monomial representation of `fisherH` in $h_1$ and $h_2$. -/
theorem fisherH_eq_linearComb (a b x : ℝ) :
    fisherH a b x =
      ((4 * moment id 1 (fisherSnedecorMeasure a b) * fisherAlpha a b -
          2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 * fisherBeta a b) /
        (fisherAlpha a b) ^ 2) * h1 x -
        (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) / (fisherAlpha a b) ^ 2) * h2 x := by
  by_cases hα : fisherAlpha a b = 0
  · simp [hα]
  · rw [fisherH_def, fisherL3_def]; field_simp [hα]; ring

/-- Second-parameter influence function $L(x) = -\frac{2}{(\mu - 1)^2} h_1(x)$ for $\hat{b}_n$
(Theorem 4, line 521; Section 4.4, line 1020). -/
def fisherL (a b x : ℝ) : ℝ := -(2 / (moment id 1 (fisherSnedecorMeasure a b) - 1) ^ 2) * h1 x

theorem fisherL_def (a b x : ℝ) :
    fisherL a b x = -(2 / (moment id 1 (fisherSnedecorMeasure a b) - 1) ^ 2) * h1 x := by rfl

@[simp, grind =] theorem fisherL_apply (a b x : ℝ) :
    fisherL a b x = -(2 / (moment id 1 (fisherSnedecorMeasure a b) - 1) ^ 2) * h1 x := by rfl

/-- Section 4.4 quotient-rule decomposition
$L = \frac{2 h_1}{\mu - 1} - \frac{2 \mu}{(\mu - 1)^2} h_1$ (line 1019). -/
theorem fisherL_eq_sub {a b : ℝ} (ha : 0 < a) (hb : 2 < b) (x : ℝ) :
    fisherL a b x = 2 * h1 x / (moment id 1 (fisherSnedecorMeasure a b) - 1) -
      (2 * moment id 1 (fisherSnedecorMeasure a b) /
        (moment id 1 (fisherSnedecorMeasure a b) - 1) ^ 2) * h1 x := by
  have hμ1 : moment id 1 (fisherSnedecorMeasure a b) - 1 ≠ 0 :=
    sub_ne_zero.mpr (moment_one_fisherSnedecorMeasure_gt_one ha hb).ne'
  rw [fisherL_def]; field_simp [hμ1]; ring

theorem measurable_fisherH (a b : ℝ) : Measurable (fisherH a b) := by
  have : fisherH a b = fun x ↦
      (4 * moment id 1 (fisherSnedecorMeasure a b) / fisherAlpha a b) * x -
        (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 / (fisherAlpha a b) ^ 2) *
          (fisherBeta a b * x + (2 - moment id 1 (fisherSnedecorMeasure a b)) * x ^ 2) := by
    ext x; simp
  rw [this]; fun_prop

theorem measurable_fisherL (a b : ℝ) : Measurable (fisherL a b) := by
  have : fisherL a b = fun x ↦ -(2 / (moment id 1 (fisherSnedecorMeasure a b) - 1) ^ 2) * x := by
    ext x; simp
  rw [this]; fun_prop

theorem memLp_fisherH {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    MemLp (fisherH a b) 2 (fisherSnedecorMeasure a b) := by
  rw [funext (fisherH_eq_linearComb a b)]
  exact ((memLp_h1_fisherSnedecorMeasure ha (by linarith)).const_mul _).sub
    ((memLp_h2_fisherSnedecorMeasure ha hb).const_mul _)

theorem memLp_fisherL {a b : ℝ} (ha : 0 < a) (hb : 4 < b) :
    MemLp (fisherL a b) 2 (fisherSnedecorMeasure a b) := by
  rw [funext (fisherL_def a b)]
  exact (memLp_h1_fisherSnedecorMeasure ha hb).const_mul _

/-- Sharpness of the moment condition $b > 8$: for $a > 0$ and $0 < b \le 8$, $h_2(x) = x^2$
does **not** belong to $L^2(\mathcal{F}(a, b))$ (since $\mathbb{E}[X^4] = \infty$). -/
theorem not_memLp_h2_fisherSnedecorMeasure_of_le_eight {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb8 : b ≤ 8) : ¬ MemLp h2 2 (fisherSnedecorMeasure a b) := by
  intro hLp
  have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
  have hsq := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hLp
  have heq : (fun x : ℝ ↦ h2 x ^ 2) = fun x : ℝ ↦ x ^ 4 := by ext x; simp only [h2_apply]; ring
  rw [heq] at hsq
  have hcond := (integrable_pow_fisherSnedecorMeasure_iff ha hb0 4).mp hsq
  norm_num at hcond
  linarith

/-- Sharpness of Theorem 4's $b > 8$ threshold: for $a > 0$ and $4 < b \le 8$, `fisherH a b`
is **not** in $L^2(\mathcal{F}(a, b))$ because its $h_2$-coefficient is nonzero. -/
theorem not_memLp_fisherH_of_four_lt_le_eight {a b : ℝ} (ha : 0 < a) (hb4 : 4 < b)
    (hb8 : b ≤ 8) : ¬ MemLp (fisherH a b) 2 (fisherSnedecorMeasure a b) := by
  intro hH
  let ν := fisherSnedecorMeasure a b
  let μ := moment id 1 ν
  let α := fisherAlpha a b
  let β := fisherBeta a b
  let c₁ : ℝ := (4 * μ * α - 2 * μ ^ 2 * β) / α ^ 2
  let c₂ : ℝ := 2 * μ ^ 2 * (2 - μ) / α ^ 2
  have hμ_gt : 1 < μ := moment_one_fisherSnedecorMeasure_gt_one ha (by linarith)
  have hμ_lt : μ < 2 := moment_one_fisherSnedecorMeasure_lt_two ha hb4
  have hα_pos : 0 < α := fisherAlpha_pos ha hb4
  have hc₂_pos : 0 < c₂ := by
    have hμ0 : 0 < μ := by linarith
    have h2μ : 0 < 2 - μ := by linarith
    exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hμ0)) h2μ) (sq_pos_of_pos hα_pos)
  have hcomb : MemLp (fun x : ℝ ↦ c₂⁻¹ * (c₁ * h1 x - fisherH a b x)) 2 ν :=
    (((memLp_h1_fisherSnedecorMeasure ha hb4).const_mul c₁).sub hH).const_mul c₂⁻¹
  have heq : (fun x : ℝ ↦ c₂⁻¹ * (c₁ * h1 x - fisherH a b x)) = h2 := by
    ext x
    rw [fisherH_eq_linearComb]
    have hc₁ : (4 * moment id 1 (fisherSnedecorMeasure a b) * fisherAlpha a b -
        2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 * fisherBeta a b) /
        (fisherAlpha a b) ^ 2 = c₁ := rfl
    have hc₂ : 2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
        (2 - moment id 1 (fisherSnedecorMeasure a b)) / (fisherAlpha a b) ^ 2 = c₂ := rfl
    rw [hc₁, hc₂, sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hc₂_pos.ne', one_mul]
  rw [heq] at hcomb
  exact not_memLp_h2_fisherSnedecorMeasure_of_le_eight ha (by linarith) hb8 hcomb
private lemma hasFDerivAt_two_sub_proj0 (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 2 - v 0)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) θ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := θ)).const_sub (2 : ℝ)
private lemma hasFDerivAt_proj0_sub_one (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := θ)).sub_const (1 : ℝ)
private lemma hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun v ↦ f v / g v) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun v ↦ (g v)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  convert hf.mul hinv using 1
  · ext v; exact div_eq_mul_inv (f v) (g v)
  · ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
/-- Section 4.4 eq. (4.14) (`\label{fisher_04}`, line 1063): FEP linearization of
$S_n^2(2 - \overline{X}_n)$ around $\sigma^2(2 - \mu)$ with influence function $L_1$. -/
theorem tendsto_fep_linearization_fisherL1 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (sampleVariance X n ω * (2 - sampleMean X n ω) -
          Var[id; fisherSnedecorMeasure a b] * (2 - moment id 1 (fisherSnedecorMeasure a b))) -
        fep P X n (fisherL1 a b) ω|}) atTop (𝓝 0) := by
  let ν := fisherSnedecorMeasure a b; let μ := moment id 1 ν; let σSq := Var[id; ν]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 * (2 - v 0))
      (innerSL ℝ (WithLp.toLp 2 ![-σSq, 2 - μ])) θ := by
    refine ((p1.hasFDerivAt (x := θ)).mul (hasFDerivAt_two_sub_proj0 θ)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p1, θ]
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_fisherSnedecorMeasure ha (by linarith))
    (memLp_h2_fisherSnedecorMeasure ha hb) hg hε
  have hfun : (fun x ↦ -σSq * h1 x + (2 - μ) * (h2 x - 2 * μ * h1 x)) = fisherL1 a b := by
    ext x; rw [fisherL1_def]
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero, sampleMeanVarVec_one]
/-- Section 4.4 eq. (4.16) (`\label{fisher_06}`, line 1086): FEP linearization of
$\overline{X}_n^2(\overline{X}_n - 1)$ around $\mu^2(\mu - 1)$ with influence function $L_2$. -/
theorem tendsto_fep_linearization_fisherL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * ((sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1) -
          (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
            (moment id 1 (fisherSnedecorMeasure a b) - 1)) -
        fep P X n (fisherL2 a b) ω|}) atTop (𝓝 0) := by
  let ν := fisherSnedecorMeasure a b; let μ := moment id 1 ν; let σSq := Var[id; ν]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 * (v 0 - 1))
      (innerSL ℝ (WithLp.toLp 2 ![μ * (3 * μ - 2), 0])) θ := by
    refine (((p0.hasFDerivAt (x := θ)).pow 2).mul (hasFDerivAt_proj0_sub_one θ)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_fisherSnedecorMeasure ha (by linarith))
    (memLp_h2_fisherSnedecorMeasure ha hb) hg hε
  have hfun : (fun x ↦ μ * (3 * μ - 2) * h1 x + 0 * (h2 x - 2 * μ * h1 x)) = fisherL2 a b := by
    ext x; rw [fisherL2_def]; dsimp only [μ, ν]; ring
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero]
/-- Section 4.4 denominator expansion (line 1098): FEP linearization of
$S_n^2(2 - \overline{X}_n) - \overline{X}_n^2(\overline{X}_n - 1)$ around $\alpha$ with influence
function $L_3 = L_1 - L_2$. -/
theorem tendsto_fep_linearization_fisherDenom {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (sampleVariance X n ω * (2 - sampleMean X n ω) -
          (sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1) - fisherAlpha a b) -
        fep P X n (fisherL3 a b) ω|}) atTop (𝓝 0) := by
  let ν := fisherSnedecorMeasure a b; let μ := moment id 1 ν; let σSq := Var[id; ν]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hg : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 * (2 - v 0) - (v 0) ^ 2 * (v 0 - 1))
      (innerSL ℝ (WithLp.toLp 2 ![-σSq - μ * (3 * μ - 2), 2 - μ])) θ := by
    refine (((p1.hasFDerivAt (x := θ)).mul (hasFDerivAt_two_sub_proj0 θ)).sub
      (((p0.hasFDerivAt (x := θ)).pow 2).mul (hasFDerivAt_proj0_sub_one θ))).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_fisherSnedecorMeasure ha (by linarith))
    (memLp_h2_fisherSnedecorMeasure ha hb) hg hε
  have hfun : (fun x ↦ (-σSq - μ * (3 * μ - 2)) * h1 x + (2 - μ) * (h2 x - 2 * μ * h1 x)) =
      fisherL3 a b := by
    ext x; rw [fisherL3_def, fisherBeta_def]; dsimp only [μ, σSq, ν]; ring
  have hθ : σSq * (2 - μ) - μ ^ 2 * (μ - 1) = fisherAlpha a b := by
    rw [fisherAlpha_def]; dsimp only [μ, σSq, ν]; ring
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero, sampleMeanVarVec_one, hθ, ν, μ, σSq]
/-- Section 4.4 FEP linearization in probability for $\hat{a}_n$ (`fisherEstA`, lines 1110–1117):
$\sqrt{n}(\hat{a}_n - a) - \mathbb{G}_n(H) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_fisherEstA {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (fisherEstA X n ω - a) - fep P X n (fisherH a b) ω|}) atTop (𝓝 0) := by
  let ν := fisherSnedecorMeasure a b; let μ := moment id 1 ν
  let σSq := Var[id; ν]; let α := fisherAlpha a b
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hα_ne : α ≠ 0 := (fisherAlpha_pos ha (by linarith)).ne'
  have hden_θ : θ 1 * (2 - θ 0) - (θ 0) ^ 2 * (θ 0 - 1) = α := by
    simp [θ, α, μ, σSq, ν, fisherAlpha_def]; ring
  let α₁ : ℝ := 4 * μ / α - (2 * μ ^ 2 / α ^ 2) * (-σSq - μ * (3 * μ - 2))
  let α₂ : ℝ := -(2 * μ ^ 2 / α ^ 2) * (2 - μ)
  have hg : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        2 * (v 0) ^ 2 / (v 1 * (2 - v 0) - (v 0) ^ 2 * (v 0 - 1)))
      (innerSL ℝ (WithLp.toLp 2 ![α₁, α₂])) θ := by
    have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 2 * (v 0) ^ 2)
        ((2 : ℝ) • ((2 • (p0 θ) ^ (2 - 1)) • p0)) θ :=
      ((p0.hasFDerivAt (x := θ)).pow 2).const_mul (2 : ℝ)
    have hden : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 * (2 - v 0) - (v 0) ^ 2 * (v 0 - 1))
        ((p1 θ • -p0 + (2 - θ 0) • p1) -
          ((p0 θ) ^ 2 • p0 + (θ 0 - 1) • ((2 • (p0 θ) ^ (2 - 1)) • p0))) θ :=
      ((p1.hasFDerivAt (x := θ)).mul (hasFDerivAt_two_sub_proj0 θ)).sub
        (((p0.hasFDerivAt (x := θ)).pow 2).mul (hasFDerivAt_proj0_sub_one θ))
    refine (hasFDerivAt_div hnum hden (by dsimp only; rwa [hden_θ])).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v; rw [sub_apply, smul_apply, smul_apply, hden_θ]; simp [p0, p1, θ, α₁, α₂]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_fisherSnedecorMeasure ha (by linarith))
    (memLp_h2_fisherSnedecorMeasure ha hb) hg hε
  have hfun : (fun x ↦ α₁ * h1 x + α₂ * (h2 x - 2 * μ * h1 x)) = fisherH a b := by
    ext x; rw [fisherH_def, fisherL3_def, fisherBeta_def]
    dsimp only [α₁, α₂, α, μ, σSq, ν]; ring
  have hθ : 2 * μ ^ 2 / (σSq * (2 - μ) - μ ^ 2 * (μ - 1)) = a := by
    have h1 : σSq * (2 - μ) - μ ^ 2 * (μ - 1) = α := by
      dsimp only [α, μ, σSq, ν]; rw [fisherAlpha_def]; ring
    rw [h1]; exact fisher_a_eq_of_moments ha (by linarith)
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]
  simp [sampleMeanVarVec_zero, sampleMeanVarVec_one, hθ, ν, μ, σSq, -fisherH_apply]
/-- Section 4.4 eq. (4.11) (`\label{fisher_01}`, line 1013): FEP linearization in probability for
$\hat{b}_n$ (`fisherEstB`): $\sqrt{n}(\hat{b}_n - b) - \mathbb{G}_n(L) \to 0$ in
`P.real`-probability. -/
theorem tendsto_fep_linearization_fisherEstB {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (fisherEstB X n ω - b) - fep P X n (fisherL a b) ω|}) atTop (𝓝 0) := by
  let ν := fisherSnedecorMeasure a b; let μ := moment id 1 ν; let σSq := Var[id; ν]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hμ1 : μ - 1 ≠ 0 :=
    sub_ne_zero.mpr (moment_one_fisherSnedecorMeasure_gt_one ha (by linarith)).ne'
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 2 * v 0 / (v 0 - 1))
      (innerSL ℝ (WithLp.toLp 2 ![-(2 / (μ - 1) ^ 2), 0])) θ := by
    have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 2 * v 0) ((2 : ℝ) • p0) θ :=
      (p0.hasFDerivAt (x := θ)).const_mul (2 : ℝ)
    have hden := hasFDerivAt_proj0_sub_one θ
    refine (hasFDerivAt_div hnum hden (by simpa [θ] using hμ1)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v; simp [p0, θ]; field_simp [hμ1]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_fisherSnedecorMeasure ha (by linarith))
    (memLp_h2_fisherSnedecorMeasure ha hb) hg hε
  have hfun : (fun x ↦ -(2 / (μ - 1) ^ 2) * h1 x + 0 * (h2 x - 2 * μ * h1 x)) = fisherL a b := by
    ext x; rw [fisherL_def]; dsimp only [μ, ν]; ring
  have hθ : 2 * μ / (μ - 1) = b := fisher_b_eq_of_moments ha (by linarith)
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero, hθ, ν, μ]
end FepLinearizations

/-! ### 4. Section 2.4: Asymptotic Covariance Matrix $\Sigma_{\mathcal{F}}$ and Theorem 4 -/

section Theorem4
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The $2 \times 2$ asymptotic covariance matrix $\Sigma_{\mathcal{F}}$ for $\mathcal{F}(a, b)$
(Theorem 4, lines 500–504). -/
def fisherCovMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoParamCovMatrix (fisherSnedecorMeasure a b) (fisherH a b) (fisherL a b)

theorem fisherCovMatrix_def (a b : ℝ) :
    fisherCovMatrix a b =
      twoParamCovMatrix (fisherSnedecorMeasure a b) (fisherH a b) (fisherL a b) := by rfl

@[simp, grind =] theorem fisherCovMatrix_zero_zero (a b : ℝ) :
    fisherCovMatrix a b 0 0 = Var[fisherH a b; fisherSnedecorMeasure a b] :=
  twoParamCovMatrix_zero_zero _ _ _

@[simp, grind =] theorem fisherCovMatrix_zero_one (a b : ℝ) :
    fisherCovMatrix a b 0 1 = cov[fisherH a b, fisherL a b; fisherSnedecorMeasure a b] :=
  twoParamCovMatrix_zero_one _ _ _

@[simp, grind =] theorem fisherCovMatrix_one_zero (a b : ℝ) :
    fisherCovMatrix a b 1 0 = cov[fisherL a b, fisherH a b; fisherSnedecorMeasure a b] :=
  twoParamCovMatrix_one_zero _ _ _

@[simp, grind =] theorem fisherCovMatrix_one_one (a b : ℝ) :
    fisherCovMatrix a b 1 1 = Var[fisherL a b; fisherSnedecorMeasure a b] :=
  twoParamCovMatrix_one_one _ _ _

theorem isSymm_fisherCovMatrix (a b : ℝ) : (fisherCovMatrix a b).IsSymm :=
  isSymm_twoParamCovMatrix (fisherSnedecorMeasure a b) (fisherH a b) (fisherL a b)

theorem posSemidef_fisherCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    (fisherCovMatrix a b).PosSemidef := by
  have : IsProbabilityMeasure (fisherSnedecorMeasure a b) :=
    isProbabilityMeasure_fisherSnedecorMeasure ha (by linarith)
  exact posSemidef_twoParamCovMatrix (memLp_fisherH ha hb) (memLp_fisherL ha (by linarith))

/-- Strict positive definiteness of $\Sigma_{\mathcal{F}}$ for $a > 0, b > 8$, proved via the
3-point support criterion at $0 < 1 < 2$ in $\mathrm{supp}(\mathcal{F}(a, b)) = [0, \infty)$. -/
theorem posDef_fisherCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    (fisherCovMatrix a b).PosDef := by
  have : IsProbabilityMeasure (fisherSnedecorMeasure a b) :=
    isProbabilityMeasure_fisherSnedecorMeasure ha (by linarith)
  let μ := moment id 1 (fisherSnedecorMeasure a b)
  let α := fisherAlpha a b; let β := fisherBeta a b
  have hμ_gt : 1 < μ := moment_one_fisherSnedecorMeasure_gt_one ha (by linarith)
  have hμ_lt : μ < 2 := moment_one_fisherSnedecorMeasure_lt_two ha (by linarith)
  have hα_pos : 0 < α := fisherAlpha_pos ha (by linarith)
  let c₁ : ℝ := (4 * μ * α - 2 * μ ^ 2 * β) / α ^ 2
  let c₂ : ℝ := -(2 * μ ^ 2 * (2 - μ) / α ^ 2)
  let d₁ : ℝ := -(2 / (μ - 1) ^ 2); let d₂ : ℝ := 0
  have hdet : c₁ * d₂ - c₂ * d₁ ≠ 0 := by
    have heq : c₁ * d₂ - c₂ * d₁ = -(2 * μ ^ 2 * (2 - μ) / α ^ 2 * (2 / (μ - 1) ^ 2)) := by
      dsimp [c₁, c₂, d₁, d₂]; ring
    rw [heq]
    have hμ0 : 0 < μ := by linarith
    have h2μ : 0 < 2 - μ := by linarith
    have hμ1 : 0 < μ - 1 := by linarith
    exact neg_ne_zero.mpr (by positivity)
  have hsupp := TauCeti.Probability.support_fisherSnedecorMeasure ha (by linarith : 0 < b)
  have hx₁ : (0 : ℝ) ∈ (fisherSnedecorMeasure a b).support := by rw [hsupp]; exact le_rfl
  have hx₂ : (1 : ℝ) ∈ (fisherSnedecorMeasure a b).support := by rw [hsupp]; norm_num
  have hx₃ : (2 : ℝ) ∈ (fisherSnedecorMeasure a b).support := by rw [hsupp]; norm_num
  have hH_eq : fisherH a b = fun x ↦ c₁ * h1 x + c₂ * h2 x := by
    ext x; rw [fisherH_eq_linearComb]; dsimp [c₁, c₂, μ, α, β]; ring
  have hL_eq : fisherL a b = fun x ↦ d₁ * h1 x + d₂ * h2 x := by
    ext x; rw [fisherL_def]; dsimp only [d₁, d₂, μ]; ring
  rw [fisherCovMatrix_def, hH_eq, hL_eq]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_fisherSnedecorMeasure ha (by linarith)) (memLp_h2_fisherSnedecorMeasure ha hb)
    zero_lt_one one_lt_two hx₁ hx₂ hx₃ hdet

theorem det_fisherCovMatrix_pos {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    0 < (fisherCovMatrix a b).det := (posDef_fisherCovMatrix ha hb).det_pos

private lemma aemeasurable_fisherEstA {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (fisherEstA X n) P := by
  have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hm := aemeasurable_sampleMean hX n
  have hs := aemeasurable_sampleVariance hX n
  have heq : fisherEstA X n = fun ω ↦
      2 * (sampleMean X n ω) ^ 2 /
        (sampleVariance X n ω * (2 - sampleMean X n ω) -
          (sampleMean X n ω) ^ 2 * (sampleMean X n ω - 1)) := funext (fisherEstA_apply X n)
  rw [heq]
  exact ((hm.pow_const 2).const_mul 2).div
    ((hs.mul (aemeasurable_const.sub hm)).sub ((hm.pow_const 2).mul (hm.sub_const 1)))

private lemma aemeasurable_fisherEstB {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (fisherEstB X n) P := by
  have hm := aemeasurable_sampleMean (fun j ↦ (hident j).aemeasurable_fst) n
  have heq : fisherEstB X n = fun ω ↦ 2 * sampleMean X n ω / (sampleMean X n ω - 1) :=
    funext (fisherEstB_apply X n)
  rw [heq]
  exact (hm.const_mul 2).div (hm.sub_const 1)

/-- **Theorem 4 Part 1 (`\label{asympt_Fisher_01}`, Section 2.4, lines 493–523)**:
for i.i.d. observations from $\mathcal{F}(a, b)$ ($a > 0, b > 8$),
$\sqrt{n}(\hat{a}_n - a, \hat{b}_n - b) \rightsquigarrow \mathcal{N}_2(0, \Sigma_{\mathcal{F}})$. -/
theorem tendstoInDistribution_fisherEst {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherCovMatrix a b)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (fisherEstA X n ω - a), √(n : ℝ) * (fisherEstB X n ω - b)])
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_fep_linearization hindep hident hX0
    (measurable_fisherH a b) (measurable_fisherL a b)
    (memLp_fisherH ha hb) (memLp_fisherL ha (by linarith))
    (aemeasurable_fisherEstA hident) (aemeasurable_fisherEstB hident)
    (fun _ hε ↦ tendsto_fep_linearization_fisherEstA ha hb hindep hident hX0 hε)
    (fun _ hε ↦ tendsto_fep_linearization_fisherEstB ha hb hindep hident hX0 hε) hZ

/-- The omnibus chi-square statistic $Q_n$ for the Fisher law $\mathcal{F}(a, b)$
(Theorem 4, eq. `\label{chisq_02gamma}`, line 529). -/
def fisherOmnibusChiSq (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  omnibusChiSqStat (fisherCovMatrix a b) a b (fisherEstA X) (fisherEstB X) n ω

omit [MeasurableSpace Ω] in
theorem fisherOmnibusChiSq_def (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherOmnibusChiSq a b X n ω =
      omnibusChiSqStat (fisherCovMatrix a b) a b (fisherEstA X) (fisherEstB X) n ω := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem fisherOmnibusChiSq_apply (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fisherOmnibusChiSq a b X n ω =
      omnibusChiSqStat (fisherCovMatrix a b) a b (fisherEstA X) (fisherEstB X) n ω := by rfl

/-- **Theorem 4 Part 2 (`\label{chisq_02gamma}` in Section 2.4, line 529)**:
for i.i.d. observations from $\mathcal{F}(a, b)$ ($a > 0, b > 8$), the omnibus statistic $Q_n$
converges in distribution to $\chi_2^2$. -/
theorem tendstoInDistribution_fisherOmnibusChiSq {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Q : Ω'' → ℝ}
    (ha : 0 < a) (hb : 8 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure a b) P)
    (hQ : HasLaw Q (chiSquaredMeasure 2) P'') :
    TendstoInDistribution (fisherOmnibusChiSq a b X) atTop Q (fun _ ↦ P) P'' := by
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (fisherCovMatrix a b))
      (multivariateGaussian 0 (fisherCovMatrix a b)) := HasLaw.id
  exact tendstoInDistribution_omnibusChiSqStat (posDef_fisherCovMatrix ha hb)
    (tendstoInDistribution_fisherEst ha hb hindep hident hX0 hZ) hZ hQ

end Theorem4

/-! ### 5. Source Discrepancy Counterexample for Theorem 4 (`README.md#formalization-notes`
Support) -/

section ErrataCounterexample

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The paper's literal printed Fisher–Snedecor density formula (Section 2.4, line 467), which
writes $a^{1/2} b^{1/2}$ in place of $a^{a/2} b^{b/2}$. -/
def fisherPaperPDF (a b x : ℝ) : ℝ :=
  a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * Real.Gamma ((a + b) / 2) * x ^ (a / 2 - 1) /
    (Real.Gamma (a / 2) * Real.Gamma (b / 2) * (b + a * x) ^ ((a + b) / 2))

theorem fisherPaperPDF_def (a b x : ℝ) :
    fisherPaperPDF a b x =
      a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * Real.Gamma ((a + b) / 2) * x ^ (a / 2 - 1) /
        (Real.Gamma (a / 2) * Real.Gamma (b / 2) * (b + a * x) ^ ((a + b) / 2)) := by rfl

@[simp, grind =]
theorem fisherPaperPDF_apply (a b x : ℝ) :
    fisherPaperPDF a b x =
      a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * Real.Gamma ((a + b) / 2) * x ^ (a / 2 - 1) /
        (Real.Gamma (a / 2) * Real.Gamma (b / 2) * (b + a * x) ^ ((a + b) / 2)) := by rfl

/-- Refutation of the printed PDF numerator factor $a^{1/2} b^{1/2}$ (line 467) at
$(a, b, x) = (4, 16, 1)$ (`fisherPaperPDF 4 16 1 ≠ fisherSnedecorPDFReal 4 16 1`). -/
theorem fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen :
    fisherPaperPDF 4 16 1 ≠ fisherSnedecorPDFReal 4 16 1 := by
  rw [fisherPaperPDF_def,
    fisherSnedecorPDFReal_eq_div_add_rpow (by norm_num) (by norm_num) (by norm_num)]
  have h4h : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h16h : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4p : (4 : ℝ) ^ ((4 : ℝ) / 2) = 16 := by
    rw [show ((4 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h16p : (16 : ℝ) ^ ((16 : ℝ) / 2) = 16 ^ 8 := by
    rw [show ((16 : ℝ) / 2) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_pos :
      0 < Real.Gamma ((4 : ℝ) / 2) * Real.Gamma ((16 : ℝ) / 2) *
        (16 + 4 * 1) ^ ((4 + 16 : ℝ) / 2) := by
    have hga : 0 < Real.Gamma ((4 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hgb : 0 < Real.Gamma ((16 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hpow : 0 < (16 + 4 * 1 : ℝ) ^ ((4 + 16 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hgam_pos : 0 < Real.Gamma ((4 + 16 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hxp : (1 : ℝ) ^ ((4 : ℝ) / 2 - 1) = 1 := Real.one_rpow _
  rw [h4h, h16h, h4p, h16p, hxp]
  intro heq
  have hnum_eq :
      2 * 4 * Real.Gamma ((4 + 16 : ℝ) / 2) * 1 =
        16 * 16 ^ 8 * Real.Gamma ((4 + 16 : ℝ) / 2) * 1 :=
    (div_left_inj₀ hden_pos.ne').mp heq
  have hcoeff : (2 : ℝ) * 4 = 16 * 16 ^ 8 := by nlinarith
  norm_num at hcoeff

/-- Refutation of Section 4.4 line 1026's literal substitution denominator
$S^2 (b - 2)^2 (b - 4) - 2 b^4$ (copy-paste typo for $- 2 b^2$) at the population moments of
`fisherSnedecorMeasure 2 10`: the printed formula produces $-8 / 95 \ne 2 = a$. -/
theorem fisher_a_substitution_paper_ne_two_ten :
    let xBar := moment id 1 (fisherSnedecorMeasure 2 10)
    let sSq := Var[id; fisherSnedecorMeasure 2 10]
    let b := 2 * xBar / (xBar - 1)
    sSq * (b - 2) ^ 2 * (b - 4) - 2 * b ^ 4 = -19000 ∧
    2 * b ^ 2 * (b - 2) / (sSq * (b - 2) ^ 2 * (b - 4) - 2 * b ^ 4) = -(8 / 95) ∧
    2 * b ^ 2 * (b - 2) / (sSq * (b - 2) ^ 2 * (b - 4) - 2 * b ^ 4) ≠ 2 ∧
    2 * b ^ 2 * (b - 2) / (sSq * (b - 2) ^ 2 * (b - 4) - 2 * b ^ 2) = 2 := by
  dsimp only
  have hm : moment id 1 (fisherSnedecorMeasure 2 10) = 5 / 4 := by
    rw [moment_one_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hv : Var[id; fisherSnedecorMeasure 2 10] = 125 / 48 := by
    rw [variance_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  rw [hm, hv]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The paper's literal printed formula
$\beta_{\text{paper}} = \sigma^2 + 2\mu(2 - \mu) - \mu(3\mu - 2)$
from Theorem 4 (line 514) and Section 4.4 (line 1124). -/
def fisherPaperBeta (a b : ℝ) : ℝ :=
  Var[id; fisherSnedecorMeasure a b] +
    2 * moment id 1 (fisherSnedecorMeasure a b) *
      (2 - moment id 1 (fisherSnedecorMeasure a b)) -
    moment id 1 (fisherSnedecorMeasure a b) *
      (3 * moment id 1 (fisherSnedecorMeasure a b) - 2)

theorem fisherPaperBeta_def (a b : ℝ) :
    fisherPaperBeta a b =
      Var[id; fisherSnedecorMeasure a b] +
        2 * moment id 1 (fisherSnedecorMeasure a b) *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) -
        moment id 1 (fisherSnedecorMeasure a b) *
          (3 * moment id 1 (fisherSnedecorMeasure a b) - 2) := by rfl

/-- The paper's literal printed formula
$H_{\text{paper}}(x) = \frac{2\mu(2 - \mu)}{\beta_{\text{paper}}} h_1(x) -
  \frac{2\mu^2(2 - \mu)}{\beta_{\text{paper}}^2} h_2(x)$
from Theorem 4 (line 508) and Section 4.4 (line 1137). -/
def fisherPaperH (a b x : ℝ) : ℝ :=
  (2 * moment id 1 (fisherSnedecorMeasure a b) *
      (2 - moment id 1 (fisherSnedecorMeasure a b)) / fisherPaperBeta a b) * h1 x -
    (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
      (2 - moment id 1 (fisherSnedecorMeasure a b)) / (fisherPaperBeta a b) ^ 2) * h2 x

theorem fisherPaperH_def (a b x : ℝ) :
    fisherPaperH a b x =
      (2 * moment id 1 (fisherSnedecorMeasure a b) *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) / fisherPaperBeta a b) * h1 x -
        (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) / (fisherPaperBeta a b) ^ 2) *
          h2 x := by rfl

@[simp, grind =]
theorem fisherPaperH_apply (a b x : ℝ) :
    fisherPaperH a b x =
      (2 * moment id 1 (fisherSnedecorMeasure a b) *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) / fisherPaperBeta a b) * x -
        (2 * (moment id 1 (fisherSnedecorMeasure a b)) ^ 2 *
          (2 - moment id 1 (fisherSnedecorMeasure a b)) / (fisherPaperBeta a b) ^ 2) *
          x ^ 2 := by
  rw [fisherPaperH_def, h1_apply, h2_apply]

theorem memLp_fisherPaperH {a b : ℝ} (ha : 0 < a) (hb : 8 < b) :
    MemLp (fisherPaperH a b) 2 (fisherSnedecorMeasure a b) := by
  rw [funext (fisherPaperH_def a b)]
  exact ((memLp_h1_fisherSnedecorMeasure ha (by linarith)).const_mul _).sub
    ((memLp_h2_fisherSnedecorMeasure ha hb).const_mul _)

/-- Exact first four raw moments of `fisherSnedecorMeasure 2 10`:
$m_1 = \frac{5}{4}$, $m_2 = \frac{25}{6}$, $m_3 = \frac{125}{4}$, $m_4 = 625$. -/
theorem moments_fisherSnedecorMeasure_two_ten :
    moment id 1 (fisherSnedecorMeasure 2 10) = 5 / 4 ∧
    moment id 2 (fisherSnedecorMeasure 2 10) = 25 / 6 ∧
    moment id 3 (fisherSnedecorMeasure 2 10) = 125 / 4 ∧
    moment id 4 (fisherSnedecorMeasure 2 10) = 625 := by
  have hm1 : moment id 1 (fisherSnedecorMeasure 2 10) = 5 / 4 := by
    rw [moment_one_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hm2 : moment id 2 (fisherSnedecorMeasure 2 10) = 25 / 6 := by
    rw [moment_two_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hb15 : beta (2 / 2) (10 / 2) = 1 / 5 := by
    have h0 : beta (2 / 2) (10 / 2) = beta 1 5 := by norm_num
    rw [h0, beta_one_left (by norm_num)]
  have hb42 : beta (2 / 2 + (3 : ℕ)) (10 / 2 - (3 : ℕ)) = 1 / 20 := by
    have h1 : beta (2 / 2 + (3 : ℕ)) (10 / 2 - (3 : ℕ)) = beta (3 + 1) 2 := by norm_num
    have h2 : beta 3 2 = beta (2 + 1) 2 := by norm_num
    have h3 : beta 2 2 = beta (1 + 1) 2 := by norm_num
    rw [h1, beta_add_one_left (by norm_num) (by norm_num),
      h2, beta_add_one_left (by norm_num) (by norm_num),
      h3, beta_add_one_left (by norm_num) (by norm_num), beta_one_left (by norm_num)]; norm_num
  have hb51 : beta (2 / 2 + (4 : ℕ)) (10 / 2 - (4 : ℕ)) = 1 / 5 := by
    have h0 : beta (2 / 2 + (4 : ℕ)) (10 / 2 - (4 : ℕ)) = beta 5 1 := by norm_num
    rw [h0, beta_one_right (by norm_num)]
  have hm3 : moment id 3 (fisherSnedecorMeasure 2 10) = 125 / 4 := by
    rw [moment_def]
    have h := integral_pow_fisherSnedecorMeasure (m := 2) (n := 10) (by norm_num) 3 (by norm_num)
    rw [show (∫ x, (id ^ 3) x ∂fisherSnedecorMeasure 2 10) =
        ∫ x, x ^ 3 ∂fisherSnedecorMeasure 2 10 from rfl, h, hb42, hb15]
    norm_num
  have hm4 : moment id 4 (fisherSnedecorMeasure 2 10) = 625 := by
    rw [moment_def]
    have h := integral_pow_fisherSnedecorMeasure (m := 2) (n := 10) (by norm_num) 4 (by norm_num)
    rw [show (∫ x, (id ^ 4) x ∂fisherSnedecorMeasure 2 10) =
        ∫ x, x ^ 4 ∂fisherSnedecorMeasure 2 10 from rfl, h, hb51, hb15]
    norm_num
  exact ⟨hm1, hm2, hm3, hm4⟩

private lemma variance_linearComb_fisherSnedecorMeasure_two_ten (c₁ c₂ : ℝ) :
    Var[fun x ↦ c₁ * h1 x + c₂ * h2 x; fisherSnedecorMeasure 2 10] =
      (125 / 48) * c₁ ^ 2 + (625 / 12) * c₁ * c₂ + (21875 / 36) * c₂ ^ 2 := by
  let ν := fisherSnedecorMeasure 2 10
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_fisherSnedecorMeasure (by norm_num) (by norm_num)
  have hLp1 : MemLp h1 2 ν := memLp_h1_fisherSnedecorMeasure (by norm_num) (by norm_num)
  have hLp2 : MemLp h2 2 ν := memLp_h2_fisherSnedecorMeasure (by norm_num) (by norm_num)
  obtain ⟨hm1, hm2, hm3, hm4⟩ := moments_fisherSnedecorMeasure_two_ten
  rw [variance_fun_add (hLp1.const_mul c₁) (hLp2.const_mul c₂),
    variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  have hv1 : Var[h1; ν] = 125 / 48 := by
    have h1_id : h1 = id := funext h1_apply
    dsimp only [ν]
    rw [h1_id, variance_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hcov : cov[h1, h2; ν] = 625 / 24 := by
    rw [covariance_eq_sub hLp1 hLp2]
    have hmul : (∫ x, (h1 * h2) x ∂ν) = moment id 3 ν := by
      rw [moment_def]; congr 1; ext x; simp only [Pi.mul_apply, Pi.pow_apply, id_eq, h1_apply,
        h2_apply]; ring
    have hint1 : (∫ x, h1 x ∂ν) = moment id 1 ν := by
      rw [moment_def]; congr 1; ext x; simp only [Pi.pow_apply, id_eq, h1_apply, pow_one]
    have hint2 : (∫ x, h2 x ∂ν) = moment id 2 ν := by
      rw [moment_def]; congr 1; ext x; simp only [Pi.pow_apply, id_eq, h2_apply]
    rw [hmul, hint1, hint2, hm3, hm1, hm2]; norm_num
  have hv2 : Var[h2; ν] = 21875 / 36 := by
    rw [variance_eq_sub hLp2]
    have hsq : (∫ x, (h2 ^ 2) x ∂ν) = moment id 4 ν := by
      rw [moment_def]; congr 1; ext x; simp only [Pi.pow_apply, id_eq, h2_apply]; ring
    have hint2 : (∫ x, h2 x ∂ν) = moment id 2 ν := by
      rw [moment_def]; congr 1; ext x; simp only [Pi.pow_apply, id_eq, h2_apply]
    rw [hsq, hint2, hm4, hm2]; norm_num
  rw [hv1, hcov, hv2]; ring

/-- **Errata Counterexample Part 1 (`README.md#formalization-notes`)**: under $\mathcal{F}(2, 10)$
($a = 2 > 0$,
$b = 10 > 8$), $\mathrm{Var}(H_{\text{paper}}(X)) \ne \mathrm{Var}(H(X))$. -/
theorem variance_fisherPaperH_ne_fisherH_two_ten :
    Var[fisherPaperH 2 10; fisherSnedecorMeasure 2 10] ≠
      Var[fisherH 2 10; fisherSnedecorMeasure 2 10] := by
  have hm1 : moment id 1 (fisherSnedecorMeasure 2 10) = 5 / 4 :=
    moments_fisherSnedecorMeasure_two_ten.1
  have hv : Var[id; fisherSnedecorMeasure 2 10] = 125 / 48 := by
    rw [variance_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hα : fisherAlpha 2 10 = 25 / 16 := by
    rw [fisherAlpha_eq (by norm_num) (by norm_num)]; norm_num
  have hβ : fisherBeta 2 10 = -20 / 3 := by rw [fisherBeta_def, hm1, hv]; norm_num
  have hβ_paper : fisherPaperBeta 2 10 = 55 / 24 := by rw [fisherPaperBeta_def, hm1, hv]; norm_num
  have hH_eq : fisherH 2 10 = fun x ↦ (176 / 15 : ℝ) * h1 x + (-24 / 25 : ℝ) * h2 x := by
    ext x; rw [fisherH_eq_linearComb, hm1, hα, hβ]; ring
  have hPaperH_eq :
      fisherPaperH 2 10 = fun x ↦ (9 / 11 : ℝ) * h1 x + (-54 / 121 : ℝ) * h2 x := by
    ext x; rw [fisherPaperH_def, hm1, hβ_paper]; ring
  rw [hH_eq, hPaperH_eq,
    variance_linearComb_fisherSnedecorMeasure_two_ten (9 / 11) (-54 / 121),
    variance_linearComb_fisherSnedecorMeasure_two_ten (176 / 15) (-24 / 25)]
  norm_num

/-- Strict positive definiteness of the literal Theorem 4 printed covariance matrix
`twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10) (fisherL 2 10)` at `(2, 10)`. -/
theorem posDef_fisherPaperCovMatrix_two_ten :
    (twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10)
      (fisherL 2 10)).PosDef := by
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (0 : ℝ) < 10 := by norm_num
  have : IsProbabilityMeasure (fisherSnedecorMeasure 2 10) :=
    isProbabilityMeasure_fisherSnedecorMeasure ha hb
  have hm1 : moment id 1 (fisherSnedecorMeasure 2 10) = 5 / 4 :=
    moments_fisherSnedecorMeasure_two_ten.1
  have hv : Var[id; fisherSnedecorMeasure 2 10] = 125 / 48 := by
    rw [variance_fisherSnedecorMeasure (by norm_num) (by norm_num)]; norm_num
  have hβ_paper : fisherPaperBeta 2 10 = 55 / 24 := by rw [fisherPaperBeta_def, hm1, hv]; norm_num
  have hH : fisherPaperH 2 10 = fun x ↦ (9 / 11 : ℝ) * h1 x + (-54 / 121 : ℝ) * h2 x := by
    ext x; rw [fisherPaperH_def, hm1, hβ_paper]; ring
  have hL : fisherL 2 10 = fun x ↦ (-32 : ℝ) * h1 x + (0 : ℝ) * h2 x := by
    ext x; rw [fisherL_def, hm1]; norm_num
  have hsupp := TauCeti.Probability.support_fisherSnedecorMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (fisherSnedecorMeasure 2 10).support := by rw [hsupp]; exact le_rfl
  have hx2 : (1 : ℝ) ∈ (fisherSnedecorMeasure 2 10).support := by rw [hsupp]; norm_num
  have hx3 : (2 : ℝ) ∈ (fisherSnedecorMeasure 2 10).support := by rw [hsupp]; norm_num
  rw [hH, hL]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_fisherSnedecorMeasure ha (by norm_num))
    (memLp_h2_fisherSnedecorMeasure ha (by norm_num))
    zero_lt_one one_lt_two hx1 hx2 hx3 (by norm_num)

/-- **Errata Counterexample Part 2 (`README.md#formalization-notes`)**: for i.i.d. observations from
$\mathcal{F}(2, 10)$, $\sqrt{n}(\hat{a}_n - 2, \hat{b}_n - 10)$ does **not** converge in
distribution to $\mathcal{N}_2(0, \Sigma_{\text{paper}})$ with the paper's printed first-coordinate
influence function `fisherPaperH 2 10`. -/
theorem not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z_paper : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (fisherSnedecorMeasure 2 10) P)
    (hZ_paper : HasLaw Z_paper
      (multivariateGaussian 0
        (twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10) (fisherL 2 10))) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (fisherEstA X n ω - 2), √(n : ℝ) * (fisherEstB X n ω - 10)])
      atTop Z_paper (fun _ ↦ P) P' := by
  intro hconv_paper
  have hZ_true : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (fisherCovMatrix 2 10))
      (multivariateGaussian 0 (fisherCovMatrix 2 10)) := HasLaw.id
  have hconv_true := tendstoInDistribution_fisherEst (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (8 : ℝ) < 10) hindep hident hX0 hZ_true
  have hpm_eq := tendsto_nhds_unique hconv_paper.tendsto hconv_true.tendsto
  have hmeas_eq :
      multivariateGaussian 0
        (twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10) (fisherL 2 10)) =
      multivariateGaussian 0 (fisherCovMatrix 2 10) :=
    hZ_paper.map_eq.symm.trans ((congrArg ProbabilityMeasure.toMeasure hpm_eq).trans hZ_true.map_eq)
  have : IsProbabilityMeasure (fisherSnedecorMeasure 2 10) :=
    isProbabilityMeasure_fisherSnedecorMeasure (by norm_num) (by norm_num)
  have hS_paper :
      (twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10)
        (fisherL 2 10)).PosSemidef :=
    posSemidef_twoParamCovMatrix
      (memLp_fisherPaperH (by norm_num) (by norm_num))
      (memLp_fisherL (by norm_num) (by norm_num))
  have hS_true : (fisherCovMatrix 2 10).PosSemidef :=
    posSemidef_fisherCovMatrix (by norm_num) (by norm_num)
  have hvar_eq := congrArg (fun ν ↦ Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; ν]) hmeas_eq
  rw [variance_eval_multivariateGaussian hS_paper 0,
    variance_eval_multivariateGaussian hS_true 0,
    twoParamCovMatrix_zero_zero, fisherCovMatrix_zero_zero] at hvar_eq
  exact variance_fisherPaperH_ne_fisherH_two_ten hvar_eq

/-- Active non-vacuity witness for Theorem 4 and its `(2, 10)` errata counterexample on
`Measure.infinitePi` over `fisherSnedecorMeasure 2 10`. -/
theorem exists_fisherEst_witness_and_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      let S := fisherCovMatrix 2 10
      let Sp :=
        twoParamCovMatrix (fisherSnedecorMeasure 2 10) (fisherPaperH 2 10) (fisherL 2 10)
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧ Sp.PosDef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (fisherEstA X n ω - 2), √(n : ℝ) * (fisherEstB X n ω - 10)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 S) ∧
      TendstoInDistribution (stdEstA S 2 (fisherEstA X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      TendstoInDistribution (stdEstB S 10 (fisherEstB X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
        TendstoInDistribution (fisherOmnibusChiSq 2 10 X) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (chiSquaredMeasure 2)) ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (fisherEstA X n ω - 2), √(n : ℝ) * (fisherEstB X n ω - 10)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 Sp) := by
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (8 : ℝ) < 10 := by norm_num
  let ν : Measure ℝ := fisherSnedecorMeasure 2 10
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fisherSnedecorMeasure ha (by linarith)
  have : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_two
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hmp (i : ℕ) : MeasurePreserving (X i) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hX0 : HasLaw (X 0) ν P := ⟨(measurable_pi_apply 0).aemeasurable, (hmp 0).map_eq⟩
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩
  have hS : (fisherCovMatrix 2 10).PosDef := posDef_fisherCovMatrix ha hb
  have hS00 : 0 < fisherCovMatrix 2 10 0 0 := by
    have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he0
  have hS11 : 0 < fisherCovMatrix 2 10 1 1 := by
    have he1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he1
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (fisherCovMatrix 2 10))
      (multivariateGaussian 0 (fisherCovMatrix 2 10)) := HasLaw.id
  have hclt := tendstoInDistribution_fisherEst ha hb hindep hident hX0 hZ
  have hstdA := tendstoInDistribution_stdEstA hS.posSemidef hS00 hclt hZ HasLaw.id
  have hstdB := tendstoInDistribution_stdEstB hS.posSemidef hS11 hclt hZ HasLaw.id
  have homni := tendstoInDistribution_fisherOmnibusChiSq ha hb hindep hident hX0 HasLaw.id
  have hce := not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten hindep hident hX0 HasLaw.id
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hS, hS00, hS11,
    posDef_fisherPaperCovMatrix_two_ten, hclt, hstdA, hstdB, ⟨inferInstance, homni⟩, hce⟩

end ErrataCounterexample

end Papers.arxiv_2112_04589

end
