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
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Beta Law $\beta(a, b)$: Moment Estimators, Asymptotic Normality, and Omnibus $\chi_2^2$ Test

This module formalizes Section 2.2 (Theorem 2 `\label{asympt_beta_01}`, lines 330–394) and
Section 4.2 (lines 832–953) of Gning, Niang, Ngom, and Lo (`arXiv:2112.04589v1`) on the canonical
beta distribution `ProbabilityTheory.betaMeasure a b` (`0 < a`, `0 < b`):

1. **Density, Beta Function Identity, Moments, and Variance (lines 334–354)**: closed-form PDF on
   `(0, 1)` (`betaPDFReal_of_mem_Ioo`), Euler Beta-Gamma relation
   $B(a, b) = \Gamma(a)\Gamma(b)/\Gamma(a+b)$ (`beta_eq_Gamma_mul_div_Gamma_add`), first moment
   $\mu = a / (a + b)$, second raw moment $m_2 = a(a + 1)/((a + b)(a + b + 1))$, variance
   $\sigma^2 = ab / ((a + b)^2(a + b + 1))$, and `L²` membership of `id` and `h2`.
2. **Moment Equations and Estimators (lines 356–361 & 836–844)**: unique parameter recovery of
   $(a, b)$ from $(\mu, m_2)$ (`beta_recover_a`, `beta_recover_b`, `beta_param_eq_of_moments`) and
   the plug-in moment estimators `betaEstA` ($\hat{a}_n$) and `betaEstB` ($\hat{b}_n$).
3. **Section 4.2 Intermediate Statistics, Influence Functions, and FEP Linearizations
   (lines 846–953)**: intermediate statistics $A_n$ (`betaAn`), $B_n$ (`betaBn`), $C_n$ (`betaCn`),
   intermediate influence function $H_2$ (`betaH2`), exact FEP decomposition of $A_n$, asymptotic
   FEP linearizations in probability of $B_n$ and $C_n$, influence functions $H$ (`betaH`) and
   $L$ (`betaL`), and asymptotic FEP linearizations in probability of $\hat{a}_n$ and $\hat{b}_n$.
4. **Theorem 2 (`\label{asympt_beta_01}`, lines 365–394)**: asymptotic
   covariance matrix `betaCovMatrix`, positive definiteness (`posDef_betaCovMatrix`), joint
   asymptotic normality (`tendstoInDistribution_betaEst`), omnibus $\chi_2^2$ convergence
   (`tendstoInDistribution_betaOmnibusChiSq`), and an active `Measure.infinitePi` non-vacuity
   witness (`exists_betaEst_and_omnibusChiSq_witness`).
5. **Section 4.2 Denominator Sign Counterexamples (`section BetaErrata`)**: literal printed
   Section 4.2 estimators `betaSec4PaperEstA` and `betaSec4PaperEstB`, exact negation identities,
   population-level refutation (`betaSec4Paper_population_ne`), and a concrete 2-sample
   counterexample in `(0, 1)` (`betaSec4PaperEst_ne_two_samples`).

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §2.2 (lines 332–361): `betaPDFReal_of_mem_Ioo`, `beta_eq_Gamma_mul_div_Gamma_add`,
  `moment_one_betaMeasure`, `moment_two_betaMeasure`, `variance_betaMeasure`, `beta_recover_a`,
  `beta_recover_b`, `beta_param_eq_of_moments`, `betaEstA`, `betaEstB`.
- §2.2 Theorem 2 (`\label{asympt_beta_01}`, lines 365–394):
  `betaCovMatrix`, `posDef_betaCovMatrix`, `tendstoInDistribution_betaEst`,
  `tendstoInDistribution_betaOmnibusChiSq`.
- §4.2 (lines 846–953): `betaAn`, `betaBn`, `betaCn`, `betaH2`, `betaAn_eq_add_fep`,
  `tendsto_fep_linearization_betaBn`, `tendsto_fep_linearization_betaCn`, `betaH`, `betaL`,
  `tendsto_fep_linearization_betaEstA`, `tendsto_fep_linearization_betaEstB`.
- §4.2 estimator discrepancy (lines 837, 843): `betaSec4PaperEstA`, `betaSec4PaperEstB`,
  `betaSec4Paper_population_ne`, `betaSec4PaperEst_ne_two_samples`.

## Formalization Notes

- Line 335 writes Beta density support as $x > 0$, omitting $x < 1$; formalized on `(0, 1)` in
  `betaPDFReal_of_mem_Ioo`.
- Section 4.2 lines 837 and 843 reverse the estimator denominator to
  $\overline{X}_n^2 - \overline{X_n^2}$, negating both $\hat{a}_n$ and $\hat{b}_n$; refuted in
  `betaSec4Paper_population_ne` and `betaSec4PaperEst_ne_two_samples` (lines 881–945 revert to
  $\overline{X_n^2} - \overline{X}_n^2$).
- Line 882 prints $-n^{1/2} G_n(2\mu h_1)$ instead of $-n^{-1/2} G_n(2\mu h_1)$, and lines 862,
  884, 898, 904, 916, 923, and 945 write $O_p(n^{-1/2})$ for the $o_p(n^{-1/2})$ remainder.
- Line 937 prints $\overline{X}_n - X_n^2$ for $\overline{X}_n - \overline{X_n^2}$ and writes
  $B_1(n) / B_2(n)$ instead of $(1 - \overline{X}_n) A_n / B_n$; line 952 prints a trailing minus
  sign in $(\sigma^2 + \mu - m_2 -)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### 1. Section 2.2: Beta PDF, Beta Function Identity, Moments, and Variance (lines 334–354) -/

section BetaMoments

/-- Closed-form expression for `betaPDFReal a b x` on `(0, 1)` (Section 2.2, line 335). -/
theorem betaPDFReal_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal a b x = 1 / ProbabilityTheory.beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1) := by
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩]

/-- Euler Beta-Gamma relation $B(a, b) = \frac{\Gamma(a)\Gamma(b)}{\Gamma(a + b)}$
(Section 2.2, line 341). -/
theorem beta_eq_Gamma_mul_div_Gamma_add (a b : ℝ) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by rfl

/-- First moment $\mu = \mathbb{E}[X] = \frac{a}{a + b}$ under `betaMeasure a b`
(Section 2.2, line 347). -/
@[simp, grind =]
theorem moment_one_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 1 (betaMeasure a b) = a / (a + b) := by
  simpa only [moment_def, Pi.pow_apply, id_eq, pow_one] using integral_id_betaMeasure ha hb

/-- Second raw moment $m_2 = \mathbb{E}[X^2] = \frac{a(a + 1)}{(a + b)(a + b + 1)}$ under
`betaMeasure a b` (Section 2.2, line 353). -/
@[simp, grind =]
theorem moment_two_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 2 (betaMeasure a b) = a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have h := integral_pow_betaMeasure ha hb 2
  have ha2 : a + (2 : ℕ) = a + 1 + 1 := by push_cast; ring
  have hab2 : a + b + (2 : ℕ) = a + b + 1 + 1 := by push_cast; ring
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  rw [moment_def]
  have hint : ∫ x, (id ^ 2) x ∂betaMeasure a b =
      Real.Gamma (a + (2 : ℕ)) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma (a + b + (2 : ℕ))) := by
    simpa only [Pi.pow_apply, id_eq] using h
  rw [hint, ha2, hab2,
    Real.Gamma_add_one (by positivity : a + 1 ≠ 0),
    Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (by positivity : a + b + 1 ≠ 0),
    Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp [hGa, hGab]

/-- Variance $\sigma^2 = \mathrm{Var}(X) = \frac{ab}{(a + b)^2 (a + b + 1)}$ under
`betaMeasure a b`. -/
theorem variance_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Var[id; betaMeasure a b] = a * b / ((a + b) ^ 2 * (a + b + 1)) :=
  variance_id_betaMeasure ha hb

/-- Identity $m_2 - \mu^2 = \sigma^2$ under `betaMeasure a b` (Section 4.2, line 883). -/
theorem moment_two_sub_sq_moment_one_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 2 (betaMeasure a b) - (moment id 1 (betaMeasure a b)) ^ 2 =
      Var[id; betaMeasure a b] := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  rw [moment_two_betaMeasure ha hb, moment_one_betaMeasure ha hb,
    variance_betaMeasure ha hb]
  field_simp [hab, hab1]; ring

/-- Moment gap $\mu - m_2 = \frac{ab}{(a + b)(a + b + 1)} > 0$ under `betaMeasure a b`
(Section 4.2, line 875). -/
theorem moment_one_sub_moment_two_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b) =
      a * b / ((a + b) * (a + b + 1)) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  rw [moment_one_betaMeasure ha hb, moment_two_betaMeasure ha hb]
  field_simp [hab, hab1]; ring

/-- Square-integrability of `id` under `betaMeasure a b`. -/
theorem memLp_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp id 2 (betaMeasure a b) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (by simpa using integrable_pow_betaMeasure ha hb 2)

/-- Square-integrability of $h_2(x) = x^2$ under `betaMeasure a b`. -/
theorem memLp_h2_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp h2 2 (betaMeasure a b) := by
  have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ h2 x ^ 2) = fun x ↦ x ^ 4 := by ext x; rw [h2_apply]; ring
  rw [heq]
  exact integrable_pow_betaMeasure ha hb 4

end BetaMoments

/-! ### 2. Section 2.2: Moment Equations and Estimators (lines 356–361 & 836–844) -/

section BetaEstimators

variable {Ω : Type*}

/-- Recovery of the first shape parameter $a = \frac{\mu(\mu - m_2)}{m_2 - \mu^2}$ from
$\mu = \frac{a}{a + b}$ and $m_2 = \frac{a(a + 1)}{(a + b)(a + b + 1)}$
(Section 2.2, line 360; Section 4.2, line 923). -/
theorem beta_recover_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let μ := a / (a + b)
    let m₂ := a * (a + 1) / ((a + b) * (a + b + 1))
    μ * (μ - m₂) / (m₂ - μ ^ 2) = a := by
  dsimp only
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hden : a * (a + 1) / ((a + b) * (a + b + 1)) - (a / (a + b)) ^ 2 =
      a * b / ((a + b) ^ 2 * (a + b + 1)) := by
    field_simp [hab, hab1]; ring
  have hnum : a / (a + b) * (a / (a + b) - a * (a + 1) / ((a + b) * (a + b + 1))) =
      a ^ 2 * b / ((a + b) ^ 2 * (a + b + 1)) := by
    field_simp [hab, hab1]; ring
  rw [hden, hnum]
  field_simp [ha.ne', hb.ne', hab, hab1]

/-- Recovery of the second shape parameter $b = \frac{(1 - \mu)(\mu - m_2)}{m_2 - \mu^2}$ from
$\mu = \frac{a}{a + b}$ and $m_2 = \frac{a(a + 1)}{(a + b)(a + b + 1)}$
(Section 2.2, line 360; Section 4.2, line 945). -/
theorem beta_recover_b {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let μ := a / (a + b)
    let m₂ := a * (a + 1) / ((a + b) * (a + b + 1))
    (1 - μ) * (μ - m₂) / (m₂ - μ ^ 2) = b := by
  dsimp only
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  have hden : a * (a + 1) / ((a + b) * (a + b + 1)) - (a / (a + b)) ^ 2 =
      a * b / ((a + b) ^ 2 * (a + b + 1)) := by
    field_simp [hab, hab1]; ring
  have hnum : (1 - a / (a + b)) * (a / (a + b) - a * (a + 1) / ((a + b) * (a + b + 1))) =
      a * b ^ 2 / ((a + b) ^ 2 * (a + b + 1)) := by
    field_simp [hab, hab1]; ring
  rw [hden, hnum]
  field_simp [ha.ne', hb.ne', hab, hab1]

/-- Uniqueness of the Beta parameter pair $(a, b)$ solving the moment equations
$a / (a + b) = \mu$ and $a(a + 1) / ((a + b)(a + b + 1)) = m_2$ (Section 2.2, lines 356–361). -/
theorem beta_param_eq_of_moments {a b μ m₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : a / (a + b) = μ) (hm2 : a * (a + 1) / ((a + b) * (a + b + 1)) = m₂) :
    a = μ * (μ - m₂) / (m₂ - μ ^ 2) ∧ b = (1 - μ) * (μ - m₂) / (m₂ - μ ^ 2) := by
  rw [← hμ, ← hm2]
  exact ⟨(beta_recover_a ha hb).symm, (beta_recover_b ha hb).symm⟩

/-- Plug-in moment estimator
$\hat{a}_n = \overline{X}_n (\overline{X}_n - \overline{X_n^2}) /
(\overline{X_n^2} - \overline{X}_n^2)$
for the first shape parameter $a$ of $\beta(a, b)$ (Section 2.2, line 360). -/
def betaEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
    (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2)

theorem betaEstA_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstA X n ω =
      sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by rfl

@[simp, grind =]
theorem betaEstA_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstA X n ω =
      sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by rfl

/-- Plug-in moment estimator
$\hat{b}_n = (1 - \overline{X}_n) (\overline{X}_n - \overline{X_n^2}) /
(\overline{X_n^2} - \overline{X}_n^2)$
for the second shape parameter $b$ of $\beta(a, b)$ (Section 2.2, line 360). -/
def betaEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
    (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2)

theorem betaEstB_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstB X n ω =
      (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by rfl

@[simp, grind =]
theorem betaEstB_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstB X n ω =
      (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := by rfl

variable [MeasurableSpace Ω]

theorem aemeasurable_betaEstA {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (betaEstA X n) P := by
  have hm1 := aemeasurable_sampleMean hX n
  have hm2 := aemeasurable_sampleSecondMoment hX n
  have heq : betaEstA X n = fun ω ↦
      sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := funext (betaEstA_apply X n)
  rw [heq]
  exact (hm1.mul (hm1.sub hm2)).div (hm2.sub (hm1.pow_const 2))

theorem aemeasurable_betaEstB {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (betaEstB X n) P := by
  have hm1 := aemeasurable_sampleMean hX n
  have hm2 := aemeasurable_sampleSecondMoment hX n
  have heq : betaEstB X n = fun ω ↦
      (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
        (sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) := funext (betaEstB_apply X n)
  rw [heq]
  exact ((aemeasurable_const.sub hm1).mul (hm1.sub hm2)).div (hm2.sub (hm1.pow_const 2))

end BetaEstimators

/-! ### 3. Section 4.2: Intermediate Statistics, Influence Functions, and FEP Linearizations -/

section BetaLinearization

variable {Ω : Type*}

/-- Intermediate statistic $A_n = \overline{X}_n - \overline{X_n^2}$ from Section 4.2
(line 875). -/
def betaAn (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω - sampleSecondMoment X n ω

theorem betaAn_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaAn X n ω = sampleMean X n ω - sampleSecondMoment X n ω := by rfl

@[simp, grind =]
theorem betaAn_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaAn X n ω = sampleMean X n ω - sampleSecondMoment X n ω := by rfl

/-- Intermediate denominator statistic $B_n = \overline{X_n^2} - \overline{X}_n^2$ from
Section 4.2 (line 881). -/
def betaBn (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2

theorem betaBn_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaBn X n ω = sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2 := by rfl

@[simp, grind =]
theorem betaBn_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaBn X n ω = sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2 := by rfl

/-- Intermediate numerator statistic $C_n = \overline{X}_n \times A_n$ from Section 4.2
(line 896). -/
def betaCn (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω * betaAn X n ω

theorem betaCn_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaCn X n ω = sampleMean X n ω * betaAn X n ω := by rfl

@[simp, grind =]
theorem betaCn_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaCn X n ω = sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) := by rfl

/-- Decomposition $\hat{a}_n = C_n / B_n$ (Section 4.2, line 890). -/
theorem betaEstA_eq_div (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstA X n ω = betaCn X n ω / betaBn X n ω := by rfl

/-- Decomposition $\hat{b}_n = (1 - \overline{X}_n) A_n / B_n$ (Section 4.2, line 937). -/
theorem betaEstB_eq_div (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaEstB X n ω = ((1 - sampleMean X n ω) * betaAn X n ω) / betaBn X n ω := by rfl

/-- Intermediate influence function $H_2(x) = (2\mu - m_2) h_1(x) - \mu h_2(x)$ for $C_n$
(Section 4.2, lines 909–910). -/
def betaH2 (a b x : ℝ) : ℝ :=
  (2 * moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) * h1 x -
    moment id 1 (betaMeasure a b) * h2 x

theorem betaH2_def (a b x : ℝ) :
    betaH2 a b x =
      (2 * moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) * h1 x -
        moment id 1 (betaMeasure a b) * h2 x := by rfl

@[simp, grind =]
theorem betaH2_apply (a b x : ℝ) :
    betaH2 a b x =
      (2 * moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) * x -
        moment id 1 (betaMeasure a b) * x ^ 2 := by
  rw [betaH2_def, h1_apply, h2_apply]

/-- Unfolded Section 4.2 form $H_2 = (\mu h_1 - \mu h_2) + (\mu - m_2) h_1$ (line 909). -/
theorem betaH2_eq_section4 (a b x : ℝ) :
    let μ := moment id 1 (betaMeasure a b)
    let m₂ := moment id 2 (betaMeasure a b)
    betaH2 a b x = (μ * h1 x - μ * h2 x) + (μ - m₂) * h1 x := by
  dsimp only; rw [betaH2_def]; ring

variable [MeasurableSpace Ω]

/-- Exact FEP decomposition of $A_n = \overline{X}_n - \overline{X_n^2}$
(Section 4.2, line 875):
$A_n = (\mu - m_2) + n^{-1/2} \mathbb{G}_n(h_1 - h_2)$ for $n \ge 1$. -/
theorem betaAn_eq_add_fep {P : Measure Ω} {X : ℕ → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    betaAn X n ω =
      (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) +
        (√(n : ℝ))⁻¹ * fep P X n (fun x ↦ h1 x - h2 x) ω := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hX0.aemeasurable).mp (hX0.map_eq.symm ▸ inferInstance)
  have hm1 : ∫ ω', X 0 ω' ∂P = moment id 1 (betaMeasure a b) := by
    have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 1)
      (aestronglyMeasurable_id.pow 1)
    rw [hX0.map_eq] at h
    rw [moment_def]; simpa only [Pi.pow_apply, id_eq, pow_one] using h.symm
  have hm2 : ∫ ω', (X 0 ω') ^ 2 ∂P = moment id 2 (betaMeasure a b) := by
    have h := integral_map hX0.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (aestronglyMeasurable_id.pow 2)
    rw [hX0.map_eq] at h
    rw [moment_def]; simpa only [Pi.pow_apply, id_eq] using h.symm
  have h1_meas : Measurable h1 := by rw [funext h1_apply]; exact measurable_id
  have h2_meas : Measurable h2 := by rw [funext h2_apply]; fun_prop
  have h1_Lp : MemLp h1 2 (betaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_betaMeasure ha hb
  have hint1 : ∀ i < n, Integrable (fun ω' ↦ h1 (X i ω')) P := fun i _ ↦
    ((hident i).symm.comp h1_meas).integrable_snd
      (memFepClass_of_hasLaw hX0 h1_meas h1_Lp).integrable
  have hint2 : ∀ i < n, Integrable (fun ω' ↦ h2 (X i ω')) P := fun i _ ↦
    ((hident i).symm.comp h2_meas).integrable_snd
      (memFepClass_of_hasLaw hX0 h2_meas (memLp_h2_betaMeasure ha hb)).integrable
  rw [betaAn_def, sampleMean_eq_add_fep hident hn ω, sampleSecondMoment_eq_add_fep hident hn ω,
    hm1, hm2, ← fep_sub hint1 hint2 ω]
  ring

/-- Asymptotic FEP linearization of $B_n = \overline{X_n^2} - \overline{X}_n^2$
(Section 4.2, lines 881–884):
$\sqrt{n}(B_n - \sigma^2) - \mathbb{G}_n(h_2 - 2\mu h_1) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_betaBn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (betaBn X n ω - Var[id; betaMeasure a b]) -
        fep P X n (fun x ↦ h2 x - 2 * moment id 1 (betaMeasure a b) * h1 x) ω|})
      atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (betaMeasure a b)
  let m₂ : ℝ := moment id 2 (betaMeasure a b)
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 - (v 0) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![-2 * μ, 1])) θ := by
    refine ((p1.hasFDerivAt (x := θ)).sub ((p0.hasFDerivAt (x := θ)).pow 2)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0
    (memLp_id_betaMeasure ha hb) (memLp_h2_betaMeasure ha hb) hg hε
  have hgθ : moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2 =
      Var[id; betaMeasure a b] :=
    moment_two_sub_sq_moment_one_betaMeasure ha hb
  have hfun : (fun x ↦ -2 * μ * h1 x + 1 * h2 x) =
      fun x ↦ h2 x - 2 * moment id 1 (betaMeasure a b) * h1 x := by
    ext x; dsimp [μ]; ring
  simpa only [sampleMomentVec_zero, sampleMomentVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← betaBn_def, hgθ, hfun] using hlin

/-- Asymptotic FEP linearization of $C_n = \overline{X}_n (\overline{X}_n - \overline{X_n^2})$
(Section 4.2, lines 896–910):
$\sqrt{n}(C_n - \mu(\mu - m_2)) - \mathbb{G}_n(H_2) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_betaCn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) *
        (betaCn X n ω -
          moment id 1 (betaMeasure a b) *
            (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) -
        fep P X n (betaH2 a b) ω|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (betaMeasure a b)
  let m₂ : ℝ := moment id 2 (betaMeasure a b)
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 θ := p0.hasFDerivAt (x := θ)
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p1 θ := p1.hasFDerivAt (x := θ)
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * (v 0 - v 1))
      (innerSL ℝ (WithLp.toLp 2 ![2 * μ - m₂, -μ])) θ := by
    refine (hp0.mul (hp0.sub hp1)).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0
    (memLp_id_betaMeasure ha hb) (memLp_h2_betaMeasure ha hb) hg hε
  have hfun : (fun x ↦ (2 * μ - m₂) * h1 x + -μ * h2 x) = betaH2 a b := by
    ext x; simp [μ, m₂]; ring
  simpa only [sampleMomentVec_zero, sampleMomentVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← betaCn_apply, hfun] using hlin

/-- Influence function
$H(x) = \frac{\sigma^2(2\mu - m_2) + 2\mu^2(\mu - m_2)}{\sigma^4} h_1(x) -
\frac{\sigma^2 \mu + \mu(\mu - m_2)}{\sigma^4} h_2(x)$
for $\hat{a}_n$ under $\beta(a, b)$ (Theorem 2, line 379; Section 4.2, line 929). -/
def betaH (a b x : ℝ) : ℝ :=
  let μ := moment id 1 (betaMeasure a b)
  let m₂ := moment id 2 (betaMeasure a b)
  let σSq := Var[id; betaMeasure a b]
  ((σSq * (2 * μ - m₂) + 2 * μ ^ 2 * (μ - m₂)) / σSq ^ 2) * h1 x -
    ((σSq * μ + μ * (μ - m₂)) / σSq ^ 2) * h2 x

theorem betaH_def (a b x : ℝ) :
    betaH a b x =
      ((Var[id; betaMeasure a b] *
          (2 * moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) +
        2 * moment id 1 (betaMeasure a b) ^ 2 *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * h1 x -
      ((Var[id; betaMeasure a b] * moment id 1 (betaMeasure a b) +
        moment id 1 (betaMeasure a b) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem betaH_apply (a b x : ℝ) :
    betaH a b x =
      ((Var[id; betaMeasure a b] *
          (2 * moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) +
        2 * moment id 1 (betaMeasure a b) ^ 2 *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * x -
      ((Var[id; betaMeasure a b] * moment id 1 (betaMeasure a b) +
        moment id 1 (betaMeasure a b) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * x ^ 2 := by
  rw [betaH_def, h1_apply, h2_apply]

/-- Influence function
$L(x) = \frac{\sigma^2(m_2 - 2\mu + 1) + 2\mu(1 - \mu)(\mu - m_2)}{\sigma^4} h_1(x) +
\frac{(\mu - 1)(\sigma^2 + \mu - m_2)}{\sigma^4} h_2(x)$
for $\hat{b}_n$ under $\beta(a, b)$ (Theorem 2, line 385; Section 4.2, line 952). -/
def betaL (a b x : ℝ) : ℝ :=
  let μ := moment id 1 (betaMeasure a b)
  let m₂ := moment id 2 (betaMeasure a b)
  let σSq := Var[id; betaMeasure a b]
  ((σSq * (m₂ - 2 * μ + 1) + 2 * μ * (1 - μ) * (μ - m₂)) / σSq ^ 2) * h1 x +
    ((μ - 1) * (σSq + μ - m₂) / σSq ^ 2) * h2 x

theorem betaL_def (a b x : ℝ) :
    betaL a b x =
      ((Var[id; betaMeasure a b] *
          (moment id 2 (betaMeasure a b) - 2 * moment id 1 (betaMeasure a b) + 1) +
        2 * moment id 1 (betaMeasure a b) * (1 - moment id 1 (betaMeasure a b)) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * h1 x +
      ((moment id 1 (betaMeasure a b) - 1) *
        (Var[id; betaMeasure a b] +
          moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
        Var[id; betaMeasure a b] ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem betaL_apply (a b x : ℝ) :
    betaL a b x =
      ((Var[id; betaMeasure a b] *
          (moment id 2 (betaMeasure a b) - 2 * moment id 1 (betaMeasure a b) + 1) +
        2 * moment id 1 (betaMeasure a b) * (1 - moment id 1 (betaMeasure a b)) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b))) /
        Var[id; betaMeasure a b] ^ 2) * x +
      ((moment id 1 (betaMeasure a b) - 1) *
        (Var[id; betaMeasure a b] +
          moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
        Var[id; betaMeasure a b] ^ 2) * x ^ 2 := by
  rw [betaL_def, h1_apply, h2_apply]

theorem measurable_betaH (a b : ℝ) : Measurable (betaH a b) := by
  have heq := funext (betaH_apply a b); rw [heq]; fun_prop

theorem measurable_betaL (a b : ℝ) : Measurable (betaL a b) := by
  have heq := funext (betaL_apply a b); rw [heq]; fun_prop

theorem memLp_betaH_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (betaH a b) 2 (betaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (betaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_betaMeasure ha hb
  rw [funext (betaH_def a b)]
  exact (h1_Lp.const_mul _).sub ((memLp_h2_betaMeasure ha hb).const_mul _)

theorem memLp_betaL_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (betaL a b) 2 (betaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (betaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_betaMeasure ha hb
  rw [funext (betaL_def a b)]
  exact (h1_Lp.const_mul _).add ((memLp_h2_betaMeasure ha hb).const_mul _)

/-- **Section 4.2 FEP linearization of $\hat{a}_n$ (lines 915–930)**:
$\sqrt{n}(\hat{a}_n - a) - \mathbb{G}_n(H) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_betaEstA {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (betaEstA X n ω - a) - fep P X n (betaH a b) ω|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (betaMeasure a b)
  let m₂ : ℝ := moment id 2 (betaMeasure a b)
  let σSq : ℝ := Var[id; betaMeasure a b]
  have hσ_eq : m₂ - μ ^ 2 = σSq := moment_two_sub_sq_moment_one_betaMeasure ha hb
  have hσ_pos : 0 < σSq := by
    dsimp [σSq]; rw [variance_betaMeasure ha hb]; positivity
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hden_ne : θ 1 - (θ 0) ^ 2 ≠ 0 := by
    simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, hσ_eq]; exact hσ_pos.ne'
  let c₁ : ℝ := (σSq * (2 * μ - m₂) + 2 * μ ^ 2 * (μ - m₂)) / σSq ^ 2
  let c₂ : ℝ := -((σSq * μ + μ * (μ - m₂)) / σSq ^ 2)
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 θ := p0.hasFDerivAt (x := θ)
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p1 θ := p1.hasFDerivAt (x := θ)
  have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * (v 0 - v 1))
      ((θ 0) • (p0 - p1) + (θ 0 - θ 1) • p0) θ := hp0.mul (hp0.sub hp1)
  have hden : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1 - (v 0) ^ 2)⁻¹)
      ((-((θ 1 - (θ 0) ^ 2) ^ 2)⁻¹) • (p1 - (2 • (θ 0) ^ (2 - 1)) • p0)) θ :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt θ (hp1.sub (hp0.pow 2))
  have hg : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * (v 0 - v 1) / (v 1 - (v 0) ^ 2))
      (innerSL ℝ (WithLp.toLp 2 ![c₁, c₂])) θ := by
    simp_rw [div_eq_mul_inv]
    refine (hnum.mul hden).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v
    simp [p0, p1, θ, hσ_eq, c₁, c₂]
    field_simp [hσ_pos.ne']; ring
  have hlin := tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0
    (memLp_id_betaMeasure ha hb) (memLp_h2_betaMeasure ha hb) hg hε
  have hgθ :
      moment id 1 (betaMeasure a b) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
        (moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2) = a := by
    rw [moment_one_betaMeasure ha hb, moment_two_betaMeasure ha hb]
    exact beta_recover_a ha hb
  have hfun : (fun x ↦ c₁ * h1 x + c₂ * h2 x) = betaH a b := by
    ext x; simp [c₁, c₂, μ, m₂, σSq, sub_eq_add_neg]
  simpa only [sampleMomentVec_zero, sampleMomentVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← betaEstA_def, hgθ, hfun] using hlin

/-- **Section 4.2 FEP linearization of $\hat{b}_n$ (lines 937–953)**:
$\sqrt{n}(\hat{b}_n - b) - \mathbb{G}_n(L) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_betaEstB {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (betaEstB X n ω - b) - fep P X n (betaL a b) ω|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (betaMeasure a b)
  let m₂ : ℝ := moment id 2 (betaMeasure a b)
  let σSq : ℝ := Var[id; betaMeasure a b]
  have hσ_eq : m₂ - μ ^ 2 = σSq := moment_two_sub_sq_moment_one_betaMeasure ha hb
  have hσ_pos : 0 < σSq := by
    dsimp [σSq]; rw [variance_betaMeasure ha hb]; positivity
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, m₂]
  have hden_ne : θ 1 - (θ 0) ^ 2 ≠ 0 := by
    simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, hσ_eq]; exact hσ_pos.ne'
  let d₁ : ℝ := (σSq * (m₂ - 2 * μ + 1) + 2 * μ * (1 - μ) * (μ - m₂)) / σSq ^ 2
  let d₂ : ℝ := (μ - 1) * (σSq + μ - m₂) / σSq ^ 2
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 θ := p0.hasFDerivAt (x := θ)
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p1 θ := p1.hasFDerivAt (x := θ)
  have h1mp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 1 - v 0) (0 - p0) θ :=
    (hasFDerivAt_const (1 : ℝ) θ).sub hp0
  have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 - v 0) * (v 0 - v 1))
      ((1 - θ 0) • (p0 - p1) + (θ 0 - θ 1) • (0 - p0)) θ := h1mp0.mul (hp0.sub hp1)
  have hden : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1 - (v 0) ^ 2)⁻¹)
      ((-((θ 1 - (θ 0) ^ 2) ^ 2)⁻¹) • (p1 - (2 • (θ 0) ^ (2 - 1)) • p0)) θ :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt θ (hp1.sub (hp0.pow 2))
  have hg : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 - v 0) * (v 0 - v 1) / (v 1 - (v 0) ^ 2))
      (innerSL ℝ (WithLp.toLp 2 ![d₁, d₂])) θ := by
    simp_rw [div_eq_mul_inv]
    refine (hnum.mul hden).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v
    simp [p0, p1, θ, hσ_eq, d₁, d₂]
    field_simp [hσ_pos.ne']; ring
  have hlin := tendsto_fep_linearization_of_sampleMomentVec hindep hident hX0
    (memLp_id_betaMeasure ha hb) (memLp_h2_betaMeasure ha hb) hg hε
  have hgθ :
      (1 - moment id 1 (betaMeasure a b)) *
          (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
        (moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2) = b := by
    rw [moment_one_betaMeasure ha hb, moment_two_betaMeasure ha hb]
    exact beta_recover_b ha hb
  have hfun : (fun x ↦ d₁ * h1 x + d₂ * h2 x) = betaL a b := by
    ext x; simp [d₁, d₂, μ, m₂, σSq]
  simpa only [sampleMomentVec_zero, sampleMomentVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← betaEstB_def, hgθ, hfun] using hlin

end BetaLinearization

/-! ### 4. Section 2.2: Covariance Matrix $\Sigma_\beta$, Positive Definiteness, and Theorem 2 -/

section BetaAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $2 \times 2$ asymptotic covariance matrix $\Sigma$ of Theorem 2
(`twoParamCovMatrix (betaMeasure a b) (betaH a b) (betaL a b)`, Section 2.2, lines 374–375). -/
def betaCovMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoParamCovMatrix (betaMeasure a b) (betaH a b) (betaL a b)

theorem betaCovMatrix_def (a b : ℝ) :
    betaCovMatrix a b = twoParamCovMatrix (betaMeasure a b) (betaH a b) (betaL a b) := by rfl

@[simp, grind =]
theorem betaCovMatrix_zero_zero (a b : ℝ) :
    betaCovMatrix a b 0 0 = Var[betaH a b; betaMeasure a b] :=
  twoParamCovMatrix_zero_zero _ _ _

@[simp, grind =]
theorem betaCovMatrix_zero_one (a b : ℝ) :
    betaCovMatrix a b 0 1 = cov[betaH a b, betaL a b; betaMeasure a b] :=
  twoParamCovMatrix_zero_one _ _ _

@[simp, grind =]
theorem betaCovMatrix_one_zero (a b : ℝ) :
    betaCovMatrix a b 1 0 = cov[betaL a b, betaH a b; betaMeasure a b] :=
  twoParamCovMatrix_one_zero _ _ _

@[simp, grind =]
theorem betaCovMatrix_one_one (a b : ℝ) :
    betaCovMatrix a b 1 1 = Var[betaL a b; betaMeasure a b] :=
  twoParamCovMatrix_one_one _ _ _

theorem isSymm_betaCovMatrix (a b : ℝ) : (betaCovMatrix a b).IsSymm :=
  isSymm_twoParamCovMatrix (betaMeasure a b) (betaH a b) (betaL a b)

theorem posSemidef_betaCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaCovMatrix a b).PosSemidef := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact posSemidef_twoParamCovMatrix
    (memLp_betaH_betaMeasure ha hb) (memLp_betaL_betaMeasure ha hb)

/-- For $a > 0$ and $b > 0$, the Beta asymptotic covariance matrix `betaCovMatrix a b` is
strictly positive definite. -/
theorem posDef_betaCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaCovMatrix a b).PosDef := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  let μ : ℝ := moment id 1 (betaMeasure a b)
  let m₂ : ℝ := moment id 2 (betaMeasure a b)
  let σSq : ℝ := Var[id; betaMeasure a b]
  let c₁ : ℝ := (σSq * (2 * μ - m₂) + 2 * μ ^ 2 * (μ - m₂)) / σSq ^ 2
  let c₂ : ℝ := -((σSq * μ + μ * (μ - m₂)) / σSq ^ 2)
  let d₁ : ℝ := (σSq * (m₂ - 2 * μ + 1) + 2 * μ * (1 - μ) * (μ - m₂)) / σSq ^ 2
  let d₂ : ℝ := (μ - 1) * (σSq + μ - m₂) / σSq ^ 2
  have hH_eq : betaH a b = fun x ↦ c₁ * h1 x + c₂ * h2 x := by
    ext x; simp [c₁, c₂, μ, m₂, σSq, sub_eq_add_neg]
  have hL_eq : betaL a b = fun x ↦ d₁ * h1 x + d₂ * h2 x := by
    ext x; simp [d₁, d₂, μ, m₂, σSq]
  rw [betaCovMatrix_def, hH_eq, hL_eq]
  have hsupp := support_betaMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (betaMeasure a b).support := by
    rw [hsupp]; exact ⟨le_rfl, zero_le_one⟩
  have hx2 : (1 / 2 : ℝ) ∈ (betaMeasure a b).support := by
    rw [hsupp]; constructor <;> norm_num
  have hx3 : (1 : ℝ) ∈ (betaMeasure a b).support := by
    rw [hsupp]; exact ⟨zero_le_one, le_rfl⟩
  have hσ_pos : 0 < σSq := by
    dsimp [σSq]; rw [variance_betaMeasure ha hb]; positivity
  have hgap_pos : 0 < μ - m₂ := by
    dsimp [μ, m₂]; rw [moment_one_sub_moment_two_betaMeasure ha hb]; positivity
  have hsum_pos : 0 < σSq + μ - m₂ := by linarith
  have hdet : c₁ * d₂ - c₂ * d₁ ≠ 0 := by
    have heq : c₁ * d₂ - c₂ * d₁ = -((μ - m₂) * (σSq + μ - m₂)) / σSq ^ 3 := by
      dsimp [c₁, c₂, d₁, d₂]; field_simp [hσ_pos.ne']; ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_pos hgap_pos hsum_pos).ne')
      (pow_ne_zero 3 hσ_pos.ne')
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_betaMeasure ha hb) (memLp_h2_betaMeasure ha hb)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hx1 hx2 hx3 hdet

theorem det_betaCovMatrix_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (betaCovMatrix a b).det :=
  (posDef_betaCovMatrix ha hb).det_pos

/-- **Theorem 2, Part 1 (`\label{asympt_beta_01}`, Section 2.2, lines 365–386)**:
For i.i.d. observations $X_0, X_1, \dots \sim \beta(a, b)$ ($a > 0$, $b > 0$),
$\sqrt{n}(\hat{a}_n - a, \hat{b}_n - b) \rightsquigarrow \mathcal{N}_2(0, \Sigma_\beta)$
with influence functions `betaH a b` and `betaL a b`. -/
theorem tendstoInDistribution_betaEst {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (betaCovMatrix a b)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (betaEstA X n ω - a), √(n : ℝ) * (betaEstB X n ω - b)])
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_fep_linearization hindep hident hX0
    (measurable_betaH a b) (measurable_betaL a b)
    (memLp_betaH_betaMeasure ha hb) (memLp_betaL_betaMeasure ha hb)
    (aemeasurable_betaEstA fun j ↦ (hident j).aemeasurable_fst)
    (aemeasurable_betaEstB fun j ↦ (hident j).aemeasurable_fst)
    (fun _ hε ↦ tendsto_fep_linearization_betaEstA ha hb hindep hident hX0 hε)
    (fun _ hε ↦ tendsto_fep_linearization_betaEstB ha hb hindep hident hX0 hε)
    hZ

/-- **Theorem 2, Part 2 (`\label{chisq_02gamma}`, Section 2.2, lines 388–394)**:
Under the hypotheses of Theorem 2, the omnibus chi-square statistic
$Q_n = \mathrm{omnibusChiSqStat}\ (\Sigma_\beta)\ a\ b\ \hat{a}_n\ \hat{b}_n$ converges in
distribution to $\chi_2^2$. -/
theorem tendstoInDistribution_betaOmnibusChiSq {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Q : Ω' → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (betaMeasure a b) P)
    (hQ : HasLaw Q (chiSquaredMeasure 2) P') :
    TendstoInDistribution
      (omnibusChiSqStat (betaCovMatrix a b) a b (betaEstA X) (betaEstB X))
      atTop Q (fun _ ↦ P) P' :=
  tendstoInDistribution_omnibusChiSqStat (posDef_betaCovMatrix ha hb)
    (tendstoInDistribution_betaEst ha hb hindep hident hX0
      (HasLaw.id (μ := multivariateGaussian 0 (betaCovMatrix a b))))
    (HasLaw.id (μ := multivariateGaussian 0 (betaCovMatrix a b))) hQ

/-- Active non-vacuity witness for Theorem 2 on `Measure.infinitePi` over `betaMeasure 2 3`
($a = 2 > 0$, $b = 3 > 0$), jointly verifying `PosDef`, bivariate Gaussian convergence,
standardized coordinate convergence, and omnibus $\chi_2^2$ convergence. -/
theorem exists_betaEst_and_omnibusChiSq_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      let S := betaCovMatrix 2 3
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (betaEstA X n ω - 2), √(n : ℝ) * (betaEstB X n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 S) ∧
      TendstoInDistribution (stdEstA S 2 (betaEstA X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      TendstoInDistribution (stdEstB S 3 (betaEstB X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
        TendstoInDistribution (omnibusChiSqStat S 2 3 (betaEstA X) (betaEstB X)) atTop
          (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 2)) := by
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  let ν : Measure ℝ := betaMeasure 2 3
  have : IsProbabilityMeasure ν := isProbabilityMeasureBeta h2_pos h3_pos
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
  have hS : (betaCovMatrix 2 3).PosDef := posDef_betaCovMatrix h2_pos h3_pos
  have hS00 : 0 < betaCovMatrix 2 3 0 0 := by
    have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he0
  have hS11 : 0 < betaCovMatrix 2 3 1 1 := by
    have he1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he1
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (betaCovMatrix 2 3))
      (multivariateGaussian 0 (betaCovMatrix 2 3)) := HasLaw.id
  have hclt := tendstoInDistribution_betaEst h2_pos h3_pos hindep hident hX0 hZ
  have hstdA := tendstoInDistribution_stdEstA hS.posSemidef hS00 hclt hZ HasLaw.id
  have hstdB := tendstoInDistribution_stdEstB hS.posSemidef hS11 hclt hZ HasLaw.id
  have homni := tendstoInDistribution_betaOmnibusChiSq h2_pos h3_pos hindep hident hX0 HasLaw.id
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hS, hS00, hS11, hclt, hstdA, hstdB,
    inferInstance, homni⟩

end BetaAsymptotics

/-! ### 5. Section 4.2 Denominator Sign Counterexamples (`README.md#formalization-notes` Support) -/

section BetaErrata

variable {Ω : Type*}

/-- The Section 4.2 literal printed estimator for $a$ (line 837), whose denominator reverses
`sampleSecondMoment - sampleMean ^ 2` to `sampleMean ^ 2 - sampleSecondMoment`. -/
def betaSec4PaperEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
    ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω)

theorem betaSec4PaperEstA_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstA X n ω =
      sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
        ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω) := by rfl

@[simp, grind =]
theorem betaSec4PaperEstA_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstA X n ω =
      sampleMean X n ω * (sampleMean X n ω - sampleSecondMoment X n ω) /
        ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω) := by rfl

/-- The Section 4.2 literal printed estimator for $b$ (line 843), whose denominator reverses
`sampleSecondMoment - sampleMean ^ 2` to `sampleMean ^ 2 - sampleSecondMoment`. -/
def betaSec4PaperEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
    ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω)

theorem betaSec4PaperEstB_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstB X n ω =
      (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
        ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω) := by rfl

@[simp, grind =]
theorem betaSec4PaperEstB_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstB X n ω =
      (1 - sampleMean X n ω) * (sampleMean X n ω - sampleSecondMoment X n ω) /
        ((sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω) := by rfl

theorem betaSec4PaperEstA_eq_neg_betaEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstA X n ω = -betaEstA X n ω := by
  rw [betaSec4PaperEstA_def, betaEstA_def,
    show (sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω =
      -(sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) by ring, div_neg]

theorem betaSec4PaperEstB_eq_neg_betaEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    betaSec4PaperEstB X n ω = -betaEstB X n ω := by
  rw [betaSec4PaperEstB_def, betaEstB_def,
    show (sampleMean X n ω) ^ 2 - sampleSecondMoment X n ω =
      -(sampleSecondMoment X n ω - (sampleMean X n ω) ^ 2) by ring, div_neg]

/-- At the population moments of `betaMeasure a b` ($a > 0, b > 0$), the Section 4.2 printed
denominator $\mu^2 - m_2$ is nonzero and the printed formulas evaluate to $-a \ne a$ and
$-b \ne b$. -/
theorem betaSec4Paper_population_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let μ := moment id 1 (betaMeasure a b)
    let m₂ := moment id 2 (betaMeasure a b)
    μ ^ 2 - m₂ ≠ 0 ∧
      μ * (μ - m₂) / (μ ^ 2 - m₂) = -a ∧ -a ≠ a ∧
      (1 - μ) * (μ - m₂) / (μ ^ 2 - m₂) = -b ∧ -b ≠ b := by
  dsimp only
  have hvar : moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2 =
      Var[id; betaMeasure a b] := moment_two_sub_sq_moment_one_betaMeasure ha hb
  have hvar_pos : 0 < Var[id; betaMeasure a b] := by
    rw [variance_betaMeasure ha hb]; positivity
  have hden_ne : moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b) ≠ 0 := by
    have : moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b) =
        -Var[id; betaMeasure a b] := by linarith
    rw [this]; exact neg_ne_zero.mpr hvar_pos.ne'
  have ha_eq : moment id 1 (betaMeasure a b) *
      (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
      (moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b)) = -a := by
    rw [show moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b) =
        -(moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2) by ring,
      div_neg, moment_one_betaMeasure ha hb, moment_two_betaMeasure ha hb, beta_recover_a ha hb]
  have hb_eq : (1 - moment id 1 (betaMeasure a b)) *
      (moment id 1 (betaMeasure a b) - moment id 2 (betaMeasure a b)) /
      (moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b)) = -b := by
    rw [show moment id 1 (betaMeasure a b) ^ 2 - moment id 2 (betaMeasure a b) =
        -(moment id 2 (betaMeasure a b) - moment id 1 (betaMeasure a b) ^ 2) by ring,
      div_neg, moment_one_betaMeasure ha hb, moment_two_betaMeasure ha hb, beta_recover_b ha hb]
  exact ⟨hden_ne, ha_eq, by linarith, hb_eq, by linarith⟩

/-- Concrete 2-sample counterexample in $(0, 1)$ ($X_0 = 1/4, X_1 = 3/4$): the Section 4.2
printed denominator is nonzero (`-1 / 16`), `betaSec4PaperEstA = -3 / 2 ≠ 3 / 2 = betaEstA`,
and `betaSec4PaperEstB = -3 / 2 ≠ 3 / 2 = betaEstB`. -/
theorem betaSec4PaperEst_ne_two_samples :
    let X : ℕ → Unit → ℝ := fun j _ ↦ if j = 0 then (1 / 4 : ℝ) else 3 / 4
    (∀ j, X j () ∈ Ioo (0 : ℝ) 1) ∧
    (sampleMean X 2 ()) ^ 2 - sampleSecondMoment X 2 () = -(1 / 16) ∧
    betaEstA X 2 () = 3 / 2 ∧
    betaSec4PaperEstA X 2 () = -(3 / 2) ∧
    betaSec4PaperEstA X 2 () ≠ betaEstA X 2 () ∧
    betaEstB X 2 () = 3 / 2 ∧
    betaSec4PaperEstB X 2 () = -(3 / 2) ∧
    betaSec4PaperEstB X 2 () ≠ betaEstB X 2 () := by
  dsimp only
  let X : ℕ → Unit → ℝ := fun j _ ↦ if j = 0 then (1 / 4 : ℝ) else 3 / 4
  have hmem : ∀ j, X j () ∈ Ioo (0 : ℝ) 1 := fun j ↦ by
    by_cases hj : j = 0 <;> simp only [X, hj, ↓reduceIte, mem_Ioo] <;> norm_num
  have hmean : sampleMean X 2 () = 1 / 2 := by
    rw [sampleMean_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [X]; norm_num
  have hm2 : sampleSecondMoment X 2 () = 5 / 16 := by
    rw [sampleSecondMoment_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [X]; norm_num
  have hden : (sampleMean X 2 ()) ^ 2 - sampleSecondMoment X 2 () = -(1 / 16) := by
    rw [hmean, hm2]; norm_num
  have hA : betaEstA X 2 () = 3 / 2 := by rw [betaEstA_def, hmean, hm2]; norm_num
  have hAp : betaSec4PaperEstA X 2 () = -(3 / 2) := by
    rw [betaSec4PaperEstA_eq_neg_betaEstA, hA]
  have hB : betaEstB X 2 () = 3 / 2 := by rw [betaEstB_def, hmean, hm2]; norm_num
  have hBp : betaSec4PaperEstB X 2 () = -(3 / 2) := by
    rw [betaSec4PaperEstB_eq_neg_betaEstB, hB]
  exact ⟨hmem, hden, hA, hAp, by rw [hA, hAp]; norm_num, hB, hBp, by rw [hB, hBp]; norm_num⟩

end BetaErrata

end Papers.arxiv_2112_04589

end
