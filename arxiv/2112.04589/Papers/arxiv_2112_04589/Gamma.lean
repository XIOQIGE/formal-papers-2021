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
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Support

/-!
# Gamma Law $\gamma(a, b)$: Moment Estimators, Asymptotic Normality, Omnibus Test, and Errata

This module formalizes Section 2.1 (Theorem 1 `\label{gamma_01}`, lines 269–327) and Section 4.1
(lines 758–829) of Gning, Niang, Ngom, and Lo (`arXiv:2112.04589v1`) on the canonical gamma
distribution `ProbabilityTheory.gammaMeasure a b` (`0 < a`, `0 < b`):

1. **Density, Raw Moments, and Variance (lines 273–287)**: closed-form PDF on `(0, ∞)`
   (`gammaPDFReal_of_pos`), raw moments of orders 1–4, the general $k$-th moment product formula
   (`moment_gammaMeasure_eq_prod`), variance `a / b ^ 2` (`variance_gammaMeasure`), and `L²`
   membership of `id` (`memLp_id_gammaMeasure'`) and `h2` (`memLp_h2_gammaMeasure`).
2. **Moment Equations and Estimators (lines 289–294)**: unique recovery of `(a, b)` from
   $(\mu, \sigma^2) = (a / b, a / b^2)$ (`gamma_recover_a`, `gamma_recover_b`,
   `gamma_param_eq_of_mean_variance`) and the plug-in moment estimators
   $\hat{a}_n = \overline{X}_n^2 / S_n^2$ (`gammaEstA`) and
   $\hat{b}_n = \overline{X}_n / S_n^2$ (`gammaEstB`).
3. **Section 4.1 Influence Functions and FEP Linearizations (lines 758–829)**: true influence
   functions `gammaH` and `gammaL`, equivalence to the Section 4.1 unexpanded delta-method
   derivations, simplified polynomial forms, and asymptotic functional empirical process (`fep`)
   linearizations in probability (`tendsto_fep_linearization_gammaEstA`,
   `tendsto_fep_linearization_gammaEstB`).
4. **Theorem 1 (`\label{gamma_01}`, lines 298–327)**: asymptotic covariance
   matrix `gammaCovMatrix`, positive definiteness (`posDef_gammaCovMatrix`), joint asymptotic
   normality (`tendstoInDistribution_gammaEst`), and omnibus $\chi_2^2$ convergence
   (`tendstoInDistribution_gammaOmnibusChiSq`).
5. **Theorem 1 Source Discrepancies Analysis**: literal printed influence functions `gammaPaperH`,
   `gammaProofH`, and `gammaPaperL`, coincidence when $a = b$ ($\mu = 1$), discrepancy when
   $a \ne b$, exact closed-form quadratic variance formula under `gammaMeasure a b`, positive
   definiteness of the printed matrices at $(2, 3)$ and $(1, 3)$, compiling counterexamples on
   `gammaMeasure 2 3` and `gammaMeasure 1 3`, and an active `Measure.infinitePi` non-vacuity witness
   (`exists_gammaEst_witness_and_counterexamples`).

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §2.1 (lines 271–295): `gammaPDFReal_of_pos`, `moment_gammaMeasure`, `moment_one_gammaMeasure`–
  `moment_four_gammaMeasure`, `moment_gammaMeasure_eq_prod`, `variance_gammaMeasure`,
  `gamma_recover_a`, `gamma_recover_b`, `gamma_param_eq_of_mean_variance`, `gammaEstA`,
  `gammaEstB`.
- §2.1 Theorem 1 (`\label{gamma_01}`, lines 298–327): `gammaCovMatrix`,
  `posDef_gammaCovMatrix`, `tendstoInDistribution_gammaEst`,
  `tendstoInDistribution_gammaOmnibusChiSq`.
- §4.1 (lines 795–829): `gammaH`, `gammaL`, `gammaH_eq_section4`, `gammaL_eq_section4`,
  `tendsto_fep_linearization_gammaEstA`, `tendsto_fep_linearization_gammaEstB`.
- Source-discrepancy counterexamples: `gammaPaperH`, `gammaProofH`, `gammaPaperL`,
  `variance_gammaPaperH_ne_gammaH_two_three`, `variance_gammaProofH_ne_gammaH_two_three`,
  `variance_gammaPaperL_ne_gammaL_one_three`,
  `not_tendstoInDistribution_gammaEst_paperCovMatrix_two_three`,
  `not_tendstoInDistribution_gammaEst_proofCovMatrix_two_three`,
  `not_tendstoInDistribution_gammaEst_paperCovMatrix_one_three`.

## Formalization Notes

- Line 274 prints $\Gamma(a) = \int_a^{+\infty} x^{a-1} e^{-x}\,dx$ with lower limit $a$ instead
  of $0$; formalized using `Real.Gamma`.
- Theorem 1 (line 315) prints $H$ with $\sigma^2 + 1$ and a $+$ sign before $h_2$ (`gammaPaperH`),
  and Section 4.1 (lines 825, 827) prints $\sigma^2 + 1$ with a $-$ sign (`gammaProofH`);
  Theorem 1 (line 319) prints $L$ with $\sigma^2 + 2\mu$ (`gammaPaperL`), line 812 prints
  $\sigma^2 + 2\mu h_1$, and line 818 prints leading constant $\mu / \sigma^2$ instead of
  $\mu^2 / \sigma^2 = a$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### 1. Section 2.1: Gamma PDF, Raw Moments, and Variance (lines 273–287) -/

section GammaMoments

/-- Closed-form expression for `gammaPDFReal a b x` on `(0, ∞)` (Section 2.1, line 274). -/
theorem gammaPDFReal_of_pos {a b x : ℝ} (hx : 0 < x) :
    gammaPDFReal a b x = b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) :=
  gammaPDFReal_of_nonneg hx.le

/-- The $k$-th raw moment of `gammaMeasure a b` in Gamma-quotient form. -/
theorem moment_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    moment id k (gammaMeasure a b) = Real.Gamma (a + k) / (Real.Gamma a * b ^ k) := by
  rw [moment_def]
  simpa only [Pi.pow_apply, id_eq] using integral_pow_gammaMeasure ha hb k

/-- First moment $\mathbb{E}[X] = a / b$ under `gammaMeasure a b` (Section 2.1, line 280). -/
@[simp, grind =]
theorem moment_one_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 1 (gammaMeasure a b) = a / b := by
  simpa only [moment_def, Pi.pow_apply, id_eq, pow_one] using integral_id_gammaMeasure ha hb

/-- Second raw moment $\mathbb{E}[X^2] = a(a + 1) / b^2$ under `gammaMeasure a b` (line 280). -/
@[simp, grind =]
theorem moment_two_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 2 (gammaMeasure a b) = a * (a + 1) / b ^ 2 := by
  rw [moment_def]
  simpa only [Pi.pow_apply, id_eq] using integral_sq_gammaMeasure ha hb

/-- Third raw moment $\mathbb{E}[X^3] = a(a + 1)(a + 2) / b^3$ under `gammaMeasure a b`. -/
theorem moment_three_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 3 (gammaMeasure a b) = a * (a + 1) * (a + 2) / b ^ 3 := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h := integral_pow_gammaMeasure ha hb 3
  have harg : a + (3 : ℕ) = a + 1 + 1 + 1 := by push_cast; ring
  rw [moment_def]
  have hint :
      ∫ x, (id ^ 3) x ∂gammaMeasure a b = Real.Gamma (a + (3 : ℕ)) / (Real.Gamma a * b ^ 3) := by
    simpa only [Pi.pow_apply, id_eq] using h
  rw [hint, harg,
    Real.Gamma_add_one (by positivity : a + 1 + 1 ≠ 0),
    Real.Gamma_add_one (by positivity : a + 1 ≠ 0),
    Real.Gamma_add_one ha.ne']
  field_simp [hGa, hb.ne']; ring

/-- Fourth raw moment $\mathbb{E}[X^4] = a(a + 1)(a + 2)(a + 3) / b^4$ under `gammaMeasure a b`. -/
theorem moment_four_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    moment id 4 (gammaMeasure a b) = a * (a + 1) * (a + 2) * (a + 3) / b ^ 4 := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h := integral_pow_gammaMeasure ha hb 4
  have harg : a + (4 : ℕ) = a + 1 + 1 + 1 + 1 := by push_cast; ring
  rw [moment_def]
  have hint :
      ∫ x, (id ^ 4) x ∂gammaMeasure a b = Real.Gamma (a + (4 : ℕ)) / (Real.Gamma a * b ^ 4) := by
    simpa only [Pi.pow_apply, id_eq] using h
  rw [hint, harg,
    Real.Gamma_add_one (by positivity : a + 1 + 1 + 1 ≠ 0),
    Real.Gamma_add_one (by positivity : a + 1 + 1 ≠ 0),
    Real.Gamma_add_one (by positivity : a + 1 ≠ 0),
    Real.Gamma_add_one ha.ne']
  field_simp [hGa, hb.ne']; ring

/-- General $k$-th raw moment formula for `gammaMeasure a b` ($k \ge 1$, Section 2.1, line 280):
$\mathbb{E}[X^k] = \frac{a}{b^k} \prod_{j=1}^{k-1} (a + j)$. -/
theorem moment_gammaMeasure_eq_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    moment id k (gammaMeasure a b) = a / b ^ k * ∏ j ∈ Finset.Ico 1 k, (a + (j : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [moment_one_gammaMeasure ha hb]
  | succ m hm ih =>
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hbm : b ^ m ≠ 0 := (pow_pos hb m).ne'
    have harg : a + ((m + 1 : ℕ) : ℝ) = (a + (m : ℝ)) + 1 := by push_cast; ring
    have hstep : moment id (m + 1) (gammaMeasure a b) =
        moment id m (gammaMeasure a b) * (a + (m : ℝ)) / b := by
      rw [moment_gammaMeasure ha hb (m + 1), moment_gammaMeasure ha hb m, harg,
        Real.Gamma_add_one (by positivity : a + (m : ℝ) ≠ 0), pow_succ]
      field_simp [hGa, hbm, hb.ne']
    rw [hstep, ih, Finset.prod_Ico_succ_top hm (fun j ↦ a + (j : ℝ)), pow_succ]
    field_simp [hbm, hb.ne']

/-- Variance $\mathrm{Var}(X) = a / b^2$ under `gammaMeasure a b` (Section 2.1, line 286). -/
theorem variance_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Var[id; gammaMeasure a b] = a / b ^ 2 :=
  variance_id_gammaMeasure ha hb

/-- Square-integrability of `id` under `gammaMeasure a b`. -/
theorem memLp_id_gammaMeasure' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp id 2 (gammaMeasure a b) :=
  TauCeti.Probability.memLp_id_gammaMeasure ha hb

/-- Square-integrability of $h_2(x) = x^2$ under `gammaMeasure a b`. -/
theorem memLp_h2_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp h2 2 (gammaMeasure a b) := by
  have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ h2 x ^ 2) = fun x ↦ x ^ 4 := by ext x; rw [h2_apply]; ring
  rw [heq]
  exact integrable_pow_gammaMeasure ha hb 4

end GammaMoments

/-! ### 2. Section 2.1: Moment Equations and Estimators (lines 289–294) -/

section GammaEstimators

variable {Ω : Type*}

/-- Recovery of the shape parameter $a = \mu^2 / \sigma^2$ from $\mu = a / b$ and
$\sigma^2 = a / b^2$ (Section 2.1, line 289). -/
theorem gamma_recover_a {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b) ^ 2 / (a / b ^ 2) = a := by
  field_simp [ha, hb]

/-- Recovery of the rate parameter $b = \mu / \sigma^2$ from $\mu = a / b$ and
$\sigma^2 = a / b^2$ (Section 2.1, line 289). -/
theorem gamma_recover_b {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b) / (a / b ^ 2) = b := by
  field_simp [ha, hb]

/-- Uniqueness of the Gamma parameter pair $(a, b)$ solving the moment equations
$a / b = \mu$ and $a / b^2 = \sigma^2$ (Section 2.1, lines 289–293). -/
theorem gamma_param_eq_of_mean_variance {a b μ σSq : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hμ : a / b = μ) (hσ : a / b ^ 2 = σSq) :
    a = μ ^ 2 / σSq ∧ b = μ / σSq := by
  rw [← hμ, ← hσ]
  exact ⟨(gamma_recover_a ha hb).symm, (gamma_recover_b ha hb).symm⟩

/-- Plug-in moment estimator $\hat{a}_n = \overline{X}_n^2 / S_n^2$ for the shape parameter $a$ of
$\gamma(a, b)$ (Section 2.1, line 293). -/
def gammaEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (sampleMean X n ω) ^ 2 / sampleVariance X n ω

theorem gammaEstA_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaEstA X n ω = (sampleMean X n ω) ^ 2 / sampleVariance X n ω := by rfl

@[simp, grind =]
theorem gammaEstA_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaEstA X n ω = (sampleMean X n ω) ^ 2 / sampleVariance X n ω := by rfl

/-- Plug-in moment estimator $\hat{b}_n = \overline{X}_n / S_n^2$ for the rate parameter $b$ of
$\gamma(a, b)$ (Section 2.1, line 293). -/
def gammaEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω / sampleVariance X n ω

theorem gammaEstB_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaEstB X n ω = sampleMean X n ω / sampleVariance X n ω := by rfl

@[simp, grind =]
theorem gammaEstB_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gammaEstB X n ω = sampleMean X n ω / sampleVariance X n ω := by rfl

variable [MeasurableSpace Ω]

theorem aemeasurable_gammaEstA {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (gammaEstA X n) P := by
  have heq : gammaEstA X n = fun ω ↦ (sampleMean X n ω) ^ 2 / sampleVariance X n ω :=
    funext (gammaEstA_apply X n)
  rw [heq]
  exact ((aemeasurable_sampleMean hX n).pow_const 2).div (aemeasurable_sampleVariance hX n)

theorem aemeasurable_gammaEstB {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (gammaEstB X n) P := by
  have heq : gammaEstB X n = fun ω ↦ sampleMean X n ω / sampleVariance X n ω :=
    funext (gammaEstB_apply X n)
  rw [heq]
  exact (aemeasurable_sampleMean hX n).div (aemeasurable_sampleVariance hX n)

end GammaEstimators

/-! ### 3. Section 4.1: Influence Functions and FEP Linearizations (lines 758–829) -/

section GammaLinearization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- True influence function $H(x) = \frac{2\mu(\sigma^2 + \mu^2)}{\sigma^4} h_1(x) -
\frac{\mu^2}{\sigma^4} h_2(x)$ for $\hat{a}_n = \overline{X}_n^2 / S_n^2$ under $\gamma(a, b)$
with $\mu = a / b$ and $\sigma^2 = a / b^2$ (Section 4.1, line 824). -/
def gammaH (a b x : ℝ) : ℝ :=
  (2 * (a / b) * (a / b ^ 2 + (a / b) ^ 2) / (a / b ^ 2) ^ 2) * h1 x -
    ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x

theorem gammaH_def (a b x : ℝ) :
    gammaH a b x =
      (2 * (a / b) * (a / b ^ 2 + (a / b) ^ 2) / (a / b ^ 2) ^ 2) * h1 x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem gammaH_apply (a b x : ℝ) :
    gammaH a b x =
      (2 * (a / b) * (a / b ^ 2 + (a / b) ^ 2) / (a / b ^ 2) ^ 2) * x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * x ^ 2 := by
  rw [gammaH_def, h1_apply, h2_apply]

/-- True influence function $L(x) = \frac{\sigma^2 + 2\mu^2}{\sigma^4} h_1(x) -
\frac{\mu}{\sigma^4} h_2(x)$ for $\hat{b}_n = \overline{X}_n / S_n^2$ under $\gamma(a, b)$
with $\mu = a / b$ and $\sigma^2 = a / b^2$ (Section 4.1, line 804). -/
def gammaL (a b x : ℝ) : ℝ :=
  ((a / b ^ 2 + 2 * (a / b) ^ 2) / (a / b ^ 2) ^ 2) * h1 x -
    ((a / b) / (a / b ^ 2) ^ 2) * h2 x

theorem gammaL_def (a b x : ℝ) :
    gammaL a b x =
      ((a / b ^ 2 + 2 * (a / b) ^ 2) / (a / b ^ 2) ^ 2) * h1 x -
        ((a / b) / (a / b ^ 2) ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem gammaL_apply (a b x : ℝ) :
    gammaL a b x =
      ((a / b ^ 2 + 2 * (a / b) ^ 2) / (a / b ^ 2) ^ 2) * x -
        ((a / b) / (a / b ^ 2) ^ 2) * x ^ 2 := by
  rw [gammaL_def, h1_apply, h2_apply]

/-- Algebraic equivalence of `gammaH` to the unexpanded Section 4.1 delta-method expression
$H = \frac{2\mu}{\sigma^2} h_1 - \frac{\mu^2}{\sigma^4} (h_2 - 2\mu h_1)$ (line 824). -/
theorem gammaH_eq_section4 (a b x : ℝ) :
    gammaH a b x =
      (2 * (a / b) / (a / b ^ 2)) * h1 x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * (h2 x - 2 * (a / b) * h1 x) := by
  rw [gammaH_def]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · field_simp [ha, hb]; ring

/-- Algebraic equivalence of `gammaL` to the unexpanded Section 4.1 delta-method expression
$L = \frac{1}{\sigma^2} h_1 - \frac{\mu}{\sigma^4} (h_2 - 2\mu h_1)$ (line 804). -/
theorem gammaL_eq_section4 (a b x : ℝ) :
    gammaL a b x =
      (1 / (a / b ^ 2)) * h1 x -
        ((a / b) / (a / b ^ 2) ^ 2) * (h2 x - 2 * (a / b) * h1 x) := by
  rw [gammaL_def]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · field_simp [ha, hb]; ring

/-- Simplified polynomial form of `gammaH a b x` for $a \ne 0$ and $b \ne 0$:
$H(x) = 2b(1 + a)x - b^2 x^2$. -/
theorem gammaH_eq_simplified {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    gammaH a b x = 2 * b * (1 + a) * x - b ^ 2 * x ^ 2 := by
  rw [gammaH_apply]; field_simp [ha, hb]

/-- Simplified polynomial form of `gammaL a b x` for $a \ne 0$ and $b \ne 0$:
$L(x) = \frac{b^2(1 + 2a)}{a} x - \frac{b^3}{a} x^2$. -/
theorem gammaL_eq_simplified {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    gammaL a b x = b ^ 2 * (1 + 2 * a) / a * x - b ^ 3 / a * x ^ 2 := by
  rw [gammaL_apply]; field_simp [ha, hb]

theorem measurable_gammaH (a b : ℝ) : Measurable (gammaH a b) := by
  have heq : gammaH a b = fun x ↦
      (2 * (a / b) * (a / b ^ 2 + (a / b) ^ 2) / (a / b ^ 2) ^ 2) * x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * x ^ 2 := funext (gammaH_apply a b)
  rw [heq]; fun_prop

theorem measurable_gammaL (a b : ℝ) : Measurable (gammaL a b) := by
  have heq : gammaL a b = fun x ↦
      ((a / b ^ 2 + 2 * (a / b) ^ 2) / (a / b ^ 2) ^ 2) * x -
        ((a / b) / (a / b ^ 2) ^ 2) * x ^ 2 := funext (gammaL_apply a b)
  rw [heq]; fun_prop

theorem memLp_gammaH_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaH a b) 2 (gammaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (gammaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_gammaMeasure' ha hb
  rw [funext (gammaH_def a b)]
  exact (h1_Lp.const_mul _).sub ((memLp_h2_gammaMeasure ha hb).const_mul _)

theorem memLp_gammaL_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaL a b) 2 (gammaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (gammaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_gammaMeasure' ha hb
  rw [funext (gammaL_def a b)]
  exact (h1_Lp.const_mul _).sub ((memLp_h2_gammaMeasure ha hb).const_mul _)

/-- **Section 4.1 FEP linearization of $\hat{a}_n$ (lines 815–824)**:
$\sqrt{n}(\hat{a}_n - a) - \mathbb{G}_n(H) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_gammaEstA {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (gammaEstA X n ω - a) - fep P X n (gammaH a b) ω|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (gammaMeasure a b)
  let σSq : ℝ := Var[id; gammaMeasure a b]
  have hμ : μ = a / b := moment_one_gammaMeasure ha hb
  have hσ : σSq = a / b ^ 2 := variance_gammaMeasure ha hb
  have hσ_ne : σSq ≠ 0 := by rw [hσ]; positivity
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  let α₁ : ℝ := 2 * μ / σSq
  let α₂ : ℝ := -(μ ^ 2 / σSq ^ 2)
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2)
      ((2 • (θ 0) ^ (2 - 1)) • p0) θ := (p0.hasFDerivAt (x := θ)).pow 2
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1)⁻¹)
      ((-(σSq ^ 2)⁻¹) • p1) θ :=
    (hasDerivAt_inv hσ_ne).comp_hasFDerivAt θ (p1.hasFDerivAt (x := θ))
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 / v 1)
      (innerSL ℝ (WithLp.toLp 2 ![α₁, α₂])) θ := by
    simp_rw [div_eq_mul_inv]
    refine (hp0.mul hp1).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v; simp [p0, p1, θ, α₁, α₂, div_eq_mul_inv]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb) hg hε
  have hgθ : moment id 1 (gammaMeasure a b) ^ 2 / Var[id; gammaMeasure a b] = a := by
    rw [moment_one_gammaMeasure ha hb, variance_gammaMeasure ha hb]
    exact gamma_recover_a ha.ne' hb.ne'
  have hfun :
      (fun x ↦ α₁ * h1 x + α₂ * (h2 x - 2 * moment id 1 (gammaMeasure a b) * h1 x)) =
        gammaH a b := by
    ext x; rw [gammaH_eq_section4]; simp [α₁, α₂, μ, σSq, hμ, hσ]; ring
  simpa only [sampleMeanVarVec_zero, sampleMeanVarVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← gammaEstA_def, hgθ, hfun] using hlin

/-- **Section 4.1 FEP linearization of $\hat{b}_n$ (lines 795–813)**:
$\sqrt{n}(\hat{b}_n - b) - \mathbb{G}_n(L) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_gammaEstB {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure a b) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (gammaEstB X n ω - b) - fep P X n (gammaL a b) ω|}) atTop (𝓝 0) := by
  let μ : ℝ := moment id 1 (gammaMeasure a b)
  let σSq : ℝ := Var[id; gammaMeasure a b]
  have hμ : μ = a / b := moment_one_gammaMeasure ha hb
  have hσ : σSq = a / b ^ 2 := variance_gammaMeasure ha hb
  have hσ_ne : σSq ≠ 0 := by rw [hσ]; positivity
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  let α₁ : ℝ := 1 / σSq
  let α₂ : ℝ := -(μ / σSq ^ 2)
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 θ := p0.hasFDerivAt (x := θ)
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1)⁻¹)
      ((-(σSq ^ 2)⁻¹) • p1) θ :=
    (hasDerivAt_inv hσ_ne).comp_hasFDerivAt θ (p1.hasFDerivAt (x := θ))
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 / v 1)
      (innerSL ℝ (WithLp.toLp 2 ![α₁, α₂])) θ := by
    simp_rw [div_eq_mul_inv]
    refine (hp0.mul hp1).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]
    ext v; simp [p0, p1, θ, α₁, α₂, div_eq_mul_inv]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb) hg hε
  have hgθ : moment id 1 (gammaMeasure a b) / Var[id; gammaMeasure a b] = b := by
    rw [moment_one_gammaMeasure ha hb, variance_gammaMeasure ha hb]
    exact gamma_recover_b ha.ne' hb.ne'
  have hfun :
      (fun x ↦ α₁ * h1 x + α₂ * (h2 x - 2 * moment id 1 (gammaMeasure a b) * h1 x)) =
        gammaL a b := by
    ext x; rw [gammaL_eq_section4]; simp [α₁, α₂, μ, σSq, hμ, hσ]; ring
  simpa only [sampleMeanVarVec_zero, sampleMeanVarVec_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← gammaEstB_def, hgθ, hfun] using hlin

end GammaLinearization

/-! ### 4. Section 2.1: Covariance Matrix $\Sigma_\gamma$, Positive Definiteness, and Theorem 1 -/

section GammaAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $2 \times 2$ asymptotic covariance matrix $\Sigma$ of Theorem 1
(`twoParamCovMatrix (gammaMeasure a b) (gammaH a b) (gammaL a b)`, Section 2.1, lines 308–309). -/
def gammaCovMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoParamCovMatrix (gammaMeasure a b) (gammaH a b) (gammaL a b)

theorem gammaCovMatrix_def (a b : ℝ) :
    gammaCovMatrix a b = twoParamCovMatrix (gammaMeasure a b) (gammaH a b) (gammaL a b) := by rfl

@[simp, grind =]
theorem gammaCovMatrix_zero_zero (a b : ℝ) :
    gammaCovMatrix a b 0 0 = Var[gammaH a b; gammaMeasure a b] :=
  twoParamCovMatrix_zero_zero _ _ _

@[simp, grind =]
theorem gammaCovMatrix_zero_one (a b : ℝ) :
    gammaCovMatrix a b 0 1 = cov[gammaH a b, gammaL a b; gammaMeasure a b] :=
  twoParamCovMatrix_zero_one _ _ _

@[simp, grind =]
theorem gammaCovMatrix_one_zero (a b : ℝ) :
    gammaCovMatrix a b 1 0 = cov[gammaL a b, gammaH a b; gammaMeasure a b] :=
  twoParamCovMatrix_one_zero _ _ _

@[simp, grind =]
theorem gammaCovMatrix_one_one (a b : ℝ) :
    gammaCovMatrix a b 1 1 = Var[gammaL a b; gammaMeasure a b] :=
  twoParamCovMatrix_one_one _ _ _

theorem isSymm_gammaCovMatrix (a b : ℝ) : (gammaCovMatrix a b).IsSymm :=
  isSymm_twoParamCovMatrix (gammaMeasure a b) (gammaH a b) (gammaL a b)

theorem posSemidef_gammaCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (gammaCovMatrix a b).PosSemidef := by
  have : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  exact posSemidef_twoParamCovMatrix
    (memLp_gammaH_gammaMeasure ha hb) (memLp_gammaL_gammaMeasure ha hb)

/-- For $a > 0$ and $b > 0$, the Gamma asymptotic covariance matrix `gammaCovMatrix a b` is
strictly positive definite. -/
theorem posDef_gammaCovMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (gammaCovMatrix a b).PosDef := by
  have : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  have hH_eq : gammaH a b = fun x ↦ (2 * b * (1 + a)) * h1 x + (-b ^ 2) * h2 x := by
    ext x; rw [gammaH_eq_simplified ha.ne' hb.ne' x, h1_apply, h2_apply]; ring
  have hL_eq : gammaL a b =
      fun x ↦ (b ^ 2 * (1 + 2 * a) / a) * h1 x + (-b ^ 3 / a) * h2 x := by
    ext x; rw [gammaL_eq_simplified ha.ne' hb.ne' x, h1_apply, h2_apply]; ring
  rw [gammaCovMatrix_def, hH_eq, hL_eq]
  have hsupp := support_gammaMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (gammaMeasure a b).support := by rw [hsupp]; exact Set.mem_Ici.mpr le_rfl
  have hx2 : (1 : ℝ) ∈ (gammaMeasure a b).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_one
  have hx3 : (2 : ℝ) ∈ (gammaMeasure a b).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_two
  have hdet :
      (2 * b * (1 + a)) * (-b ^ 3 / a) - (-b ^ 2) * (b ^ 2 * (1 + 2 * a) / a) ≠ 0 := by
    have heq :
        (2 * b * (1 + a)) * (-b ^ 3 / a) - (-b ^ 2) * (b ^ 2 * (1 + 2 * a) / a) =
          -b ^ 4 / a := by
      field_simp [ha.ne']; ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hb.ne')) ha.ne'
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb)
    zero_lt_one one_lt_two hx1 hx2 hx3 hdet

theorem det_gammaCovMatrix_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (gammaCovMatrix a b).det :=
  (posDef_gammaCovMatrix ha hb).det_pos

/-- **Theorem 1, Part 1 (`\label{gamma_01}`, Section 2.1, lines 298–320)**:
For i.i.d. observations $X_0, X_1, \dots \sim \gamma(a, b)$ ($a > 0$, $b > 0$),
$\sqrt{n}(\hat{a}_n - a, \hat{b}_n - b) \rightsquigarrow \mathcal{N}_2(0, \Sigma_\gamma)$
with true influence functions `gammaH a b` and `gammaL a b`. -/
theorem tendstoInDistribution_gammaEst {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure a b) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (gammaCovMatrix a b)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - a), √(n : ℝ) * (gammaEstB X n ω - b)])
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_fep_linearization hindep hident hX0
    (measurable_gammaH a b) (measurable_gammaL a b)
    (memLp_gammaH_gammaMeasure ha hb) (memLp_gammaL_gammaMeasure ha hb)
    (aemeasurable_gammaEstA fun j ↦ (hident j).aemeasurable_fst)
    (aemeasurable_gammaEstB fun j ↦ (hident j).aemeasurable_fst)
    (fun _ hε ↦ tendsto_fep_linearization_gammaEstA ha hb hindep hident hX0 hε)
    (fun _ hε ↦ tendsto_fep_linearization_gammaEstB ha hb hindep hident hX0 hε)
    hZ

/-- **Theorem 1, Part 2 (`\label{chisq_02gamma}`, Section 2.1, lines 322–327)**:
Under the hypotheses of Theorem 1, the omnibus chi-square statistic
$Q_n = \mathrm{omnibusChiSqStat}\ (\Sigma_\gamma)\ a\ b\ \hat{a}_n\ \hat{b}_n$ converges in
distribution to $\chi_2^2$. -/
theorem tendstoInDistribution_gammaOmnibusChiSq {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Q : Ω' → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure a b) P)
    (hQ : HasLaw Q (chiSquaredMeasure 2) P') :
    TendstoInDistribution
      (omnibusChiSqStat (gammaCovMatrix a b) a b (gammaEstA X) (gammaEstB X))
      atTop Q (fun _ ↦ P) P' :=
  tendstoInDistribution_omnibusChiSqStat (posDef_gammaCovMatrix ha hb)
    (tendstoInDistribution_gammaEst ha hb hindep hident hX0
      (HasLaw.id (μ := multivariateGaussian 0 (gammaCovMatrix a b))))
    (HasLaw.id (μ := multivariateGaussian 0 (gammaCovMatrix a b))) hQ

end GammaAsymptotics

/-! ### 5. Source Discrepancies Analysis and Counterexample on `gammaMeasure 2 3` -/

section GammaErrata

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The paper's literal printed formula for $H$ in Theorem 1 (Section 2.1, line 315):
$H_{\mathrm{thm}} = \frac{2\mu(\sigma^2 + 1)}{\sigma^4} h_1 + \frac{\mu^2}{\sigma^4} h_2$. -/
def gammaPaperH (a b x : ℝ) : ℝ :=
  (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * h1 x +
    ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x

theorem gammaPaperH_def (a b x : ℝ) :
    gammaPaperH a b x =
      (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * h1 x +
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem gammaPaperH_apply (a b x : ℝ) :
    gammaPaperH a b x =
      (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * x +
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * x ^ 2 := by
  rw [gammaPaperH_def, h1_apply, h2_apply]

/-- The paper's literal printed formula for $H$ at the end of Section 4.1 (line 827):
$H_{\mathrm{proof}} = \frac{2\mu(\sigma^2 + 1)}{\sigma^4} h_1 - \frac{\mu^2}{\sigma^4} h_2$. -/
def gammaProofH (a b x : ℝ) : ℝ :=
  (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * h1 x -
    ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x

theorem gammaProofH_def (a b x : ℝ) :
    gammaProofH a b x =
      (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * h1 x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem gammaProofH_apply (a b x : ℝ) :
    gammaProofH a b x =
      (2 * (a / b) * (a / b ^ 2 + 1) / (a / b ^ 2) ^ 2) * x -
        ((a / b) ^ 2 / (a / b ^ 2) ^ 2) * x ^ 2 := by
  rw [gammaProofH_def, h1_apply, h2_apply]

/-- The paper's literal printed formula for $L$ in Theorem 1 (Section 2.1, line 319):
$L_{\mathrm{thm}} = \frac{\sigma^2 + 2\mu}{\sigma^4} h_1 - \frac{\mu}{\sigma^4} h_2$. -/
def gammaPaperL (a b x : ℝ) : ℝ :=
  ((a / b ^ 2 + 2 * (a / b)) / (a / b ^ 2) ^ 2) * h1 x -
    ((a / b) / (a / b ^ 2) ^ 2) * h2 x

theorem gammaPaperL_def (a b x : ℝ) :
    gammaPaperL a b x =
      ((a / b ^ 2 + 2 * (a / b)) / (a / b ^ 2) ^ 2) * h1 x -
        ((a / b) / (a / b ^ 2) ^ 2) * h2 x := by rfl

@[simp, grind =]
theorem gammaPaperL_apply (a b x : ℝ) :
    gammaPaperL a b x =
      ((a / b ^ 2 + 2 * (a / b)) / (a / b ^ 2) ^ 2) * x -
        ((a / b) / (a / b ^ 2) ^ 2) * x ^ 2 := by
  rw [gammaPaperL_def, h1_apply, h2_apply]

/-- When $a = b \ne 0$ (so $\mu = a / b = 1$), `gammaProofH a a` coincides with the true influence
function `gammaH a a`. -/
theorem gammaProofH_eq_gammaH_of_eq {a : ℝ} (ha : a ≠ 0) :
    gammaProofH a a = gammaH a a := by
  ext x; simp [div_self ha]

/-- When $a = b \ne 0$ (so $\mu = a / b = 1$), `gammaPaperL a a` coincides with the true influence
function `gammaL a a`. -/
theorem gammaPaperL_eq_gammaL_of_eq {a : ℝ} (ha : a ≠ 0) :
    gammaPaperL a a = gammaL a a := by
  ext x; simp [div_self ha]

/-- Whenever $a \ne b$ ($a > 0, b > 0$), `gammaProofH a b 1 ≠ gammaH a b 1`. -/
theorem gammaProofH_ne_gammaH_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    gammaProofH a b 1 ≠ gammaH a b 1 := by
  intro heq
  have hdiff : gammaProofH a b 1 - gammaH a b 1 = 2 * b * (b ^ 2 - a ^ 2) / a := by
    rw [gammaProofH_apply, gammaH_apply]
    field_simp [ha.ne', hb.ne']; ring
  rw [heq, sub_self] at hdiff
  have hba : b ^ 2 - a ^ 2 = 0 := by
    have hmul : 2 * b * (b ^ 2 - a ^ 2) = 0 := (div_eq_zero_iff.mp hdiff.symm).resolve_right ha.ne'
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hsq : a ^ 2 = b ^ 2 := by linarith
  exact hab ((sq_eq_sq₀ ha.le hb.le).mp hsq)

/-- Whenever $a \ne b$ ($a > 0, b > 0$), `gammaPaperL a b 1 ≠ gammaL a b 1`. -/
theorem gammaPaperL_ne_gammaL_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    gammaPaperL a b 1 ≠ gammaL a b 1 := by
  intro heq
  have hdiff : gammaPaperL a b 1 - gammaL a b 1 = 2 * b ^ 2 * (b - a) / a := by
    rw [gammaPaperL_apply, gammaL_apply]
    field_simp [ha.ne', hb.ne']; ring
  rw [heq, sub_self] at hdiff
  have hba : b - a = 0 := by
    have hmul : 2 * b ^ 2 * (b - a) = 0 := (div_eq_zero_iff.mp hdiff.symm).resolve_right ha.ne'
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  exact hab (by linarith)

/-- Exact closed-form variance of any quadratic observable $g(x) = c_1 x + c_2 x^2$ under
`gammaMeasure a b` ($a > 0$, $b > 0$). -/
theorem variance_quadratic_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c₁ c₂ : ℝ) :
    Var[fun x ↦ c₁ * x + c₂ * x ^ 2; gammaMeasure a b] =
      c₁ ^ 2 * (a / b ^ 2) + 4 * c₁ * c₂ * (a * (a + 1) / b ^ 3) +
        2 * c₂ ^ 2 * (a * (a + 1) * (2 * a + 3) / b ^ 4) := by
  have : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  have hLp2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gammaMeasure a b) := by
    rw [show (fun x : ℝ ↦ x ^ 2) = h2 from funext fun x ↦ (h2_apply x).symm]
    exact memLp_h2_gammaMeasure ha hb
  have hLp : MemLp (fun x ↦ c₁ * x + c₂ * x ^ 2) 2 (gammaMeasure a b) :=
    ((memLp_id_gammaMeasure' ha hb).const_mul c₁).add (hLp2.const_mul c₂)
  rw [variance_eq_sub hLp]
  have hint1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure a b) := by
    simpa using integrable_pow_gammaMeasure ha hb 1
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure a b) :=
    integrable_pow_gammaMeasure ha hb 2
  have hint3 : Integrable (fun x : ℝ ↦ x ^ 3) (gammaMeasure a b) :=
    integrable_pow_gammaMeasure ha hb 3
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (gammaMeasure a b) :=
    integrable_pow_gammaMeasure ha hb 4
  have hint23 : Integrable (fun x : ℝ ↦ c₁ ^ 2 * x ^ 2 + 2 * c₁ * c₂ * x ^ 3)
      (gammaMeasure a b) :=
    (hint2.const_mul (c₁ ^ 2)).add (hint3.const_mul (2 * c₁ * c₂))
  have hmean :
      ∫ x, (c₁ * x + c₂ * x ^ 2) ∂gammaMeasure a b =
        c₁ * (a / b) + c₂ * (a * (a + 1) / b ^ 2) := by
    rw [integral_add (hint1.const_mul c₁) (hint2.const_mul c₂),
      integral_const_mul, integral_const_mul,
      integral_id_gammaMeasure ha hb, integral_sq_gammaMeasure ha hb]
  have hsq_eq :
      (fun x : ℝ ↦ (c₁ * x + c₂ * x ^ 2) ^ 2) =
        fun x ↦ (c₁ ^ 2 * x ^ 2 + 2 * c₁ * c₂ * x ^ 3) + c₂ ^ 2 * x ^ 4 := by
    ext x; ring
  have hm3 : (∫ x, x ^ 3 ∂gammaMeasure a b) = moment id 3 (gammaMeasure a b) := by
    rw [moment_def]; rfl
  have hm4 : (∫ x, x ^ 4 ∂gammaMeasure a b) = moment id 4 (gammaMeasure a b) := by
    rw [moment_def]; rfl
  have hsq_int :
      ∫ x, (c₁ * x + c₂ * x ^ 2) ^ 2 ∂gammaMeasure a b =
        c₁ ^ 2 * (a * (a + 1) / b ^ 2) +
          2 * c₁ * c₂ * (a * (a + 1) * (a + 2) / b ^ 3) +
          c₂ ^ 2 * (a * (a + 1) * (a + 2) * (a + 3) / b ^ 4) := by
    rw [hsq_eq,
      integral_add hint23 (hint4.const_mul (c₂ ^ 2)),
      integral_add (hint2.const_mul (c₁ ^ 2)) (hint3.const_mul (2 * c₁ * c₂)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sq_gammaMeasure ha hb,
      hm3, moment_three_gammaMeasure ha hb,
      hm4, moment_four_gammaMeasure ha hb]
  simp only [Pi.pow_apply]
  rw [hsq_int, hmean]
  field_simp [hb.ne']; ring

/-- Exact asymptotic variance $\mathrm{Var}_{\gamma(2, 3)}(H) = 12$ for the true influence function
at the paper's simulation parameters $(a, b) = (2, 3)$ (Table 1 & Table 2a). -/
theorem variance_gammaH_two_three :
    Var[gammaH 2 3; gammaMeasure 2 3] = 12 := by
  have heq : gammaH 2 3 = fun x ↦ (18 : ℝ) * x + (-9 : ℝ) * x ^ 2 := by
    ext x; rw [gammaH_apply]; norm_num; ring
  rw [heq, variance_quadratic_gammaMeasure zero_lt_two (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Exact variance $\mathrm{Var}_{\gamma(2, 3)}(H_{\mathrm{thm}}) = 590$ for the Theorem 1 printed
formula `gammaPaperH 2 3`. -/
theorem variance_gammaPaperH_two_three :
    Var[gammaPaperH 2 3; gammaMeasure 2 3] = 590 := by
  have heq : gammaPaperH 2 3 = fun x ↦ (33 : ℝ) * x + (9 : ℝ) * x ^ 2 := by
    ext x; rw [gammaPaperH_apply]; norm_num
  rw [heq, variance_quadratic_gammaMeasure zero_lt_two (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Exact variance $\mathrm{Var}_{\gamma(2, 3)}(H_{\mathrm{proof}}) = 62$ for the Section 4.1
printed formula `gammaProofH 2 3`. -/
theorem variance_gammaProofH_two_three :
    Var[gammaProofH 2 3; gammaMeasure 2 3] = 62 := by
  have heq : gammaProofH 2 3 = fun x ↦ (33 : ℝ) * x + (-9 : ℝ) * x ^ 2 := by
    ext x; rw [gammaProofH_apply]; norm_num; ring
  rw [heq, variance_quadratic_gammaMeasure zero_lt_two (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- At $(a, b) = (2, 3)$, the Theorem 1 printed formula `gammaPaperH` gives asymptotic variance
$590 \ne 12 = \mathrm{Var}_{\gamma(2, 3)}(H)$. -/
theorem variance_gammaPaperH_ne_gammaH_two_three :
    Var[gammaPaperH 2 3; gammaMeasure 2 3] ≠ Var[gammaH 2 3; gammaMeasure 2 3] := by
  rw [variance_gammaPaperH_two_three, variance_gammaH_two_three]; norm_num

/-- At $(a, b) = (2, 3)$, the Section 4.1 printed formula `gammaProofH` gives asymptotic variance
$62 \ne 12 = \mathrm{Var}_{\gamma(2, 3)}(H)$. -/
theorem variance_gammaProofH_ne_gammaH_two_three :
    Var[gammaProofH 2 3; gammaMeasure 2 3] ≠ Var[gammaH 2 3; gammaMeasure 2 3] := by
  rw [variance_gammaProofH_two_three, variance_gammaH_two_three]; norm_num

/-- Exact asymptotic variance $\mathrm{Var}_{\gamma(2, 3)}(L) = 63 / 2$ for the true influence
function `gammaL 2 3` at $(a, b) = (2, 3)$. -/
theorem variance_gammaL_two_three :
    Var[gammaL 2 3; gammaMeasure 2 3] = 63 / 2 := by
  have heq : gammaL 2 3 = fun x ↦ (45 / 2 : ℝ) * x + (-27 / 2 : ℝ) * x ^ 2 := by
    ext x; rw [gammaL_apply]; norm_num; ring
  rw [heq, variance_quadratic_gammaMeasure zero_lt_two (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Exact variance $\mathrm{Var}_{\gamma(2, 3)}(L_{\mathrm{thm}}) = 63 / 2$ for `gammaPaperL 2 3`
(at $b = a + 1$, the linear coefficients $45/2$ and $63/2$ lie symmetrically across the vertex
$27$ of the quadratic variance parabola in $d_1$). -/
theorem variance_gammaPaperL_two_three :
    Var[gammaPaperL 2 3; gammaMeasure 2 3] = 63 / 2 := by
  have heq : gammaPaperL 2 3 = fun x ↦ (63 / 2 : ℝ) * x + (-27 / 2 : ℝ) * x ^ 2 := by
    ext x; rw [gammaPaperL_apply]; norm_num; ring
  rw [heq, variance_quadratic_gammaMeasure zero_lt_two (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- At $(a, b) = (1, 3)$, the Theorem 1 printed formula `gammaPaperL` gives asymptotic variance
$117 \ne 45 = \mathrm{Var}_{\gamma(1, 3)}(L)$. -/
theorem variance_gammaPaperL_ne_gammaL_one_three :
    Var[gammaPaperL 1 3; gammaMeasure 1 3] ≠ Var[gammaL 1 3; gammaMeasure 1 3] := by
  have h1 : gammaPaperL 1 3 = fun x ↦ (63 : ℝ) * x + (-27 : ℝ) * x ^ 2 := by
    ext x; rw [gammaPaperL_apply]; norm_num; ring
  have h2' : gammaL 1 3 = fun x ↦ (27 : ℝ) * x + (-27 : ℝ) * x ^ 2 := by
    ext x; rw [gammaL_apply]; norm_num; ring
  rw [h1, h2', variance_quadratic_gammaMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3),
    variance_quadratic_gammaMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)]
  norm_num

private lemma memLp_gammaPaperH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaPaperH a b) 2 (gammaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (gammaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_gammaMeasure' ha hb
  rw [funext (gammaPaperH_def a b)]
  exact (h1_Lp.const_mul _).add ((memLp_h2_gammaMeasure ha hb).const_mul _)

private lemma memLp_gammaProofH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaProofH a b) 2 (gammaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (gammaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_gammaMeasure' ha hb
  rw [funext (gammaProofH_def a b)]
  exact (h1_Lp.const_mul _).sub ((memLp_h2_gammaMeasure ha hb).const_mul _)

private lemma memLp_gammaPaperL {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaPaperL a b) 2 (gammaMeasure a b) := by
  have h1_Lp : MemLp h1 2 (gammaMeasure a b) := by
    rw [funext h1_apply]; exact memLp_id_gammaMeasure' ha hb
  rw [funext (gammaPaperL_def a b)]
  exact (h1_Lp.const_mul _).sub ((memLp_h2_gammaMeasure ha hb).const_mul _)

/-- Strict positive definiteness of the literal Theorem 1 printed covariance matrix
`twoParamCovMatrix (gammaMeasure 2 3) (gammaPaperH 2 3) (gammaPaperL 2 3)` at `(2, 3)`. -/
theorem posDef_gammaPaperCovMatrix_two_three :
    (twoParamCovMatrix (gammaMeasure 2 3) (gammaPaperH 2 3) (gammaPaperL 2 3)).PosDef := by
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (0 : ℝ) < 3 := by norm_num
  have : IsProbabilityMeasure (gammaMeasure 2 3) := isProbabilityMeasure_gammaMeasure ha hb
  have hH : gammaPaperH 2 3 = fun x ↦ (33 : ℝ) * h1 x + (9 : ℝ) * h2 x := by
    ext x; rw [gammaPaperH_def]; norm_num
  have hL : gammaPaperL 2 3 = fun x ↦ (63 / 2 : ℝ) * h1 x + (-27 / 2 : ℝ) * h2 x := by
    ext x; rw [gammaPaperL_def]; norm_num; ring
  have hsupp := support_gammaMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (gammaMeasure 2 3).support := by rw [hsupp]; exact Set.mem_Ici.mpr le_rfl
  have hx2 : (1 : ℝ) ∈ (gammaMeasure 2 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_one
  have hx3 : (2 : ℝ) ∈ (gammaMeasure 2 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_two
  rw [hH, hL]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb)
    zero_lt_one one_lt_two hx1 hx2 hx3 (by norm_num)

/-- Strict positive definiteness of the Section 4.1 printed covariance matrix
`twoParamCovMatrix (gammaMeasure 2 3) (gammaProofH 2 3) (gammaPaperL 2 3)` at `(2, 3)`. -/
theorem posDef_gammaProofCovMatrix_two_three :
    (twoParamCovMatrix (gammaMeasure 2 3) (gammaProofH 2 3) (gammaPaperL 2 3)).PosDef := by
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (0 : ℝ) < 3 := by norm_num
  have : IsProbabilityMeasure (gammaMeasure 2 3) := isProbabilityMeasure_gammaMeasure ha hb
  have hH : gammaProofH 2 3 = fun x ↦ (33 : ℝ) * h1 x + (-9 : ℝ) * h2 x := by
    ext x; rw [gammaProofH_def]; norm_num; ring
  have hL : gammaPaperL 2 3 = fun x ↦ (63 / 2 : ℝ) * h1 x + (-27 / 2 : ℝ) * h2 x := by
    ext x; rw [gammaPaperL_def]; norm_num; ring
  have hsupp := support_gammaMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (gammaMeasure 2 3).support := by rw [hsupp]; exact Set.mem_Ici.mpr le_rfl
  have hx2 : (1 : ℝ) ∈ (gammaMeasure 2 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_one
  have hx3 : (2 : ℝ) ∈ (gammaMeasure 2 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_two
  rw [hH, hL]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb)
    zero_lt_one one_lt_two hx1 hx2 hx3 (by norm_num)

/-- Strict positive definiteness of the literal Theorem 1 printed covariance matrix
`twoParamCovMatrix (gammaMeasure 1 3) (gammaPaperH 1 3) (gammaPaperL 1 3)` at `(1, 3)`. -/
theorem posDef_gammaPaperCovMatrix_one_three :
    (twoParamCovMatrix (gammaMeasure 1 3) (gammaPaperH 1 3) (gammaPaperL 1 3)).PosDef := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 3 := by norm_num
  have : IsProbabilityMeasure (gammaMeasure 1 3) := isProbabilityMeasure_gammaMeasure ha hb
  have hH : gammaPaperH 1 3 = fun x ↦ (60 : ℝ) * h1 x + (9 : ℝ) * h2 x := by
    ext x; rw [gammaPaperH_def]; norm_num
  have hL : gammaPaperL 1 3 = fun x ↦ (63 : ℝ) * h1 x + (-27 : ℝ) * h2 x := by
    ext x; rw [gammaPaperL_def]; norm_num; ring
  have hsupp := support_gammaMeasure ha hb
  have hx1 : (0 : ℝ) ∈ (gammaMeasure 1 3).support := by rw [hsupp]; exact Set.mem_Ici.mpr le_rfl
  have hx2 : (1 : ℝ) ∈ (gammaMeasure 1 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_one
  have hx3 : (2 : ℝ) ∈ (gammaMeasure 1 3).support := by
    rw [hsupp]; exact Set.mem_Ici.mpr zero_le_two
  rw [hH, hL]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_gammaMeasure' ha hb) (memLp_h2_gammaMeasure ha hb)
    zero_lt_one one_lt_two hx1 hx2 hx3 (by norm_num)

private lemma not_tendstoInDistribution_gammaEst_of_variance_ne
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {H' L' : ℝ → ℝ} {Z' : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (i : Fin 2)
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure a b) P)
    (hH'_Lp : MemLp H' 2 (gammaMeasure a b)) (hL'_Lp : MemLp L' 2 (gammaMeasure a b))
    (hvar_ne : Var[![H', L'] i; gammaMeasure a b] ≠
      Var[![gammaH a b, gammaL a b] i; gammaMeasure a b])
    (hZ' : HasLaw Z' (multivariateGaussian 0 (twoParamCovMatrix (gammaMeasure a b) H' L')) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - a), √(n : ℝ) * (gammaEstB X n ω - b)])
      atTop Z' (fun _ ↦ P) P' := by
  intro hbad
  have : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  have hS_true : (gammaCovMatrix a b).PosSemidef := posSemidef_gammaCovMatrix ha hb
  have hS' : (twoParamCovMatrix (gammaMeasure a b) H' L').PosSemidef :=
    posSemidef_twoParamCovMatrix hH'_Lp hL'_Lp
  have htrue := tendstoInDistribution_gammaEst ha hb hindep hident hX0
    (HasLaw.id (μ := multivariateGaussian 0 (gammaCovMatrix a b)))
  have hmap_eq := tendstoInDistribution_unique _ htrue hbad
  rw [Measure.map_id, hZ'.map_eq] at hmap_eq
  have hvar_eq :
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i; multivariateGaussian 0 (gammaCovMatrix a b)] =
        Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i;
          multivariateGaussian 0 (twoParamCovMatrix (gammaMeasure a b) H' L')] := by
    rw [hmap_eq]
  rw [variance_eval_multivariateGaussian hS_true i,
    variance_eval_multivariateGaussian hS' i] at hvar_eq
  fin_cases i
  · exact hvar_ne
      (by simpa [gammaCovMatrix_zero_zero, twoParamCovMatrix_zero_zero] using hvar_eq.symm)
  · exact hvar_ne
      (by simpa [gammaCovMatrix_one_one, twoParamCovMatrix_one_one] using hvar_eq.symm)

/-- **Counterexample to the literal printed covariance matrix in Theorem 1 on `gammaMeasure 2 3`**:
for i.i.d. observations $X_0, X_1, \dots \sim \gamma(2, 3)$, the rescaled moment estimators
$\sqrt{n}(\hat{a}_n - 2, \hat{b}_n - 3)$ do **not** converge in distribution to
$\mathcal{N}_2(0, \Sigma_{\mathrm{paper}})$ formed from `gammaPaperH 2 3` and `gammaPaperL 2 3`. -/
theorem not_tendstoInDistribution_gammaEst_paperCovMatrix_two_three
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z_paper : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure 2 3) P)
    (hZ_paper : HasLaw Z_paper
      (multivariateGaussian 0
        (twoParamCovMatrix (gammaMeasure 2 3) (gammaPaperH 2 3) (gammaPaperL 2 3))) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
      atTop Z_paper (fun _ ↦ P) P' :=
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (0 : ℝ) < 3 := by norm_num
  not_tendstoInDistribution_gammaEst_of_variance_ne ha hb 0 hindep hident hX0
    (memLp_gammaPaperH ha hb) (memLp_gammaPaperL ha hb)
    variance_gammaPaperH_ne_gammaH_two_three hZ_paper

/-- **Counterexample to the Section 4.1 proof covariance matrix on `gammaMeasure 2 3`**:
for i.i.d. observations $X_0, X_1, \dots \sim \gamma(2, 3)$, the rescaled moment estimators
$\sqrt{n}(\hat{a}_n - 2, \hat{b}_n - 3)$ also do **not** converge in distribution to
$\mathcal{N}_2(0, \Sigma_{\mathrm{proof}})$ formed from `gammaProofH 2 3` and `gammaPaperL 2 3`. -/
theorem not_tendstoInDistribution_gammaEst_proofCovMatrix_two_three
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z_proof : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure 2 3) P)
    (hZ_proof : HasLaw Z_proof
      (multivariateGaussian 0
        (twoParamCovMatrix (gammaMeasure 2 3) (gammaProofH 2 3) (gammaPaperL 2 3))) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
      atTop Z_proof (fun _ ↦ P) P' :=
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hb : (0 : ℝ) < 3 := by norm_num
  not_tendstoInDistribution_gammaEst_of_variance_ne ha hb 0 hindep hident hX0
    (memLp_gammaProofH ha hb) (memLp_gammaPaperL ha hb)
    variance_gammaProofH_ne_gammaH_two_three hZ_proof

/-- **Counterexample to the second coordinate $L$ in Theorem 1 on `gammaMeasure 1 3`**:
for i.i.d. observations $X_0, X_1, \dots \sim \gamma(1, 3)$,
$\sqrt{n}(\hat{a}_n - 1, \hat{b}_n - 3)$ does **not** converge in distribution to
$\mathcal{N}_2(0, \Sigma_{\mathrm{paper}})$ formed from `gammaPaperH 1 3` and `gammaPaperL 1 3`
(second-coordinate asymptotic variance $117 \ne 45$). -/
theorem not_tendstoInDistribution_gammaEst_paperCovMatrix_one_three
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z_paper : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (gammaMeasure 1 3) P)
    (hZ_paper : HasLaw Z_paper
      (multivariateGaussian 0
        (twoParamCovMatrix (gammaMeasure 1 3) (gammaPaperH 1 3) (gammaPaperL 1 3))) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 1), √(n : ℝ) * (gammaEstB X n ω - 3)])
      atTop Z_paper (fun _ ↦ P) P' :=
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 3 := by norm_num
  not_tendstoInDistribution_gammaEst_of_variance_ne ha hb 1 hindep hident hX0
    (memLp_gammaPaperH ha hb) (memLp_gammaPaperL ha hb)
    variance_gammaPaperL_ne_gammaL_one_three hZ_paper

/-- Active non-vacuity witness for Theorem 1 (on `Measure.infinitePi` over `gammaMeasure 2 3`) and
for the `(2, 3)` and `(1, 3)` source-errata counterexamples on genuine i.i.d. probability spaces. -/
theorem exists_gammaEst_witness_and_counterexamples :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      let S := gammaCovMatrix 2 3
      let Sp := twoParamCovMatrix (gammaMeasure 2 3) (gammaPaperH 2 3) (gammaPaperL 2 3)
      let Sq := twoParamCovMatrix (gammaMeasure 2 3) (gammaProofH 2 3) (gammaPaperL 2 3)
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧ Sp.PosDef ∧ Sq.PosDef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 S) ∧
      TendstoInDistribution (stdEstA S 2 (gammaEstA X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      TendstoInDistribution (stdEstB S 3 (gammaEstB X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
        TendstoInDistribution (omnibusChiSqStat S 2 3 (gammaEstA X) (gammaEstB X)) atTop
          (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 2)) ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 Sp) ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 Sq)) ∧
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (X₁ : ℕ → Ω₁ → ℝ),
      let Sp₁ := twoParamCovMatrix (gammaMeasure 1 3) (gammaPaperH 1 3) (gammaPaperL 1 3)
      Sp₁.PosDef ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X₁ n ω - 1), √(n : ℝ) * (gammaEstB X₁ n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P₁) (multivariateGaussian 0 Sp₁)) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hpart1 :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ),
        let S := gammaCovMatrix 2 3
        let Sp := twoParamCovMatrix (gammaMeasure 2 3) (gammaPaperH 2 3) (gammaPaperL 2 3)
        let Sq := twoParamCovMatrix (gammaMeasure 2 3) (gammaProofH 2 3) (gammaPaperL 2 3)
        S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧ Sp.PosDef ∧ Sq.PosDef ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ P) (multivariateGaussian 0 S) ∧
        TendstoInDistribution (stdEstA S 2 (gammaEstA X)) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (gaussianReal 0 1) ∧
        TendstoInDistribution (stdEstB S 3 (gammaEstB X)) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (gaussianReal 0 1) ∧
        (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
          TendstoInDistribution (omnibusChiSqStat S 2 3 (gammaEstA X) (gammaEstB X)) atTop
            (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 2)) ∧
        ¬ TendstoInDistribution
          (fun (n : ℕ) ω ↦
            WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ P) (multivariateGaussian 0 Sp) ∧
        ¬ TendstoInDistribution
          (fun (n : ℕ) ω ↦
            WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X n ω - 2), √(n : ℝ) * (gammaEstB X n ω - 3)])
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ P) (multivariateGaussian 0 Sq) := by
    let ν : Measure ℝ := gammaMeasure 2 3
    have : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure h2 h3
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
    have hS : (gammaCovMatrix 2 3).PosDef := posDef_gammaCovMatrix h2 h3
    have hS00 : 0 < gammaCovMatrix 2 3 0 0 := by
      have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he0
    have hS11 : 0 < gammaCovMatrix 2 3 1 1 := by
      have he1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he1
    have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (multivariateGaussian 0 (gammaCovMatrix 2 3))
        (multivariateGaussian 0 (gammaCovMatrix 2 3)) := HasLaw.id
    have hclt := tendstoInDistribution_gammaEst h2 h3 hindep hident hX0 hZ
    have hstdA := tendstoInDistribution_stdEstA hS.posSemidef hS00 hclt hZ HasLaw.id
    have hstdB := tendstoInDistribution_stdEstB hS.posSemidef hS11 hclt hZ HasLaw.id
    have homni := tendstoInDistribution_gammaOmnibusChiSq h2 h3 hindep hident hX0 HasLaw.id
    have hce_paper := not_tendstoInDistribution_gammaEst_paperCovMatrix_two_three
      hindep hident hX0 HasLaw.id
    have hce_proof := not_tendstoInDistribution_gammaEst_proofCovMatrix_two_three
      hindep hident hX0 HasLaw.id
    exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hS, hS00, hS11,
      posDef_gammaPaperCovMatrix_two_three, posDef_gammaProofCovMatrix_two_three,
      hclt, hstdA, hstdB, ⟨inferInstance, homni⟩, hce_paper, hce_proof⟩
  have hpart2 :
      ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
        (X₁ : ℕ → Ω₁ → ℝ),
        let Sp₁ := twoParamCovMatrix (gammaMeasure 1 3) (gammaPaperH 1 3) (gammaPaperL 1 3)
        Sp₁.PosDef ∧
        ¬ TendstoInDistribution
          (fun (n : ℕ) ω ↦
            WithLp.toLp 2 ![√(n : ℝ) * (gammaEstA X₁ n ω - 1), √(n : ℝ) * (gammaEstB X₁ n ω - 3)])
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ P₁) (multivariateGaussian 0 Sp₁) := by
    let ν₁ : Measure ℝ := gammaMeasure 1 3
    have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_gammaMeasure h1 h3
    let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₁)
    let X₁ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    have hindep₁ : iIndepFun X₁ P₁ := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
    have hmp₁ (i : ℕ) : MeasurePreserving (X₁ i) P₁ ν₁ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₁) i
    have hX0₁ : HasLaw (X₁ 0) ν₁ P₁ := ⟨(measurable_pi_apply 0).aemeasurable, (hmp₁ 0).map_eq⟩
    have hident₁ (i : ℕ) : IdentDistrib (X₁ i) (X₁ 0) P₁ P₁ :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (hmp₁ i).map_eq.trans (hmp₁ 0).map_eq.symm⟩
    exact ⟨ℕ → ℝ, inferInstance, P₁, inferInstance, X₁,
      posDef_gammaPaperCovMatrix_one_three,
      not_tendstoInDistribution_gammaEst_paperCovMatrix_one_three hindep₁ hident₁ hX0₁ HasLaw.id⟩
  exact ⟨hpart1, hpart2⟩

end GammaErrata

end Papers.arxiv_2112_04589

end
