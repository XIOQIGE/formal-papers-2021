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
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Section 2.3 & Section 4.3: Uniform Law Moment Estimators and Omnibus Chi-Square Test

This module formalizes Section 2.3 (Theorem 3, lines 396–460) and its
proof in Section 4.3 (lines 955–1004) from Gning, Niang, Ngom, and Lo (`arXiv:2112.04589v1`) on the
canonical uniform distribution carrier `TauCeti.Probability.uniformMeasure a b`:

1. **Density, Moments, and Variance (lines 400–414)**: real density `uniformPDFReal a b x` on
   `Set.Ioc a b`, first moment $\mu = \frac{a + b}{2}$, variance $\sigma^2 = \frac{(b - a)^2}{12}$,
   second moment $m_2 = \frac{a^2 + a b + b^2}{3}$, and $L^2$ membership for `id` and `h2`.
2. **Moment Equations and Estimators (lines 416–422)**: scaling constant
   $\lambda = \sqrt{12} / 2 = \sqrt{3}$, exact parameter recovery
   $(\mu - \lambda \sigma, \mu + \lambda \sigma) = (a, b)$, and plug-in moment estimators
   `uniformEstA` ($\hat{a}_n$) and `uniformEstB` ($\hat{b}_n$).
3. **Section 4.3 Influence Functions and FEP Linearizations (lines 955–1004)**: delta-method FEP
   expansion of $\sqrt{S_n^2}$, influence functions `uniformH` ($H$) and `uniformL` ($L$), and
   in-probability FEP linearizations of $\sqrt{n}(\hat{a}_n - a)$ and $\sqrt{n}(\hat{b}_n - b)$.
4. **Asymptotic Covariance Matrix and Theorem 3 (`\label{asympt_Uniform_01}`, lines 427–460)**:
   covariance matrix `uniformCovMatrix`, strict positive definiteness via 3-point support on
   `Set.Icc a b`, bivariate Gaussian convergence `tendstoInDistribution_uniformEst` (proved under
   the general domain $a < b$, strictly generalizing Section 2.3's stated header $0 < a < b$),
   omnibus $\chi_2^2$ convergence `tendstoInDistribution_uniformOmnibusChiSq`, and an active
   `Measure.infinitePi` non-vacuity witness on `uniformMeasure 1 3`.

## Source correspondence

From `2021_11_21_moment_estimator_gningNiang_Lo.tex`:

- §2.3 (lines 396–423): `uniformPDFReal_eq_one_div`, `moment_one_uniformMeasure`,
  `variance_uniformMeasure`, `moment_two_uniformMeasure`, `uniformLambda`,
  `uniform_a_eq_of_moments`, `uniform_b_eq_of_moments`, `uniform_param_recovery`,
  `uniformEstA`, `uniformEstB`.
- §2.3 Theorem 3 (`\label{asympt_Uniform_01}`, lines 427–460):
  `uniformCovMatrix`, `posDef_uniformCovMatrix`, `tendstoInDistribution_uniformEst`,
  `uniformOmnibusChiSq`, `tendstoInDistribution_uniformOmnibusChiSq`.
- §4.3 (lines 955–1004): `uniformH`, `uniformL`, `uniformH_eq_sub`, `uniformL_eq_add`,
  `tendsto_measureReal_sqrt_sampleVariance_sub_fep`, `tendsto_fep_linearization_uniformEstA`,
  `tendsto_fep_linearization_uniformEstB`.

## Formalization Notes

- Section 2.3 and Section 4.3 headings (lines 396 and 955) restrict parameters to $a > 0$ and
  $b > a$, whereas Theorem 3 holds on the full domain $a < b$ formalized here.
- Line 972 omits the $o_p(n^{-1/2})$ remainder in $S_n^2$, and lines 978, 984, 985, and 997
  write $O_p(n^{-1/2})$ for $o_p(n^{-1/2})$.
- In Section 4.3 (lines 985, 991, 997, and 1003), the labels $H$ and $L$ are swapped relative to
  Theorem 3 (lines 443 and 449), line 984 writes $a_n$ for $\hat{a}_n$, and line 997 prints
  $\hat{b}_n = \mu - \lambda \sigma + \dots$ instead of $\mu + \lambda \sigma + \dots$;
  Theorem 3 states $H$ and $L$ accurately, and `Uniform.lean` follows Theorem 3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_04589

/-! ### 1. Section 2.3: Uniform Density, Moments, and Variance (lines 400–414) -/

section MomentsAndVariance

/-- Uniform probability density formula $f(x) = (b - a)^{-1} = \frac{1}{b - a}$ on $(a, b]$
(Section 2.3, line 401). -/
theorem uniformPDFReal_eq_one_div {a b x : ℝ} (hx : x ∈ Set.Ioc a b) :
    uniformPDFReal a b x = 1 / (b - a) := by
  rw [uniformPDFReal_of_mem hx, one_div]

/-- Both `id` ($h_1$) and $h_2(x) = x^2$ belong to $L^2(\mathcal{U}(a, b))$. -/
theorem memLp_id_uniformMeasure (a b : ℝ) : MemLp id 2 (uniformMeasure a b) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_uniformMeasure (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).integrableOn_Ioc)

theorem memLp_h1_uniformMeasure (a b : ℝ) : MemLp h1 2 (uniformMeasure a b) := by
  rw [show h1 = id from funext h1_apply]
  exact memLp_id_uniformMeasure a b

theorem memLp_h2_uniformMeasure (a b : ℝ) : MemLp h2 2 (uniformMeasure a b) := by
  have hm : Measurable h2 := by rw [funext h2_apply]; fun_prop
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  exact integrable_uniformMeasure
    (by simp only [h2_apply]; fun_prop : Continuous fun x : ℝ ↦ (h2 x) ^ 2).integrableOn_Ioc

/-- First raw moment $\mu = \mathbb{E}[X] = \frac{a + b}{2}$ of $\mathcal{U}(a, b)$
(Section 2.3, line 407). -/
@[simp, grind =]
theorem moment_one_uniformMeasure {a b : ℝ} (hab : a < b) :
    moment id 1 (uniformMeasure a b) = (a + b) / 2 := by
  simpa only [moment_def, Pi.pow_apply, id_eq, pow_one] using integral_id_uniformMeasure hab

/-- Variance $\sigma^2 = \mathrm{Var}(X) = \frac{(b - a)^2}{12}$ of $\mathcal{U}(a, b)$
(Section 2.3, line 413). -/
@[simp, grind =]
theorem variance_uniformMeasure {a b : ℝ} (hab : a < b) :
    Var[id; uniformMeasure a b] = (b - a) ^ 2 / 12 :=
  variance_id_uniformMeasure hab

/-- Strict positivity of the variance of $\mathcal{U}(a, b)$ for $a < b$. -/
theorem variance_uniformMeasure_pos {a b : ℝ} (hab : a < b) :
    0 < Var[id; uniformMeasure a b] := by
  rw [variance_uniformMeasure hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

/-- Standard deviation $\sigma = \sqrt{\mathrm{Var}(X)} = \frac{b - a}{\sqrt{12}}$ of
$\mathcal{U}(a, b)$ for $a < b$. -/
theorem sqrt_variance_uniformMeasure {a b : ℝ} (hab : a < b) :
    √(Var[id; uniformMeasure a b]) = (b - a) / √12 := by
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  rw [variance_uniformMeasure hab, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hba]

theorem sqrt_variance_uniformMeasure_pos {a b : ℝ} (hab : a < b) :
    0 < √(Var[id; uniformMeasure a b]) :=
  Real.sqrt_pos.mpr (variance_uniformMeasure_pos hab)

/-- Second raw moment $m_2 = \mathbb{E}[X^2] = \frac{a^2 + a b + b^2}{3}$ of $\mathcal{U}(a, b)$. -/
theorem moment_two_uniformMeasure {a b : ℝ} (hab : a < b) :
    moment id 2 (uniformMeasure a b) = (a ^ 2 + a * b + b ^ 2) / 3 := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hvar := variance_eq_sub (memLp_id_uniformMeasure a b)
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [integral_id_uniformMeasure hab, variance_id_uniformMeasure hab] at hvar
  rw [moment_def]; simpa only [Pi.pow_apply, id_eq] using by linarith

end MomentsAndVariance

/-! ### 2. Section 2.3: Scaling Constant $\lambda$, Parameter Recovery, and Estimators -/

section Estimators

variable {Ω : Type*}

/-- The scaling constant $\lambda = \frac{\sqrt{12}}{2}$ from Section 2.3 (line 422). -/
def uniformLambda : ℝ := √12 / 2

theorem uniformLambda_def : uniformLambda = √12 / 2 := by rfl

theorem uniformLambda_sq : uniformLambda ^ 2 = 3 := by
  rw [uniformLambda_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem uniformLambda_pos : 0 < uniformLambda := by
  rw [uniformLambda_def]; positivity

theorem uniformLambda_eq_sqrt_three : uniformLambda = √3 := by
  rw [← Real.sqrt_sq uniformLambda_pos.le, uniformLambda_sq]

theorem uniformLambda_mul_div_sqrt_twelve (x : ℝ) :
    uniformLambda * (x / √12) = x / 2 := by
  have h12 : √12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [uniformLambda_def]; field_simp [h12]

/-- Exact recovery of the lower endpoint $a = \mu - \lambda \sigma$ (line 419; line 984). -/
theorem uniform_a_eq_of_moments {a b : ℝ} (hab : a < b) :
    moment id 1 (uniformMeasure a b) - uniformLambda * √(Var[id; uniformMeasure a b]) = a := by
  rw [moment_one_uniformMeasure hab, sqrt_variance_uniformMeasure hab,
    uniformLambda_mul_div_sqrt_twelve]
  ring

/-- Exact recovery of the upper endpoint $b = \mu + \lambda \sigma$ (line 419; line 997). -/
theorem uniform_b_eq_of_moments {a b : ℝ} (hab : a < b) :
    moment id 1 (uniformMeasure a b) + uniformLambda * √(Var[id; uniformMeasure a b]) = b := by
  rw [moment_one_uniformMeasure hab, sqrt_variance_uniformMeasure hab,
    uniformLambda_mul_div_sqrt_twelve]
  ring

/-- Algebraic uniqueness of the moment system $\frac{a + b}{2} = \mu$,
$\frac{(b - a)^2}{12} = \sigma^2$ under $a < b$ and $\sigma \ge 0$ (Section 2.3, lines 416–422). -/
theorem uniform_param_recovery {a b μ σ : ℝ} (hab : a < b) (hσ : 0 ≤ σ)
    (hμ : (a + b) / 2 = μ) (hvar : (b - a) ^ 2 / 12 = σ ^ 2) :
    a = μ - uniformLambda * σ ∧ b = μ + uniformLambda * σ := by
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hsq : ((b - a) / 2) ^ 2 = (uniformLambda * σ) ^ 2 := by
    calc ((b - a) / 2) ^ 2 = 3 * ((b - a) ^ 2 / 12) := by ring
      _ = uniformLambda ^ 2 * σ ^ 2 := by rw [hvar, uniformLambda_sq]
      _ = (uniformLambda * σ) ^ 2 := (mul_pow _ _ _).symm
  have hhalf : (b - a) / 2 = uniformLambda * σ := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg uniformLambda_pos.le hσ)] at h1
  constructor <;> linarith

/-- Plug-in moment estimator $\hat{a}_n = \overline{X}_n - \lambda (S_n^2)^{1/2}$ (line 419). -/
def uniformEstA (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω - uniformLambda * √(sampleVariance X n ω)

theorem uniformEstA_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformEstA X n ω = sampleMean X n ω - uniformLambda * √(sampleVariance X n ω) := by rfl

@[simp, grind =]
theorem uniformEstA_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformEstA X n ω = sampleMean X n ω - uniformLambda * √(sampleVariance X n ω) := by rfl

/-- Plug-in moment estimator $\hat{b}_n = \overline{X}_n + \lambda (S_n^2)^{1/2}$ (line 419). -/
def uniformEstB (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sampleMean X n ω + uniformLambda * √(sampleVariance X n ω)

theorem uniformEstB_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformEstB X n ω = sampleMean X n ω + uniformLambda * √(sampleVariance X n ω) := by rfl

@[simp, grind =]
theorem uniformEstB_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformEstB X n ω = sampleMean X n ω + uniformLambda * √(sampleVariance X n ω) := by rfl

end Estimators

/-! ### 3. Section 4.3: Influence Functions and Asymptotic FEP Linearizations (lines 955–1004) -/

section FepLinearizations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- First-parameter influence function
$H(x) = \left(1 + \frac{\lambda \mu}{\sigma}\right) h_1(x) - \frac{\lambda}{2 \sigma} h_2(x)$
for $\hat{a}_n$ under $\mathcal{U}(a, b)$ (Theorem 3, line 443; Section 4.3, line 991). -/
def uniformH (a b x : ℝ) : ℝ :=
  (1 + uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) * h1 x -
    (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * h2 x

theorem uniformH_def (a b x : ℝ) :
    uniformH a b x =
      (1 + uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) *
        h1 x - (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * h2 x := by rfl

@[simp, grind =]
theorem uniformH_apply (a b x : ℝ) :
    uniformH a b x =
      (1 + uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) *
        x - (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * x ^ 2 := by
  rw [uniformH_def, h1_apply, h2_apply]

/-- Second-parameter influence function
$L(x) = \left(1 - \frac{\lambda \mu}{\sigma}\right) h_1(x) + \frac{\lambda}{2 \sigma} h_2(x)$
for $\hat{b}_n$ under $\mathcal{U}(a, b)$ (Theorem 3, line 449; Section 4.3, line 1003). -/
def uniformL (a b x : ℝ) : ℝ :=
  (1 - uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) * h1 x +
    (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * h2 x

theorem uniformL_def (a b x : ℝ) :
    uniformL a b x =
      (1 - uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) *
        h1 x + (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * h2 x := by rfl

@[simp, grind =]
theorem uniformL_apply (a b x : ℝ) :
    uniformL a b x =
      (1 - uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) *
        x + (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * x ^ 2 := by
  rw [uniformL_def, h1_apply, h2_apply]

/-- Section 4.3 unexpanded decomposition $H = h_1 - \frac{\lambda}{2 \sigma} (h_2 - 2 \mu h_1)$
(line 984). -/
theorem uniformH_eq_sub (a b x : ℝ) :
    uniformH a b x =
      h1 x - (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) *
        (h2 x - 2 * moment id 1 (uniformMeasure a b) * h1 x) := by
  rw [uniformH_def]; ring

/-- Section 4.3 unexpanded decomposition $L = h_1 + \frac{\lambda}{2 \sigma} (h_2 - 2 \mu h_1)$
(lines 997–1003). -/
theorem uniformL_eq_add (a b x : ℝ) :
    uniformL a b x =
      h1 x + (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) *
        (h2 x - 2 * moment id 1 (uniformMeasure a b) * h1 x) := by
  rw [uniformL_def]; ring

theorem measurable_uniformH (a b : ℝ) : Measurable (uniformH a b) := by
  have : uniformH a b = fun x ↦
      (1 + uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) * x -
        (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * x ^ 2 := by
    ext x; rw [uniformH_apply]
  rw [this]; fun_prop

theorem measurable_uniformL (a b : ℝ) : Measurable (uniformL a b) := by
  have : uniformL a b = fun x ↦
      (1 - uniformLambda * moment id 1 (uniformMeasure a b) / √(Var[id; uniformMeasure a b])) * x +
        (uniformLambda / (2 * √(Var[id; uniformMeasure a b]))) * x ^ 2 := by
    ext x; rw [uniformL_apply]
  rw [this]; fun_prop

theorem memLp_uniformH (a b : ℝ) : MemLp (uniformH a b) 2 (uniformMeasure a b) := by
  rw [funext (uniformH_def a b)]
  exact ((memLp_h1_uniformMeasure a b).const_mul _).sub ((memLp_h2_uniformMeasure a b).const_mul _)

theorem memLp_uniformL (a b : ℝ) : MemLp (uniformL a b) 2 (uniformMeasure a b) := by
  rw [funext (uniformL_def a b)]
  exact ((memLp_h1_uniformMeasure a b).const_mul _).add ((memLp_h2_uniformMeasure a b).const_mul _)

/-- Section 4.3 delta-method FEP linearization of $(S_n^2)^{1/2} = \sqrt{S_n^2}$ (line 978):
$\sqrt{n}(\sqrt{S_n^2} - \sigma) - \mathbb{G}_n\left(\frac{1}{2 \sigma}(h_2 - 2 \mu h_1)\right)
  \to 0$ in `P.real`-probability. -/
theorem tendsto_measureReal_sqrt_sampleVariance_sub_fep {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) (uniformMeasure a b) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (√(sampleVariance X n ω) - √(Var[id; uniformMeasure a b])) -
        fep P X n (fun x ↦ (1 / (2 * √(Var[id; uniformMeasure a b]))) *
          (h2 x - 2 * moment id 1 (uniformMeasure a b) * h1 x)) ω|}) atTop (𝓝 0) := by
  let ν := uniformMeasure a b
  let μ := moment id 1 ν
  let σSq := Var[id; ν]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hσSq : σSq ≠ 0 := (variance_uniformMeasure_pos hab).ne'
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ √(v 1))
      (innerSL ℝ (WithLp.toLp 2 ![0, 1 / (2 * √σSq)])) θ := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(θ 1))) (θ 1) :=
      Real.hasDerivAt_sqrt (by simpa [θ] using hσSq)
    refine (hsqrt.comp_hasFDerivAt θ (p1.hasFDerivAt (x := θ))).congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p1, θ]
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_uniformMeasure a b) (memLp_h2_uniformMeasure a b) hg hε
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; simp [sampleMeanVarVec_one, ν, σSq]

/-- Section 4.3 FEP linearization in probability for $\hat{a}_n$ (`uniformEstA`, lines 984–991):
$\sqrt{n}(\hat{a}_n - a) - \mathbb{G}_n(H) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_uniformEstA {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) (uniformMeasure a b) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (uniformEstA X n ω - a) - fep P X n (uniformH a b) ω|}) atTop (𝓝 0) := by
  let ν := uniformMeasure a b
  let μ := moment id 1 ν
  let σSq := Var[id; ν]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hσSq : σSq ≠ 0 := (variance_uniformMeasure_pos hab).ne'
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - uniformLambda * √(v 1))
      (innerSL ℝ (WithLp.toLp 2 ![1, -(uniformLambda / (2 * √σSq))])) θ := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(θ 1))) (θ 1) :=
      Real.hasDerivAt_sqrt (by simpa [θ] using hσSq)
    have h1' := (hsqrt.comp_hasFDerivAt θ (p1.hasFDerivAt (x := θ))).const_mul uniformLambda
    refine ((p0.hasFDerivAt (x := θ)).sub h1').congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_uniformMeasure a b) (memLp_h2_uniformMeasure a b) hg hε
  have hfun :
      (fun x ↦ 1 * h1 x + -(uniformLambda / (2 * √σSq)) * (h2 x - 2 * μ * h1 x)) =
        uniformH a b := by ext x; rw [uniformH_eq_sub]; dsimp [μ, σSq, ν]; ring
  have hθ : μ - uniformLambda * √σSq = a := uniform_a_eq_of_moments hab
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero, sampleMeanVarVec_one, hθ, ν, μ, σSq]

/-- Section 4.3 FEP linearization in probability for $\hat{b}_n$ (`uniformEstB`, lines 997–1003):
$\sqrt{n}(\hat{b}_n - b) - \mathbb{G}_n(L) \to 0$ in `P.real`-probability. -/
theorem tendsto_fep_linearization_uniformEstB {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0 : HasLaw (X 0) (uniformMeasure a b) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (uniformEstB X n ω - b) - fep P X n (uniformL a b) ω|}) atTop (𝓝 0) := by
  let ν := uniformMeasure a b
  let μ := moment id 1 ν
  let σSq := Var[id; ν]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ, σSq]
  have hσSq : σSq ≠ 0 := (variance_uniformMeasure_pos hab).ne'
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 + uniformLambda * √(v 1))
      (innerSL ℝ (WithLp.toLp 2 ![1, uniformLambda / (2 * √σSq)])) θ := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(θ 1))) (θ 1) :=
      Real.hasDerivAt_sqrt (by simpa [θ] using hσSq)
    have h1' := (hsqrt.comp_hasFDerivAt θ (p1.hasFDerivAt (x := θ))).const_mul uniformLambda
    refine ((p0.hasFDerivAt (x := θ)).add h1').congr_fderiv ?_
    rw [← smul_proj_zero_add_smul_proj_one_eq_innerSL]; ext v; simp [p0, p1, θ]; ring
  have hlin := tendsto_fep_linearization_of_sampleMeanVarVec hindep hident hX0
    (memLp_id_uniformMeasure a b) (memLp_h2_uniformMeasure a b) hg hε
  have hfun :
      (fun x ↦ 1 * h1 x + (uniformLambda / (2 * √σSq)) * (h2 x - 2 * μ * h1 x)) =
        uniformL a b := by ext x; rw [uniformL_eq_add]; dsimp [μ, σSq, ν]; ring
  have hθ : μ + uniformLambda * √σSq = b := uniform_b_eq_of_moments hab
  refine hlin.congr fun n ↦ ?_
  congr 1; ext ω; rw [hfun]; simp [sampleMeanVarVec_zero, sampleMeanVarVec_one, hθ, ν, μ, σSq]

end FepLinearizations

/-! ### 4. Section 2.3: Asymptotic Covariance Matrix $\Sigma_{\mathcal{U}}$ and Theorem 3 -/

section Theorem3

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $2 \times 2$ asymptotic covariance matrix $\Sigma_{\mathcal{U}}$ for $\mathcal{U}(a, b)$
(Theorem 3, lines 435–438). -/
def uniformCovMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoParamCovMatrix (uniformMeasure a b) (uniformH a b) (uniformL a b)

theorem uniformCovMatrix_def (a b : ℝ) :
    uniformCovMatrix a b =
      twoParamCovMatrix (uniformMeasure a b) (uniformH a b) (uniformL a b) := by rfl

@[simp, grind =]
theorem uniformCovMatrix_zero_zero (a b : ℝ) :
    uniformCovMatrix a b 0 0 = Var[uniformH a b; uniformMeasure a b] :=
  twoParamCovMatrix_zero_zero _ _ _

@[simp, grind =]
theorem uniformCovMatrix_zero_one (a b : ℝ) :
    uniformCovMatrix a b 0 1 = cov[uniformH a b, uniformL a b; uniformMeasure a b] :=
  twoParamCovMatrix_zero_one _ _ _

@[simp, grind =]
theorem uniformCovMatrix_one_zero (a b : ℝ) :
    uniformCovMatrix a b 1 0 = cov[uniformL a b, uniformH a b; uniformMeasure a b] :=
  twoParamCovMatrix_one_zero _ _ _

@[simp, grind =]
theorem uniformCovMatrix_one_one (a b : ℝ) :
    uniformCovMatrix a b 1 1 = Var[uniformL a b; uniformMeasure a b] :=
  twoParamCovMatrix_one_one _ _ _

theorem isSymm_uniformCovMatrix (a b : ℝ) : (uniformCovMatrix a b).IsSymm :=
  isSymm_twoParamCovMatrix (uniformMeasure a b) (uniformH a b) (uniformL a b)

theorem posSemidef_uniformCovMatrix (a b : ℝ) : (uniformCovMatrix a b).PosSemidef :=
  posSemidef_twoParamCovMatrix (memLp_uniformH a b) (memLp_uniformL a b)

/-- Strict positive definiteness of $\Sigma_{\mathcal{U}}$ for $a < b$, proved via the 3-point
support criterion on $\mathrm{supp}(\mathcal{U}(a, b)) = [a, b]$. -/
theorem posDef_uniformCovMatrix {a b : ℝ} (hab : a < b) :
    (uniformCovMatrix a b).PosDef := by
  let μ := moment id 1 (uniformMeasure a b)
  let σ := √(Var[id; uniformMeasure a b])
  have hσ : σ ≠ 0 := (sqrt_variance_uniformMeasure_pos hab).ne'
  have hlam : uniformLambda ≠ 0 := uniformLambda_pos.ne'
  let c₁ : ℝ := 1 + uniformLambda * μ / σ
  let c₂ : ℝ := -(uniformLambda / (2 * σ))
  let d₁ : ℝ := 1 - uniformLambda * μ / σ
  let d₂ : ℝ := uniformLambda / (2 * σ)
  have hdet : c₁ * d₂ - c₂ * d₁ ≠ 0 := by
    have heq : c₁ * d₂ - c₂ * d₁ = uniformLambda / σ := by dsimp [c₁, c₂, d₁, d₂]; ring
    rw [heq]; exact div_ne_zero hlam hσ
  have hsupp := TauCeti.Probability.support_uniformMeasure hab
  have hx₁ : a ∈ (uniformMeasure a b).support := by rw [hsupp]; exact ⟨le_rfl, hab.le⟩
  have hx₂ : (a + b) / 2 ∈ (uniformMeasure a b).support := by
    rw [hsupp]; exact ⟨by linarith, by linarith⟩
  have hx₃ : b ∈ (uniformMeasure a b).support := by rw [hsupp]; exact ⟨hab.le, le_rfl⟩
  have hH_eq : uniformH a b = fun x ↦ c₁ * h1 x + c₂ * h2 x := by
    ext x; rw [uniformH_def]; dsimp [c₁, c₂, μ, σ]; ring
  have hL_eq : uniformL a b = fun x ↦ d₁ * h1 x + d₂ * h2 x := by
    ext x; rw [uniformL_def]
  rw [uniformCovMatrix_def, hH_eq, hL_eq]
  exact posDef_twoParamCovMatrix_of_quadratic
    (memLp_id_uniformMeasure a b) (memLp_h2_uniformMeasure a b)
    (by linarith : a < (a + b) / 2) (by linarith : (a + b) / 2 < b) hx₁ hx₂ hx₃ hdet

theorem det_uniformCovMatrix_pos {a b : ℝ} (hab : a < b) :
    0 < (uniformCovMatrix a b).det :=
  (posDef_uniformCovMatrix hab).det_pos

private lemma aemeasurable_uniformEstA {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (uniformEstA X n) P := by
  have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have heq : uniformEstA X n =
      fun ω ↦ sampleMean X n ω - uniformLambda * √(sampleVariance X n ω) :=
    funext (uniformEstA_apply X n)
  rw [heq]
  exact (aemeasurable_sampleMean hX n).sub
    ((aemeasurable_sampleVariance hX n).sqrt.const_mul uniformLambda)

private lemma aemeasurable_uniformEstB {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    AEMeasurable (uniformEstB X n) P := by
  have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have heq : uniformEstB X n =
      fun ω ↦ sampleMean X n ω + uniformLambda * √(sampleVariance X n ω) :=
    funext (uniformEstB_apply X n)
  rw [heq]
  exact (aemeasurable_sampleMean hX n).add
    ((aemeasurable_sampleVariance hX n).sqrt.const_mul uniformLambda)

/-- **Theorem 3 Part 1 (`\label{asympt_Uniform_01}`, Section 2.3, lines 427–452)**:
for i.i.d. observations from $\mathcal{U}(a, b)$ ($a < b$, strictly generalizing Section 2.3's
stated parameter assumption $0 < a < b$),
$\sqrt{n}(\hat{a}_n - a, \hat{b}_n - b) \rightsquigarrow \mathcal{N}_2(0, \Sigma_{\mathcal{U}})$. -/
theorem tendstoInDistribution_uniformEst {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hab : a < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (uniformMeasure a b) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (uniformCovMatrix a b)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        WithLp.toLp 2 ![√(n : ℝ) * (uniformEstA X n ω - a), √(n : ℝ) * (uniformEstB X n ω - b)])
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_fep_linearization hindep hident hX0
    (measurable_uniformH a b) (measurable_uniformL a b)
    (memLp_uniformH a b) (memLp_uniformL a b)
    (aemeasurable_uniformEstA hident) (aemeasurable_uniformEstB hident)
    (fun _ hε ↦ tendsto_fep_linearization_uniformEstA hab hindep hident hX0 hε)
    (fun _ hε ↦ tendsto_fep_linearization_uniformEstB hab hindep hident hX0 hε) hZ

/-- The omnibus chi-square statistic $Q_n$ for the uniform law $\mathcal{U}(a, b)$
(Theorem 3, eq. `\label{chisq_02gamma}`, line 458). -/
def uniformOmnibusChiSq (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  omnibusChiSqStat (uniformCovMatrix a b) a b (uniformEstA X) (uniformEstB X) n ω

omit [MeasurableSpace Ω] in
theorem uniformOmnibusChiSq_def (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformOmnibusChiSq a b X n ω =
      omnibusChiSqStat (uniformCovMatrix a b) a b (uniformEstA X) (uniformEstB X) n ω := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =]
theorem uniformOmnibusChiSq_apply (a b : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    uniformOmnibusChiSq a b X n ω =
      omnibusChiSqStat (uniformCovMatrix a b) a b (uniformEstA X) (uniformEstB X) n ω := by rfl

/-- **Theorem 3 Part 2 (`\label{chisq_02gamma}` in Section 2.3, line 458)**:
for i.i.d. observations from $\mathcal{U}(a, b)$ ($a < b$), the omnibus statistic $Q_n$ converges
in distribution to $\chi_2^2$. -/
theorem tendstoInDistribution_uniformOmnibusChiSq {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ℕ → Ω → ℝ} {a b : ℝ} {Q : Ω'' → ℝ}
    (hab : a < b) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : HasLaw (X 0) (uniformMeasure a b) P)
    (hQ : HasLaw Q (chiSquaredMeasure 2) P'') :
    TendstoInDistribution (uniformOmnibusChiSq a b X) atTop Q (fun _ ↦ P) P'' := by
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (uniformCovMatrix a b))
      (multivariateGaussian 0 (uniformCovMatrix a b)) := HasLaw.id
  exact tendstoInDistribution_omnibusChiSqStat (posDef_uniformCovMatrix hab)
    (tendstoInDistribution_uniformEst hab hindep hident hX0 hZ) hZ hQ

/-- Active non-vacuity witness for Theorem 3 on `Measure.infinitePi` over
`uniformMeasure 1 3` ($0 < 1 < 3$), jointly verifying `PosDef`, bivariate Gaussian convergence,
standardized coordinate convergence, and omnibus $\chi_2^2$ convergence. -/
theorem exists_uniformEst_and_omnibusChiSq_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      let S := uniformCovMatrix 1 3
      S.PosDef ∧ 0 < S 0 0 ∧ 0 < S 1 1 ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          WithLp.toLp 2 ![√(n : ℝ) * (uniformEstA X n ω - 1), √(n : ℝ) * (uniformEstB X n ω - 3)])
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 S) ∧
      TendstoInDistribution (stdEstA S 1 (uniformEstA X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      TendstoInDistribution (stdEstB S 3 (uniformEstB X)) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) ∧
      (∃ (_ : IsProbabilityMeasure (chiSquaredMeasure 2)),
        TendstoInDistribution (uniformOmnibusChiSq 1 3 X) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (chiSquaredMeasure 2)) := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  let ν : Measure ℝ := uniformMeasure 1 3
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure h13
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
  have hS : (uniformCovMatrix 1 3).PosDef := posDef_uniformCovMatrix h13
  have hS00 : 0 < uniformCovMatrix 1 3 0 0 := by
    have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he0
  have hS11 : 0 < uniformCovMatrix 1 3 1 1 := by
    have he1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos he1
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (uniformCovMatrix 1 3))
      (multivariateGaussian 0 (uniformCovMatrix 1 3)) := HasLaw.id
  have hclt := tendstoInDistribution_uniformEst h13 hindep hident hX0 hZ
  have hstdA := tendstoInDistribution_stdEstA hS.posSemidef hS00 hclt hZ HasLaw.id
  have hstdB := tendstoInDistribution_stdEstB hS.posSemidef hS11 hclt hZ HasLaw.id
  have homni := tendstoInDistribution_uniformOmnibusChiSq h13 hindep hident hX0 HasLaw.id
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hS, hS00, hS11, hclt, hstdA, hstdB,
    inferInstance, homni⟩

end Theorem3

end Papers.arxiv_2112_04589

end
