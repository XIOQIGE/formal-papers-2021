module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang
   Wang, "Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
   Geometry", arXiv:2103.02450 (v1), https://arxiv.org/abs/2103.02450. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality
public import Papers.arxiv_2103_02450.ChannelModel
public import Papers.arxiv_2103_02450.InterferenceLaplace

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Performance Evaluation: Downlink NOMA Coverage Probability and Upper Bounds

This module formalizes Section IV-B and Section V of `arXiv:2103.02450v1` (*Multi-cell NOMA:
Coherent Reconfigurable Intelligent Surfaces Model With Stochastic Geometry*), building on
`InterferenceLaplace` (Lemmas 1–2) and `PgflHypergeometric` (global Pfaff continuation):

1. **Alzer Gamma CDF upper bound** (Section IV-B, Section V): `etaTypical`, `alzerGammaCdfApprox`,
   `alzerGammaCdfApprox_one_eq_fadingPowerGammaCdf`, `one_sub_alzerGammaCdfApprox_eq_sum`, and
   `one_sub_fadingPowerGammaCdf_le_one_sub_alzerGammaCdfApprox`.
2. **Typical-user coverage probability** (Theorem 2, ``, Eqs. (18) and (22)–(24),
   Section V): `xiBig1` (via `gaussHypergeometricPfaff`), `xiBig2`, `typicalCoverageIntegralI1`,
   `coverageProbTypical`, and end-to-end probabilistic derivations from Gamma fading and marked
   2-D HPPPs (`typicalConditionalCoverage_eq_integral`, `typicalConditionalCoverage_le_alzer_sum`,
   `typicalConditionalCoverage_eq_sum_of_one`, `coverageProbTypical_true_le_alzer`,
   `coverageProbTypical_exact_at_one`).
3. **Special path-loss exponents** (Corollaries 2 and 3, ``, ``,
   Eqs. (25)–(26)): `typicalCoverageIntegralI1_two`, `coverageProbTypicalFromCoeff_alpha_two`,
   pole divergence `tendsto_xiBig1_alpha_two_atTop`, vanishing limit
   `tendsto_coverageProbTypical_alpha_two_zero`, and closed form for $\alpha_t = 4$
   (`typicalCoverageIntegralI1_four`, `coverageProbTypical_alpha_four`).
4. **Connected-user coverage probability** (Theorem 3, ``, Eqs. (19) and (27)):
   `etaConnected`, `xiBig3`, `xiBig4`, `coverageProbConnected`,
   `coverageProbConnected_eq_noise_mul_laplace`, and `coverageProbConnected_eq_hppp_prob`.
5. **Joint non-vacuity and probabilistic model witnesses** (Section V):
   `sectionV_benchmark_joint_hypotheses`, `large_threshold_regime_joint_hypotheses`, and
   `exists_hppp_model_witness`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2103_02450

/-! ### 1. Alzer Gamma CDF Upper Bound (Section IV-B and Section V) -/

/-- Gamma CDF rate coefficient $\eta_t = \frac{1}{b} (a!)^{-1/a}$ via `Real.alzerScale a`
(Theorem 2, line 282). -/
def etaTypical (a : ℕ) (b : ℝ) : ℝ :=
  1 / b * Real.alzerScale a

theorem etaTypical_def (a : ℕ) (b : ℝ) : etaTypical a b = 1 / b * Real.alzerScale a := by rfl

/-- Explicit factorial-power formula $\eta_t = \frac{1}{b} (a!)^{-1/a}$. -/
theorem etaTypical_eq_formula (a : ℕ) (b : ℝ) :
    etaTypical a b = 1 / b * (a.factorial : ℝ) ^ (-(1 / (a : ℝ))) := by
  rw [etaTypical_def, Real.alzerScale_def]

@[simp, grind =]
theorem etaTypical_one (b : ℝ) : etaTypical 1 b = 1 / b := by simp [etaTypical_def]

/-- Strict positivity of `etaTypical a b` whenever `0 < b`. -/
theorem etaTypical_pos (a : ℕ) {b : ℝ} (hb : 0 < b) : 0 < etaTypical a b :=
  mul_pos (one_div_pos.mpr hb) (Real.alzerScale_pos a)

/-- Alzer closed-form Gamma CDF bound $(1 - \exp(-\eta_t x))^a$ (Theorem 2, line 282). -/
def alzerGammaCdfApprox (a : ℕ) (η_t x : ℝ) : ℝ :=
  (1 - Real.exp (-η_t * x)) ^ a

theorem alzerGammaCdfApprox_def (a : ℕ) (η_t x : ℝ) :
    alzerGammaCdfApprox a η_t x = (1 - Real.exp (-η_t * x)) ^ a := by rfl

/-- At $a = 1$ ($b > 0, x \ge 0$), `alzerGammaCdfApprox` equals `fadingPowerGammaCdf` exactly. -/
theorem alzerGammaCdfApprox_one_eq_fadingPowerGammaCdf {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    alzerGammaCdfApprox 1 (etaTypical 1 b) x = fadingPowerGammaCdf 1 b x := by
  rw [alzerGammaCdfApprox_def, etaTypical_one, pow_one, fadingPowerGammaCdf_eq_regularizedGamma,
    TauCeti.regularizedGamma_one (div_nonneg hx hb.le)]
  ring_nf

/-- Binomial expansion $1 - (1 - \exp(-\eta_t x))^a = \sum_{k=1}^a (-1)^{k+1} \binom{a}{k}
\exp(-k \eta_t x)$ (Theorem 2, lines 282–285). -/
theorem one_sub_alzerGammaCdfApprox_eq_sum (a : ℕ) (η_t x : ℝ) :
    1 - alzerGammaCdfApprox a η_t x =
      ∑ k ∈ Finset.Icc 1 a, (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        Real.exp (-(k : ℝ) * η_t * x) := by
  rw [alzerGammaCdfApprox_def, show 1 - Real.exp (-η_t * x) = -Real.exp (-η_t * x) + 1 by ring,
    add_pow, show Finset.range (a + 1) = insert 0 (Finset.Icc 1 a) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : (-Real.exp (-η_t * x)) ^ k = (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * η_t * x) := by
    rw [neg_eq_neg_one_mul (Real.exp (-η_t * x)), mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
  rw [hexp, pow_succ]; ring

/-- **Alzer Gamma survival upper bound**: for $a \ge 1$, $b > 0$, and $x \ge 0$,
$1 - F_{|f_{BU}|^2}(x) \le 1 - (1 - \exp(-\eta_t x))^a$ with $\eta_t = \frac{1}{b}(a!)^{-1/a}$. -/
theorem one_sub_fadingPowerGammaCdf_le_one_sub_alzerGammaCdfApprox {a : ℕ} (ha : 1 ≤ a)
    {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    1 - fadingPowerGammaCdf (a : ℝ) b x ≤ 1 - alzerGammaCdfApprox a (etaTypical a b) x := by
  have hxb : 0 ≤ x / b := div_nonneg hx hb.le
  rw [fadingPowerGammaCdf_eq_regularizedGamma, TauCeti.regularizedGamma_natCast (by omega) hxb,
    sub_sub_cancel, alzerGammaCdfApprox_def, etaTypical_def,
    show -(1 / b * Real.alzerScale a) * x = -Real.alzerScale a * (x / b) by ring]
  exact Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow a hxb

/-! ### 2. Theorem 2: Typical-User Coverage Probability and Probabilistic Upper Bound -/

/-- Coefficient $\Xi_1$ from Theorem 2 (Eq. (23), lines 276–277), expressed via the global Pfaff
analytic continuation `gaussHypergeometricPfaff`. -/
def xiBig1 (lam_b α_t : ℝ) (a : ℕ) (b ρ_I η_t Υ : ℝ) (k : ℕ) : ℝ :=
  Real.pi * lam_b *
      gaussHypergeometricPfaff (-2 / α_t) 1 (1 - 2 / α_t) (-(k : ℝ) * η_t * Υ * (1 - ρ_I)) +
    Real.pi * lam_b *
      (gaussHypergeometricPfaff (-2 / α_t) (a : ℝ) (1 - 2 / α_t)
        (-(k : ℝ) * η_t * b * Υ * ρ_I) - 1)

theorem xiBig1_def (lam_b α_t : ℝ) (a : ℕ) (b ρ_I η_t Υ : ℝ) (k : ℕ) :
    xiBig1 lam_b α_t a b ρ_I η_t Υ k =
      Real.pi * lam_b *
          gaussHypergeometricPfaff (-2 / α_t) 1 (1 - 2 / α_t) (-(k : ℝ) * η_t * Υ * (1 - ρ_I)) +
        Real.pi * lam_b *
          (gaussHypergeometricPfaff (-2 / α_t) (a : ℝ) (1 - 2 / α_t)
            (-(k : ℝ) * η_t * b * Υ * ρ_I) - 1) := by rfl

/-- Global lower bound $\pi \lambda_b \le \Xi_1$ for all $\alpha_t > 2$, $\lambda_b \ge 0$,
$b \ge 0$, $0 \le \rho_I \le 1$, $\eta_t \ge 0$, $\Upsilon \ge 0$, without unit-disk restriction. -/
theorem pi_mul_lam_le_xiBig1 {lam_b α_t : ℝ} (a : ℕ) {b ρ_I η_t Υ : ℝ} (k : ℕ)
    (hlam : 0 ≤ lam_b) (hα : 2 < α_t) (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 ≤ η_t) (hΥ : 0 ≤ Υ) :
    Real.pi * lam_b ≤ xiBig1 lam_b α_t a b ρ_I η_t Υ k := by
  rw [xiBig1_def]
  have h1_nn : 0 ≤ (k : ℝ) * η_t * Υ * (1 - ρ_I) := by
    have : 0 ≤ 1 - ρ_I := sub_nonneg.mpr hρ1; positivity
  have hF1 := one_le_gaussHypergeometricPfaff_pgfl (α := α_t) (N := 1) hα zero_le_one h1_nn
  have hF2 := one_le_gaussHypergeometricPfaff_pgfl (α := α_t) (N := (a : ℝ)) hα
    (Nat.cast_nonneg a) (by positivity : 0 ≤ (k : ℝ) * η_t * b * Υ * ρ_I)
  rw [show -((k : ℝ) * η_t * Υ * (1 - ρ_I)) = -(k : ℝ) * η_t * Υ * (1 - ρ_I) by ring] at hF1
  rw [show -((k : ℝ) * η_t * b * Υ * ρ_I) = -(k : ℝ) * η_t * b * Υ * ρ_I by ring] at hF2
  have hpilam : 0 ≤ Real.pi * lam_b := by positivity
  nlinarith

/-- Global strict positivity $0 < \Xi_1$ for $\lambda_b > 0$ and $\alpha_t > 2$. -/
theorem xiBig1_pos {lam_b α_t : ℝ} (a : ℕ) {b ρ_I η_t Υ : ℝ} (k : ℕ)
    (hlam : 0 < lam_b) (hα : 2 < α_t) (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 ≤ η_t) (hΥ : 0 ≤ Υ) :
    0 < xiBig1 lam_b α_t a b ρ_I η_t Υ k :=
  (mul_pos Real.pi_pos hlam).trans_le (pi_mul_lam_le_xiBig1 a k hlam.le hα hb hρ0 hρ1 hη hΥ)

/-- Coefficient $\Xi_2 = \frac{k \eta_t \Upsilon \sigma^2}{P_t C_t}$ from Theorem 2 (line 274). -/
def xiBig2 (η_t Υ σ_sq P_t C_t : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * η_t * Υ * σ_sq / (P_t * C_t)

theorem xiBig2_def (η_t Υ σ_sq P_t C_t : ℝ) (k : ℕ) :
    xiBig2 η_t Υ σ_sq P_t C_t k = (k : ℝ) * η_t * Υ * σ_sq / (P_t * C_t) := by rfl

/-- Strict positivity $0 < \Xi_2$ for positive parameters and $k \ge 1$. -/
theorem xiBig2_pos {η_t Υ σ_sq P_t C_t : ℝ} {k : ℕ} (hη : 0 < η_t) (hΥ : 0 < Υ)
    (hσ : 0 < σ_sq) (hPt : 0 < P_t) (hCt : 0 < C_t) (hk : 1 ≤ k) :
    0 < xiBig2 η_t Υ σ_sq P_t C_t k := by
  rw [xiBig2_def]; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- Radial coverage integral $I_1 = \int_0^\infty x \exp(-\Xi_2 x^{\alpha_t}) \exp(-\Xi_1 x^2)\,dx$
from Theorem 2 (line 274). -/
def typicalCoverageIntegralI1 (α_t Ξ₁ Ξ₂ : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x * Real.exp (-Ξ₂ * x ^ α_t) * Real.exp (-Ξ₁ * x ^ 2)

theorem typicalCoverageIntegralI1_def (α_t Ξ₁ Ξ₂ : ℝ) :
    typicalCoverageIntegralI1 α_t Ξ₁ Ξ₂ =
      ∫ x in Ioi (0 : ℝ), x * Real.exp (-Ξ₂ * x ^ α_t) * Real.exp (-Ξ₁ * x ^ 2) := by rfl

/-- Typical-user coverage probability $P_{\mathrm{cov}, t} = 2\pi \lambda_b \sum_{k=1}^a (-1)^{k+1}
\binom{a}{k} I_1(k)$ from Theorem 2 (``, Eq. (22), line 272). -/
def coverageProbTypical (lam_b α_t : ℝ) (a : ℕ) (b ρ_I η_t Υ σ_sq P_t C_t : ℝ) : ℝ :=
  2 * Real.pi * lam_b *
    ∑ k ∈ Finset.Icc 1 a,
      (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
          (xiBig2 η_t Υ σ_sq P_t C_t k)

theorem coverageProbTypical_def (lam_b α_t : ℝ) (a : ℕ) (b ρ_I η_t Υ σ_sq P_t C_t : ℝ) :
    coverageProbTypical lam_b α_t a b ρ_I η_t Υ σ_sq P_t C_t =
      2 * Real.pi * lam_b *
        ∑ k ∈ Finset.Icc 1 a,
          (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
            typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
              (xiBig2 η_t Υ σ_sq P_t C_t k) := by rfl

/-- Pointwise identity underlying the proof of Theorem 2 (lines 284–287). -/
theorem nearestBsPdf_mul_noise_mul_interferenceLaplaceTypical (lam_b α_t : ℝ) (a : ℕ)
    (b ρ_I η_t Υ σ_sq P_t C_t : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (hPt : P_t ≠ 0)
    (hCt : C_t ≠ 0) :
    nearestBsPdf lam_b x *
        Real.exp (-((k : ℝ) * η_t * Υ * x ^ α_t * σ_sq / (P_t * C_t))) *
        interferenceLaplaceTypical lam_b x α_t (a : ℝ) b ρ_I P_t C_t
          ((k : ℝ) * η_t * Υ * x ^ α_t / (P_t * C_t)) =
      2 * Real.pi * lam_b *
        (x * Real.exp (-xiBig2 η_t Υ σ_sq P_t C_t k * x ^ α_t) *
          Real.exp (-xiBig1 lam_b α_t a b ρ_I η_t Υ k * x ^ 2)) := by
  have hxp : x ^ α_t ≠ 0 := (Real.rpow_pos_of_pos hx α_t).ne'
  rw [nearestBsPdf_def, interferenceLaplaceTypical_def, interferenceLaplaceI2_def,
    interferenceLaplaceI3_def,
    show -xi1 ρ_I P_t C_t x α_t * ((k : ℝ) * η_t * Υ * x ^ α_t / (P_t * C_t)) =
      -(k : ℝ) * η_t * Υ * (1 - ρ_I) by rw [xi1_def]; field_simp [hxp, hPt, hCt],
    show -xi2 b ρ_I P_t C_t x α_t * ((k : ℝ) * η_t * Υ * x ^ α_t / (P_t * C_t)) =
      -(k : ℝ) * η_t * b * Υ * ρ_I by rw [xi2_def]; field_simp [hxp, hPt, hCt],
    show -((k : ℝ) * η_t * Υ * x ^ α_t * σ_sq / (P_t * C_t)) =
      -xiBig2 η_t Υ σ_sq P_t C_t k * x ^ α_t by rw [xiBig2_def]; ring, xiBig1_def]
  set F1 := gaussHypergeometricPfaff (-2 / α_t) 1 (1 - 2 / α_t) (-(k : ℝ) * η_t * Υ * (1 - ρ_I))
  set F2 := gaussHypergeometricPfaff (-2 / α_t) (a : ℝ) (1 - 2 / α_t)
    (-(k : ℝ) * η_t * b * Υ * ρ_I)
  have hexp : Real.exp (-Real.pi * lam_b * x ^ 2) *
      (Real.exp (-Real.pi * lam_b * x ^ 2 * (F1 - 1)) *
        Real.exp (-Real.pi * lam_b * x ^ 2 * (F2 - 1))) =
      Real.exp (-(Real.pi * lam_b * F1 + Real.pi * lam_b * (F2 - 1)) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- **Theorem 2 (``, Eqs. (22)–(24), lines 269–289)**: averaging each binomial term of
the conditional coverage probability over `nearestBsPdf lam_b` yields `coverageProbTypical`. -/
theorem coverageProbTypical_eq_expected_conditional (lam_b α_t : ℝ) (a : ℕ)
    (b ρ_I η_t Υ σ_sq P_t C_t : ℝ) (hPt : P_t ≠ 0) (hCt : C_t ≠ 0) :
    (∑ k ∈ Finset.Icc 1 a,
      (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        ∫ x in Ioi (0 : ℝ),
          nearestBsPdf lam_b x *
            Real.exp (-((k : ℝ) * η_t * Υ * x ^ α_t * σ_sq / (P_t * C_t))) *
            interferenceLaplaceTypical lam_b x α_t (a : ℝ) b ρ_I P_t C_t
              ((k : ℝ) * η_t * Υ * x ^ α_t / (P_t * C_t))) =
      coverageProbTypical lam_b α_t a b ρ_I η_t Υ σ_sq P_t C_t := by
  rw [coverageProbTypical_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr :
      (∫ x in Ioi (0 : ℝ), nearestBsPdf lam_b x *
            Real.exp (-((k : ℝ) * η_t * Υ * x ^ α_t * σ_sq / (P_t * C_t))) *
            interferenceLaplaceTypical lam_b x α_t (a : ℝ) b ρ_I P_t C_t
              ((k : ℝ) * η_t * Υ * x ^ α_t / (P_t * C_t))) =
        2 * Real.pi * lam_b * typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
          (xiBig2 η_t Υ σ_sq P_t C_t k) := by
    rw [typicalCoverageIntegralI1_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      nearestBsPdf_mul_noise_mul_interferenceLaplaceTypical lam_b α_t a b ρ_I η_t Υ σ_sq P_t C_t k
        hx hPt hCt
  rw [hcongr]; ring

private lemma exteriorPowerLawShotNoise_comp {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (r₀ α : ℝ) (ω : Ω) :
    exteriorPowerLawShotNoise id r₀ α (M ω) = exteriorPowerLawShotNoise M r₀ α ω := by
  simp [exteriorPowerLawShotNoise_def]

private lemma upsilonThreshold_nonneg {γ_SIC_th γ_t_th a_c a_t : ℝ}
    (hγ : 0 ≤ γ_t_th) (hat : 0 < a_t) : 0 ≤ upsilonThreshold γ_SIC_th γ_t_th a_c a_t := by
  rw [upsilonThreshold_def]; exact (div_nonneg hγ hat.le).trans (le_max_right _ _)

private lemma typicalShotNoise_nonneg {Ω : Type*}
    (M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (d_t α_t : ℝ)
    {ρ_I P_t C_t : ℝ} (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (ω : Ω) :
    0 ≤ (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
      ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal := by
  have h1 : 0 ≤ 1 - ρ_I := sub_nonneg.mpr hρ1
  have h2 : 0 ≤ (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal := ENNReal.toReal_nonneg
  positivity

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_finset s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measureReal_gt_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : HasLaw X μ P) (hZ : Measurable Z) (hind : IndepFun X Z P) :
    P.real {ω | Z ω < X ω} = ∫ ω, μ.real (Ioi (Z ω)) ∂P := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hmap : P.map (fun ω ↦ (X ω, Z ω)) = μ.prod (P.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hind, hX.map_eq]
  have htail_anti : Antitone (fun z : ℝ ↦ μ (Ioi z)) :=
    fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)
  have htail : Measurable (fun z : ℝ ↦ μ (Ioi z)) := htail_anti.measurable
  have hP_eq : P {ω | Z ω < X ω} = ∫⁻ ω, μ (Ioi (Z ω)) ∂P := by
    calc P {ω | Z ω < X ω}
        = (P.map (fun ω ↦ (X ω, Z ω))) {p : ℝ × ℝ | p.2 < p.1} :=
          (Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable) hS).symm
      _ = (μ.prod (P.map Z)) {p : ℝ × ℝ | p.2 < p.1} := by rw [hmap]
      _ = ∫⁻ z, μ (Ioi z) ∂(P.map Z) := by rw [Measure.prod_apply_symm hS]; rfl
      _ = ∫⁻ ω, μ (Ioi (Z ω)) ∂P := lintegral_map htail hZ
  have hofReal : (fun ω ↦ ENNReal.ofReal (μ.real (Ioi (Z ω)))) = fun ω ↦ μ (Ioi (Z ω)) :=
    funext fun ω ↦ ENNReal.ofReal_toReal (measure_ne_top μ _)
  rw [Measure.real_def, hP_eq, ← hofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      (htail.ennreal_toReal.comp hZ).aestronglyMeasurable]

private lemma ae_pos_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a r : ℝ} (hX : HasLaw X (gammaMeasure a r) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have hmeas : MeasurableSet {x : ℝ | ¬ (0 < x)} :=
    (measurableSet_lt measurable_const measurable_id).compl
  rw [ae_iff]
  change P (X ⁻¹' {x : ℝ | ¬ (0 < x)}) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas, hX.map_eq,
    ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure a r)]

private lemma measurable_exteriorPowerLawShotNoise_prod {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) (α : ℝ) :
    Measurable fun p : ℝ × Ω ↦ exteriorPowerLawShotNoise M p.1 α p.2 := by
  let q : ℕ → ℝ → ℝ := fun n x ↦ ((Int.floor ((2 : ℝ) ^ n * x) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hq_gt : ∀ n x, x < q n x := fun n x ↦ by
    dsimp only [q]; rw [lt_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have hq_le : ∀ n x, q n x ≤ x + 1 / (2 : ℝ) ^ n := fun n x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [q]; rw [div_le_iff₀ h2]
    have hfl : ((Int.floor ((2 : ℝ) ^ n * x) : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
    push_cast; field_simp [h2.ne']; linarith
  have hq_anti : ∀ x, Antitone (fun n ↦ q n x) := fun x ↦
    antitone_nat_of_succ_le fun n ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2s : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hlt : (2 : ℝ) ^ (n + 1) * x < ((2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) : ℤ) : ℝ) := by
        have h1 : (2 : ℝ) ^ n * x < ((Int.floor ((2 : ℝ) ^ n * x) + 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
        rw [pow_succ]; push_cast at h1 ⊢; linarith
      have hstep : ((Int.floor ((2 : ℝ) ^ (n + 1) * x) + 1 : ℤ) : ℝ) ≤
          ((2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) : ℤ) : ℝ) := by
        exact_mod_cast (show Int.floor ((2 : ℝ) ^ (n + 1) * x) + 1 ≤
          2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) by have := Int.floor_lt.mpr hlt; omega)
      dsimp only [q]; rw [div_le_div_iff₀ h2s h2]; push_cast at hstep ⊢
      have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ _ _
      rw [hpow] at hstep ⊢; nlinarith
  have hsup : (fun p : ℝ × Ω ↦ exteriorPowerLawShotNoise M p.1 α p.2) =
      fun p : ℝ × Ω ↦ ⨆ n : ℕ, exteriorPowerLawShotNoise M (q n p.1) α p.2 := by
    ext ⟨x, ω⟩; rw [exteriorPowerLawShotNoise_def]
    have hker : (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          if x < ‖y.1‖ then ENNReal.ofReal (max y.2 0 * ‖y.1‖ ^ (-α)) else 0) =
        fun y ↦ ⨆ n : ℕ,
          if q n x < ‖y.1‖ then ENNReal.ofReal (max y.2 0 * ‖y.1‖ ^ (-α)) else 0 := by
      ext y; by_cases hy : x < ‖y.1‖
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
        refine le_antisymm ?_ (iSup_le fun n ↦ by split_ifs <;> [exact le_rfl; exact zero_le])
        have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
        obtain ⟨n, hn⟩ := (hpow.eventually (Iio_mem_nhds (sub_pos.mpr hy))).exists
        have hqn : q n x < ‖y.1‖ := lt_of_le_of_lt (hq_le n x) (by linarith [mem_Iio.mp hn])
        exact le_iSup_of_le n (ite_eq_left_iff.mpr fun h ↦ (h hqn).elim).symm.le
      · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]; symm
        refine eq_bot_iff.mpr (iSup_le fun n ↦ ?_)
        rw [ite_eq_right_iff.mpr fun h ↦ (hy ((hq_gt n x).trans h)).elim]; exact le_rfl
    have hmono : Monotone fun n (y : EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        if q n x < ‖y.1‖ then ENNReal.ofReal (max y.2 0 * ‖y.1‖ ^ (-α)) else 0 := by
      intro m n hmn y; dsimp only; split_ifs with hm hn hn
      · exact le_rfl
      · exact (hn ((hq_anti x hmn).trans_lt hm)).elim
      · exact zero_le
      · exact le_rfl
    have hmeas_n : ∀ n : ℕ, Measurable fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        if q n x < ‖y.1‖ then ENNReal.ofReal (max y.2 0 * ‖y.1‖ ^ (-α)) else 0 := fun _ ↦
      Measurable.ite (measurableSet_lt measurable_const (continuous_norm.measurable.comp
        measurable_fst)) (by fun_prop) measurable_const
    rw [hker, lintegral_iSup hmeas_n hmono]
    exact iSup_congr fun n ↦ (exteriorPowerLawShotNoise_def M (q n x) α ω).symm
  have hfl_meas : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun y ↦ by
      convert measurableSet_Ico (a := (⌊y⌋ : ℝ)) (b := (⌊y⌋ : ℝ) + 1) using 1
      ext x; exact Int.floor_eq_iff
  rw [hsup]
  refine Measurable.iSup fun n ↦ ?_
  have hg : Measurable fun z : ℤ × Ω ↦
      exteriorPowerLawShotNoise M (((z.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) α z.2 :=
    measurable_from_prod_countable_right fun k ↦
      measurable_exteriorPowerLawShotNoise hM (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) α
  exact hg.comp ((hfl_meas.comp (measurable_const.mul measurable_fst)).prodMk measurable_snd)

/-- **Exact conditional coverage probability integral for the typical user (Theorem 2, lines
280–282)**: for fixed $d_t > 0$, Gamma fading power $|f_{BU}|^2 \sim \mathrm{Gamma}(a, b^{-1})$,
and marked 2-D HPPPs `M₂`, `M₃` independent of $|f_{BU}|^2$, the joint SIC and post-SIC coverage
probability equals $\mathbb{E}[1 - F_{|f_{BU}|^2}(\Upsilon d_t^{\alpha_t} (I_t + \sigma^2) /
(P_t C_t))]$. -/
theorem typicalConditionalCoverage_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fBuSq : Ω → ℝ} {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b d_t α_t : ℝ} {a : ℕ} {b ρ_I P_t C_t σ_sq a_c a_t γ_SIC_th γ_t_th : ℝ}
    (hfBu : HasLaw fBuSq (gammaMeasure (a : ℝ) b⁻¹) P)
    (hind_fBu : IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P)
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure (a : ℝ) b⁻¹)))
    (ha : 1 ≤ a) (hb : 0 < b) (hdt : 0 < d_t) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hPt : 0 < P_t) (hCt : 0 < C_t) (hσ : 0 < σ_sq)
    (ha_sic : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) :
    let I_t : Ω → ℝ := fun ω ↦
      (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
        ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal
    P.real {ω | γ_SIC_th < sinrSIC a_c a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq ∧
        γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq} =
      ∫ ω, (1 - fadingPowerGammaCdf (a : ℝ) b
        (upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t ω + σ_sq) / (P_t * C_t)))
        ∂P := by
  intro I_t
  let _ : IsProbabilityMeasure P := hM₂.isProbabilityMeasure
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  let _ : IsProbabilityMeasure (gammaMeasure (a : ℝ) b⁻¹) :=
    isProbabilityMeasure_gammaMeasure ha_pos hb_inv
  let MS := Measure (EuclideanSpace ℝ (Fin 2) × ℝ)
  let T : MS × MS → ℝ := fun m ↦ upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t *
    (((1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise id d_t α_t m.1).toReal +
      ρ_I * P_t * C_t * (exteriorPowerLawShotNoise id d_t α_t m.2).toReal) + σ_sq) / (P_t * C_t)
  have hT_meas : Measurable T := by
    have hm1 := ((measurable_exteriorPowerLawShotNoise measurable_id d_t α_t).comp
      (measurable_fst : Measurable (Prod.fst : MS × MS → MS))).ennreal_toReal
    have hm2 := ((measurable_exteriorPowerLawShotNoise measurable_id d_t α_t).comp
      (measurable_snd : Measurable (Prod.snd : MS × MS → MS))).ennreal_toReal
    fun_prop
  let Z : Ω → ℝ := T ∘ fun ω ↦ (M₂ ω, M₃ ω)
  have hZ_eq : ∀ ω, Z ω = upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t *
      (I_t ω + σ_sq) / (P_t * C_t) := fun ω ↦ by
    dsimp only [Z, T, Function.comp_apply, I_t]
    rw [exteriorPowerLawShotNoise_comp, exteriorPowerLawShotNoise_comp]
  have hae_set :
      ({ω | γ_SIC_th < sinrSIC a_c a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq ∧
          γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq} : Set Ω)
        =ᵐ[P] {ω | Z ω < fBuSq ω} := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hfBu] with ω hω
    rw [hZ_eq]
    have hnn := typicalShotNoise_nonneg M₂ M₃ d_t α_t hρ0 hρ1 hPt.le hCt.le ω
    exact sinrSIC_gt_and_sinrTypical_gt_iff ha_sic hat hPt hCt hdt hω.le (by linarith)
  rw [measureReal_congr hae_set, measureReal_gt_of_indepFun hfBu
    (hT_meas.comp (hM₂.measurable.prodMk hM₃.measurable)) (hind_fBu.comp measurable_id hT_meas)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure ha_pos hb_inv (Z ω),
    fadingPowerGammaCdf_eq_regularizedGamma, inv_mul_eq_div, hZ_eq]

/-- **Probabilistic Alzer upper bound for the typical user's conditional coverage probability
(Theorem 2, Eqs. (23)–(24), and Section V)**. -/
theorem typicalConditionalCoverage_le_alzer_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fBuSq : Ω → ℝ} {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b d_t α_t : ℝ} {a : ℕ} {b ρ_I P_t C_t σ_sq a_c a_t γ_SIC_th γ_t_th : ℝ}
    (hfBu : HasLaw fBuSq (gammaMeasure (a : ℝ) b⁻¹) P)
    (hind_fBu : IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P)
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure (a : ℝ) b⁻¹)))
    (hind_M : IndepFun M₂ M₃ P)
    (hlam : 0 ≤ lam_b) (hdt : 0 < d_t) (hα : 2 < α_t) (ha : 1 ≤ a) (hb : 0 < b)
    (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 < P_t) (hCt : 0 < C_t) (hσ : 0 < σ_sq)
    (ha_sic : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hγ_t : 0 ≤ γ_t_th) :
    let I_t : Ω → ℝ := fun ω ↦
      (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
        ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal
    P.real {ω | γ_SIC_th < sinrSIC a_c a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq ∧
        γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq} ≤
      ∑ k ∈ Finset.Icc 1 a,
        (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
          Real.exp (-((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
            d_t ^ α_t * σ_sq / (P_t * C_t))) *
          interferenceLaplaceTypical lam_b d_t α_t (a : ℝ) b ρ_I P_t C_t
            ((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
              d_t ^ α_t / (P_t * C_t)) := by
  intro I_t
  let _ : IsProbabilityMeasure P := hM₂.isProbabilityMeasure
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΥ_nn : 0 ≤ upsilonThreshold γ_SIC_th γ_t_th a_c a_t := upsilonThreshold_nonneg hγ_t hat
  have hη_pos : 0 < etaTypical a b := etaTypical_pos a hb
  have hd_pos : 0 < d_t ^ α_t := Real.rpow_pos_of_pos hdt α_t
  let Z : Ω → ℝ := fun ω ↦
    upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t ω + σ_sq) / (P_t * C_t)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    have hW : 0 < I_t ω + σ_sq := by
      linarith [typicalShotNoise_nonneg M₂ M₃ d_t α_t hρ0 hρ1 hPt.le hCt.le ω]
    dsimp only [Z]; positivity
  have hZ_meas : Measurable Z := by
    have hm2 := (measurable_exteriorPowerLawShotNoise hM₂.measurable d_t α_t).ennreal_toReal
    have hm3 := (measurable_exteriorPowerLawShotNoise hM₃.measurable d_t α_t).ennreal_toReal
    dsimp only [Z, I_t]; fun_prop
  have hlhs_int : Integrable (fun ω ↦ 1 - fadingPowerGammaCdf (a : ℝ) b (Z ω)) P := by
    have hfun : (fun ω ↦ 1 - fadingPowerGammaCdf (a : ℝ) b (Z ω)) =
        fun ω ↦ 1 - TauCeti.regularizedGamma (a : ℝ) (Z ω / b) :=
      funext fun ω ↦ by rw [fadingPowerGammaCdf_eq_regularizedGamma]
    rw [hfun]
    refine Integrable.of_bound
      ((continuous_const.sub ((TauCeti.continuous_regularizedGamma (a : ℝ)).comp
        (continuous_id.div_const b))).measurable.comp hZ_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    have h0 := TauCeti.regularizedGamma_nonneg (a : ℝ) (Z ω / b)
    have h1 := TauCeti.regularizedGamma_le_one (a : ℝ) (Z ω / b)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hterm_int : ∀ k ∈ Finset.Icc 1 a,
      Integrable (fun ω ↦ (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        Real.exp (-(k : ℝ) * etaTypical a b * Z ω)) P := fun k _ ↦ by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun ω ↦ (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        Real.exp (-(k : ℝ) * etaTypical a b * Z ω)).aestronglyMeasurable (a.choose k : ℝ)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(k : ℝ) * etaTypical a b * Z ω) ≤ 1 := by
      have hkη : 0 ≤ (k : ℝ) * etaTypical a b := by positivity
      exact Real.exp_le_one_iff.mpr (by nlinarith [hZ_nn ω])
    nlinarith [Nat.cast_nonneg (α := ℝ) (a.choose k)]
  have hrhs_int : Integrable (fun ω ↦ 1 - alzerGammaCdfApprox a (etaTypical a b) (Z ω)) P := by
    simpa only [one_sub_alzerGammaCdfApprox_eq_sum] using integrable_sum_finset _ hterm_int
  have hsum_eval :
      ∫ ω, (1 - alzerGammaCdfApprox a (etaTypical a b) (Z ω)) ∂P =
        ∑ k ∈ Finset.Icc 1 a,
          (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
            Real.exp (-((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
              d_t ^ α_t * σ_sq / (P_t * C_t))) *
            interferenceLaplaceTypical lam_b d_t α_t (a : ℝ) b ρ_I P_t C_t
              ((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
                d_t ^ α_t / (P_t * C_t)) := by
    simp_rw [one_sub_alzerGammaCdfApprox_eq_sum]
    rw [integral_sum_finset _ hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let s_k : ℝ :=
      (k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t / (P_t * C_t)
    have hsplit : ∀ ω, Real.exp (-(k : ℝ) * etaTypical a b * Z ω) =
        Real.exp (-((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
          d_t ^ α_t * σ_sq / (P_t * C_t))) * Real.exp (-(s_k * I_t ω)) := fun ω ↦ by
      rw [← Real.exp_add]; congr 1; dsimp only [Z, s_k]; ring
    simp_rw [hsplit, ← mul_assoc]; rw [integral_const_mul]; congr 1
    exact interferenceLaplaceTypical_eq_hppp_laplace hM₂ hM₃ hind_M hlam hdt hα ha_pos hb hρ0 hρ1
      hPt.le hCt.le (by dsimp only [s_k]; positivity)
  rw [typicalConditionalCoverage_eq_integral hfBu hind_fBu hM₂ hM₃ ha hb hdt hρ0 hρ1 hPt hCt hσ
    ha_sic hat, ← hsum_eval]
  exact integral_mono hlhs_int hrhs_int fun ω ↦
    one_sub_fadingPowerGammaCdf_le_one_sub_alzerGammaCdfApprox ha hb (hZ_nn ω)

/-- **Exact conditional coverage probability at $a = 1$**: Alzer's bound is exact at $a = 1$. -/
theorem typicalConditionalCoverage_eq_sum_of_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fBuSq : Ω → ℝ} {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b d_t α_t b ρ_I P_t C_t σ_sq a_c a_t γ_SIC_th γ_t_th : ℝ}
    (hfBu : HasLaw fBuSq (gammaMeasure (1 : ℝ) b⁻¹) P)
    (hind_fBu : IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P)
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure (1 : ℝ) b⁻¹)))
    (hind_M : IndepFun M₂ M₃ P)
    (hlam : 0 ≤ lam_b) (hdt : 0 < d_t) (hα : 2 < α_t) (hb : 0 < b)
    (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 < P_t) (hCt : 0 < C_t) (hσ : 0 < σ_sq)
    (ha_sic : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hγ_t : 0 ≤ γ_t_th) :
    let I_t : Ω → ℝ := fun ω ↦
      (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
        ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal
    P.real {ω | γ_SIC_th < sinrSIC a_c a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq ∧
        γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq ω) (I_t ω) σ_sq} =
      Real.exp (-(etaTypical 1 b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
          d_t ^ α_t * σ_sq / (P_t * C_t))) *
        interferenceLaplaceTypical lam_b d_t α_t 1 b ρ_I P_t C_t
          (etaTypical 1 b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
            d_t ^ α_t / (P_t * C_t)) := by
  intro I_t
  have hΥ_nn : 0 ≤ upsilonThreshold γ_SIC_th γ_t_th a_c a_t := upsilonThreshold_nonneg hγ_t hat
  have hd_pos : 0 < d_t ^ α_t := Real.rpow_pos_of_pos hdt α_t
  rw [typicalConditionalCoverage_eq_integral (a := 1) (by simpa using hfBu) hind_fBu hM₂
    (by simpa using hM₃) le_rfl hb hdt hρ0 hρ1 hPt hCt hσ ha_sic hat]
  let s₁ : ℝ := etaTypical 1 b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t / (P_t * C_t)
  have hpt : ∀ ω,
      1 - fadingPowerGammaCdf ((1 : ℕ) : ℝ) b
        (upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t ω + σ_sq) / (P_t * C_t)) =
      Real.exp (-(etaTypical 1 b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
          d_t ^ α_t * σ_sq / (P_t * C_t))) * Real.exp (-(s₁ * I_t ω)) := fun ω ↦ by
    have hZ_nn : 0 ≤ upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t ω + σ_sq) /
        (P_t * C_t) := by
      have hW : 0 < I_t ω + σ_sq := by
        linarith [typicalShotNoise_nonneg M₂ M₃ d_t α_t hρ0 hρ1 hPt.le hCt.le ω]
      positivity
    rw [Nat.cast_one, ← alzerGammaCdfApprox_one_eq_fadingPowerGammaCdf hb hZ_nn,
      alzerGammaCdfApprox_def, pow_one, sub_sub_cancel, ← Real.exp_add]
    congr 1; dsimp only [s₁]; ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  congr 1
  have hη : 0 < etaTypical 1 b := etaTypical_pos 1 hb
  exact interferenceLaplaceTypical_eq_hppp_laplace hM₂ hM₃ hind_M hlam hdt hα zero_lt_one hb
    hρ0 hρ1 hPt.le hCt.le (by dsimp only [s₁]; positivity)

private lemma integrableOn_exp_neg_quad_mul {Ξ₁ : ℝ} (hΞ₁ : 0 < Ξ₁) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-Ξ₁ * x ^ 2)) (Ioi (0 : ℝ)) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * Ξ₁)) * Real.exp (-Ξ₁ * x ^ 2)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (x * Real.exp (-Ξ₁ * x ^ 2)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).const_mul (-Ξ₁)).exp.const_mul
      (-(1 / (2 * Ξ₁)))).congr_deriv ?_
    field_simp [hΞ₁.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpos : Tendsto (fun x : ℝ ↦ Ξ₁ * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hΞ₁
    have hquad : Tendsto (fun x : ℝ ↦ -Ξ₁ * x ^ 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hpos).congr fun x ↦ by dsimp [Function.comp_apply]; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(1 / (2 * Ξ₁)))
  exact integrableOn_Ioi_deriv_of_nonneg (by dsimp [F]; fun_prop) hderiv
    (fun x hx ↦ mul_nonneg hx.le (Real.exp_pos _).le) hlim

private lemma integrableOn_typicalCoverageIntegrand {α_t Ξ₁ Ξ₂ : ℝ} (hΞ₁ : 0 < Ξ₁)
    (hΞ₂ : 0 ≤ Ξ₂) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-Ξ₂ * x ^ α_t) * Real.exp (-Ξ₁ * x ^ 2))
      (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_quad_mul hΞ₁).mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.exp (-Ξ₂ * x ^ α_t) * Real.exp (-Ξ₁ * x ^ 2))
        (Ioi (0 : ℝ)) :=
      (continuousOn_id.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')))).mul
        (by fun_prop)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hxp : 0 ≤ x ^ α_t := Real.rpow_nonneg (mem_Ioi.mp hx).le α_t
    have hexp_le : Real.exp (-Ξ₂ * x ^ α_t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have : 0 < x := hx; positivity)]
    have hfac : 0 ≤ x * Real.exp (-Ξ₁ * x ^ 2) := by have : 0 < x := hx; positivity
    nlinarith

/-- **End-to-end probabilistic Theorem 2 and Section V analytical upper bound**: averaging the true
typical-user conditional coverage probability against `nearestBsPdf lam_b` over $(0, \infty)$ is
bounded above by `coverageProbTypical`. -/
theorem coverageProbTypical_true_le_alzer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fBuSq : Ω → ℝ} {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b α_t : ℝ} {a : ℕ} {b ρ_I P_t C_t σ_sq a_c a_t γ_SIC_th γ_t_th : ℝ}
    (hfBu : HasLaw fBuSq (gammaMeasure (a : ℝ) b⁻¹) P)
    (hind_fBu : IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P)
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure (a : ℝ) b⁻¹)))
    (hind_M : IndepFun M₂ M₃ P)
    (hlam : 0 < lam_b) (hα : 2 < α_t) (ha : 1 ≤ a) (hb : 0 < b)
    (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 < P_t) (hCt : 0 < C_t) (hσ : 0 < σ_sq)
    (ha_sic : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hγ_t : 0 ≤ γ_t_th) :
    ∫ x in Ioi (0 : ℝ), nearestBsPdf lam_b x *
        P.real {ω |
          let I_t := (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ x α_t ω).toReal +
            ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ x α_t ω).toReal
          γ_SIC_th < sinrSIC a_c a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) I_t σ_sq ∧
            γ_t_th < sinrTypical a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) I_t σ_sq} ≤
      coverageProbTypical lam_b α_t a b ρ_I (etaTypical a b)
        (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t := by
  let _ : IsProbabilityMeasure P := hM₂.isProbabilityMeasure
  have hΥ_nn : 0 ≤ upsilonThreshold γ_SIC_th γ_t_th a_c a_t := upsilonThreshold_nonneg hγ_t hat
  have hη_pos : 0 < etaTypical a b := etaTypical_pos a hb
  let I_t : ℝ → Ω → ℝ := fun x ω ↦
    (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ x α_t ω).toReal +
      ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ x α_t ω).toReal
  let pTrue : ℝ → ℝ := fun x ↦
    P.real {ω | γ_SIC_th < sinrSIC a_c a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) (I_t x ω) σ_sq ∧
      γ_t_th < sinrTypical a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) (I_t x ω) σ_sq}
  let pInt : ℝ → ℝ := fun x ↦
    ∫ ω, (1 - fadingPowerGammaCdf (a : ℝ) b
      (upsilonThreshold γ_SIC_th γ_t_th a_c a_t * x ^ α_t * (I_t x ω + σ_sq) / (P_t * C_t))) ∂P
  let gTerm : ℕ → ℝ → ℝ := fun k x ↦
    (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
      (nearestBsPdf lam_b x *
        Real.exp (-((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
          x ^ α_t * σ_sq / (P_t * C_t))) *
        interferenceLaplaceTypical lam_b x α_t (a : ℝ) b ρ_I P_t C_t
          ((k : ℝ) * etaTypical a b * upsilonThreshold γ_SIC_th γ_t_th a_c a_t *
            x ^ α_t / (P_t * C_t)))
  have hpInt_meas : Measurable pInt := by
    have hm2 := (measurable_exteriorPowerLawShotNoise_prod hM₂.measurable α_t).ennreal_toReal
    have hm3 := (measurable_exteriorPowerLawShotNoise_prod hM₃.measurable α_t).ennreal_toReal
    have hcdf_m : Measurable (fadingPowerGammaCdf (a : ℝ) b) := by
      rw [funext (fadingPowerGammaCdf_eq_regularizedGamma (a : ℝ) b)]
      exact ((TauCeti.continuous_regularizedGamma (a : ℝ)).comp
        (continuous_id.div_const b)).measurable
    exact (measurable_const.sub (hcdf_m.comp (by dsimp only [I_t]; fun_prop : Measurable
      fun p : ℝ × Ω ↦ upsilonThreshold γ_SIC_th γ_t_th a_c a_t * p.1 ^ α_t *
        (I_t p.1 p.2 + σ_sq) / (P_t * C_t)))).stronglyMeasurable.integral_prod_right'.measurable
  have hpdf_int : IntegrableOn (nearestBsPdf lam_b) (Ioi (0 : ℝ)) := by
    rw [show nearestBsPdf lam_b =
      fun x ↦ (2 * Real.pi * lam_b) * (x * Real.exp (-(Real.pi * lam_b) * x ^ 2)) from
        funext fun x ↦ by rw [nearestBsPdf_def]; ring_nf]
    exact (integrableOn_exp_neg_quad_mul (mul_pos Real.pi_pos hlam)).const_mul _
  have hlhs_int : IntegrableOn (fun x ↦ nearestBsPdf lam_b x * pTrue x) (Ioi (0 : ℝ)) := by
    refine hpdf_int.mono' ?_ ?_
    · have hae : (fun x ↦ nearestBsPdf lam_b x * pTrue x) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun x ↦ nearestBsPdf lam_b x * pInt x :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ by
          dsimp only [pTrue, pInt, I_t]
          rw [typicalConditionalCoverage_eq_integral hfBu hind_fBu hM₂ hM₃ ha hb hx hρ0 hρ1 hPt
            hCt hσ ha_sic hat])
      have hm_pdf : Measurable (nearestBsPdf lam_b) := by
        rw [funext (nearestBsPdf_def lam_b)]; fun_prop
      exact (hm_pdf.mul hpInt_meas).aestronglyMeasurable.congr hae.symm
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
      have hnn := nearestBsPdf_nonneg hlam.le hx.le
      have hp_le : pTrue x ≤ 1 := by
        calc pTrue x ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp [Measure.real_def]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]; nlinarith
  have hgTerm_int : ∀ k ∈ Finset.Icc 1 a, IntegrableOn (gTerm k) (Ioi (0 : ℝ)) := fun k _ ↦ by
    have hΞ₁ := xiBig1_pos a k hlam hα hb.le hρ0 hρ1 hη_pos.le hΥ_nn
    have hΞ₂ : 0 ≤ xiBig2 (etaTypical a b) (upsilonThreshold γ_SIC_th γ_t_th a_c a_t)
        σ_sq P_t C_t k := by rw [xiBig2_def]; positivity
    have hbase : IntegrableOn (fun x : ℝ ↦
        ((-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) * (2 * Real.pi * lam_b)) *
          (x * Real.exp (-xiBig2 (etaTypical a b) (upsilonThreshold γ_SIC_th γ_t_th a_c a_t)
            σ_sq P_t C_t k * x ^ α_t) *
            Real.exp (-xiBig1 lam_b α_t a b ρ_I (etaTypical a b)
              (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) k * x ^ 2))) (Ioi (0 : ℝ)) :=
      (integrableOn_typicalCoverageIntegrand (α_t := α_t) hΞ₁ hΞ₂).const_mul _
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [gTerm]
    rw [nearestBsPdf_mul_noise_mul_interferenceLaplaceTypical lam_b α_t a b ρ_I (etaTypical a b)
      (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t k hx hPt.ne' hCt.ne']
    ring
  have hle_on : ∀ x ∈ Ioi (0 : ℝ),
      nearestBsPdf lam_b x * pTrue x ≤ ∑ k ∈ Finset.Icc 1 a, gTerm k x := fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (typicalConditionalCoverage_le_alzer_sum hfBu hind_fBu hM₂ hM₃ hind_M hlam.le hx hα ha hb
        hρ0 hρ1 hPt hCt hσ ha_sic hat hγ_t) (nearestBsPdf_nonneg hlam.le hx.le)
    rw [Finset.mul_sum] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun k _ ↦ by dsimp only [gTerm]; ring)
  refine (setIntegral_mono_on hlhs_int (integrable_sum_finset _ hgTerm_int)
    measurableSet_Ioi hle_on).trans_eq ?_
  rw [integral_sum_finset _ hgTerm_int, ← coverageProbTypical_eq_expected_conditional lam_b α_t a b
    ρ_I (etaTypical a b) (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t hPt.ne' hCt.ne']
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- **Exact distance-averaged typical-user coverage probability at $a = 1$**. -/
theorem coverageProbTypical_exact_at_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fBuSq : Ω → ℝ} {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b α_t b ρ_I P_t C_t σ_sq a_c a_t γ_SIC_th γ_t_th : ℝ}
    (hfBu : HasLaw fBuSq (gammaMeasure (1 : ℝ) b⁻¹) P)
    (hind_fBu : IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P)
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure (1 : ℝ) b⁻¹)))
    (hind_M : IndepFun M₂ M₃ P)
    (hlam : 0 < lam_b) (hα : 2 < α_t) (hb : 0 < b)
    (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 < P_t) (hCt : 0 < C_t) (hσ : 0 < σ_sq)
    (ha_sic : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hγ_t : 0 ≤ γ_t_th) :
    ∫ x in Ioi (0 : ℝ), nearestBsPdf lam_b x *
        P.real {ω |
          let I_t := (1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise M₂ x α_t ω).toReal +
            ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ x α_t ω).toReal
          γ_SIC_th < sinrSIC a_c a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) I_t σ_sq ∧
            γ_t_th < sinrTypical a_t P_t (C_t * x ^ (-α_t) * fBuSq ω) I_t σ_sq} =
      coverageProbTypical lam_b α_t 1 b ρ_I (etaTypical 1 b)
        (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t := by
  rw [← coverageProbTypical_eq_expected_conditional lam_b α_t 1 b ρ_I (etaTypical 1 b)
    (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t hPt.ne' hCt.ne',
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [typicalConditionalCoverage_eq_sum_of_one hfBu hind_fBu hM₂ hM₃ hind_M hlam.le hx hα hb
    hρ0 hρ1 hPt hCt hσ ha_sic hat hγ_t, ← mul_assoc]

/-! ### 3. Corollaries 2 and 3: Special Path-Loss Exponents ($\alpha_t = 2$ and $\alpha_t = 4$) -/

/-- **Corollary 2 radial integral evaluation (``, Prudnikov–Brychkov–Marichev
Eq. [2.3.3.1])**: when $\alpha_t = 2$ and $\Xi_1 + \Xi_2 > 0$,
$I_1 = \int_0^\infty x \exp(-\Xi_2 x^2) \exp(-\Xi_1 x^2)\,dx = \frac{1}{2(\Xi_1 + \Xi_2)}$. -/
theorem typicalCoverageIntegralI1_two {Ξ₁ Ξ₂ : ℝ} (hΞ : 0 < Ξ₁ + Ξ₂) :
    typicalCoverageIntegralI1 2 Ξ₁ Ξ₂ = 1 / (2 * (Ξ₁ + Ξ₂)) := by
  rw [typicalCoverageIntegralI1_def]
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * (Ξ₁ + Ξ₂))) * Real.exp (-(Ξ₁ + Ξ₂) * x ^ 2)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F (x * Real.exp (-Ξ₂ * x ^ (2 : ℝ)) * Real.exp (-Ξ₁ * x ^ 2)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).const_mul (-(Ξ₁ + Ξ₂))).exp.const_mul
      (-(1 / (2 * (Ξ₁ + Ξ₂))))).congr_deriv ?_
    rw [Real.rpow_two, mul_assoc x, ← Real.exp_add,
      show -(Ξ₁ + Ξ₂) * x ^ 2 = -Ξ₂ * x ^ 2 + -Ξ₁ * x ^ 2 by ring]
    field_simp [hΞ.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpos : Tendsto (fun x : ℝ ↦ (Ξ₁ + Ξ₂) * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hΞ
    have hquad : Tendsto (fun x : ℝ ↦ -(Ξ₁ + Ξ₂) * x ^ 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hpos).congr fun x ↦ by dsimp [Function.comp_apply]; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(1 / (2 * (Ξ₁ + Ξ₂))))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by dsimp [F]; fun_prop) hderiv
    (fun x hx ↦ mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) (Real.exp_pos _).le) hlim]
  simp [F]

/-- **Corollary 2 finite-coefficient form (``, Eq. (25))**: for finite coefficient
sequences $\Xi_1, \Xi_2 : \mathbb{N} \to \mathbb{R}$ with $\Xi_1(k) + \Xi_2(k) > 0$, substituting
`typicalCoverageIntegralI1_two` into Eq. (22) yields
$\sum_{k=1}^a (-1)^{k+1} \binom{a}{k} \frac{\pi \lambda_b}{\Xi_1(k) + \Xi_2(k)}$. -/
theorem coverageProbTypicalFromCoeff_alpha_two (lam_b : ℝ) (a : ℕ) (Ξ₁ Ξ₂ : ℕ → ℝ)
    (hΞ : ∀ k ∈ Finset.Icc 1 a, 0 < Ξ₁ k + Ξ₂ k) :
    2 * Real.pi * lam_b *
        ∑ k ∈ Finset.Icc 1 a,
          (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) * typicalCoverageIntegralI1 2 (Ξ₁ k) (Ξ₂ k) =
      ∑ k ∈ Finset.Icc 1 a,
        (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) * (Real.pi * lam_b / (Ξ₁ k + Ξ₂ k)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [typicalCoverageIntegralI1_two (hΞ k hk)]; field_simp [(hΞ k hk).ne']

/-- **Corollary 2 hypergeometric pole divergence**: as $\alpha_t \to 2^+$, $\Xi_1(\alpha_t) \to
+\infty$ for every valid parameter tuple. -/
theorem tendsto_xiBig1_alpha_two_atTop {lam_b : ℝ} {a : ℕ} {b ρ_I η_t Υ : ℝ} {k : ℕ}
    (hlam : 0 < lam_b) (ha : 1 ≤ a) (hb : 0 < b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 < η_t) (hΥ : 0 < Υ) (hk : 1 ≤ k) :
    Tendsto (fun α_t : ℝ ↦ xiBig1 lam_b α_t a b ρ_I η_t Υ k) (𝓝[>] 2) atTop := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpilam : 0 < Real.pi * lam_b := mul_pos Real.pi_pos hlam
  rcases lt_or_eq_of_le hρ1 with hρ_lt | rfl
  · have hu : 0 < (k : ℝ) * η_t * Υ * (1 - ρ_I) := by
      have : 0 < 1 - ρ_I := sub_pos.mpr hρ_lt; positivity
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_gaussHypergeometricPfaff_alpha_two zero_lt_one hu).const_mul_atTop hpilam)
    filter_upwards [self_mem_nhdsWithin] with α_t hα
    rw [xiBig1_def]
    have hF2 := one_le_gaussHypergeometricPfaff_pgfl (α := α_t) (N := (a : ℝ)) hα ha_pos.le
      (by positivity : 0 ≤ (k : ℝ) * η_t * b * Υ * ρ_I)
    rw [show -((k : ℝ) * η_t * b * Υ * ρ_I) = -(k : ℝ) * η_t * b * Υ * ρ_I by ring] at hF2
    rw [show -((k : ℝ) * η_t * Υ * (1 - ρ_I)) = -(k : ℝ) * η_t * Υ * (1 - ρ_I) by ring]
    nlinarith
  · have hu : 0 < (k : ℝ) * η_t * b * Υ * 1 := by positivity
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_gaussHypergeometricPfaff_alpha_two ha_pos hu).const_mul_atTop hpilam)
    filter_upwards [self_mem_nhdsWithin] with α_t _
    rw [xiBig1_def, show -((k : ℝ) * η_t * b * Υ * 1) = -(k : ℝ) * η_t * b * Υ * 1 by ring,
      sub_self, mul_zero, gaussHypergeometricPfaff_zero]
    linarith

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} {f : ι → α → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    simpa only [add_zero] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Corollary 2 vanishing coverage limit as $\alpha_t \to 2^+$**: because planar $\alpha = 2$
interference shot noise diverges almost surely and $\Xi_1(\alpha_t) \to +\infty$,
`coverageProbTypical` tends to $0$ as $\alpha_t \to 2^+$. -/
theorem tendsto_coverageProbTypical_alpha_two_zero {lam_b : ℝ} {a : ℕ}
    {b ρ_I η_t Υ σ_sq P_t C_t : ℝ}
    (hlam : 0 < lam_b) (ha : 1 ≤ a) (hb : 0 < b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 < η_t) (hΥ : 0 < Υ) (hσ : 0 ≤ σ_sq) (hPt : 0 < P_t) (hCt : 0 < C_t) :
    Tendsto (fun α_t : ℝ ↦ coverageProbTypical lam_b α_t a b ρ_I η_t Υ σ_sq P_t C_t)
      (𝓝[>] 2) (𝓝 0) := by
  rw [funext fun α_t ↦ coverageProbTypical_def lam_b α_t a b ρ_I η_t Υ σ_sq P_t C_t]
  have hterm : ∀ k ∈ Finset.Icc 1 a,
      Tendsto (fun α_t : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ) *
        typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
          (xiBig2 η_t Υ σ_sq P_t C_t k)) (𝓝[>] 2) (𝓝 0) := fun k hk ↦ by
    have hΞ₂ : 0 ≤ xiBig2 η_t Υ σ_sq P_t C_t k := by rw [xiBig2_def]; positivity
    have hdom : Tendsto (fun α_t : ℝ ↦ 1 / (2 * xiBig1 lam_b α_t a b ρ_I η_t Υ k))
        (𝓝[>] 2) (𝓝 0) := by
      have h2 := (tendsto_xiBig1_alpha_two_atTop hlam ha hb hρ0 hρ1 hη hΥ
        (Finset.mem_Icc.mp hk).1).const_mul_atTop zero_lt_two
      exact (tendsto_inv_atTop_zero.comp h2).congr fun _ ↦ (one_div _).symm
    have hI1_zero : Tendsto (fun α_t : ℝ ↦
        typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
          (xiBig2 η_t Υ σ_sq P_t C_t k)) (𝓝[>] 2) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun α_t ↦ by
        rw [typicalCoverageIntegralI1_def]
        exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦ by
          have : 0 ≤ x := hx.le; positivity) ?_ hdom
      filter_upwards [self_mem_nhdsWithin] with α_t hα
      have hΞ₁ := xiBig1_pos a k hlam hα hb.le hρ0 hρ1 hη.le hΥ.le
      have hle_int : typicalCoverageIntegralI1 α_t (xiBig1 lam_b α_t a b ρ_I η_t Υ k)
            (xiBig2 η_t Υ σ_sq P_t C_t k) ≤
          typicalCoverageIntegralI1 2 (xiBig1 lam_b α_t a b ρ_I η_t Υ k) 0 := by
        rw [typicalCoverageIntegralI1_def, typicalCoverageIntegralI1_def]
        refine setIntegral_mono_on (integrableOn_typicalCoverageIntegrand hΞ₁ hΞ₂)
          (integrableOn_typicalCoverageIntegrand hΞ₁ le_rfl) measurableSet_Ioi fun x hx ↦ ?_
        have hxp : 0 ≤ x ^ α_t := Real.rpow_nonneg hx.le α_t
        have hexp_le : Real.exp (-xiBig2 η_t Υ σ_sq P_t C_t k * x ^ α_t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
        have hfac : 0 ≤ x * Real.exp (-xiBig1 lam_b α_t a b ρ_I η_t Υ k * x ^ 2) := by
          have : 0 < x := hx; positivity
        nlinarith
      have hval := typicalCoverageIntegralI1_two (Ξ₁ := xiBig1 lam_b α_t a b ρ_I η_t Υ k)
        (Ξ₂ := 0) (by linarith)
      rw [add_zero] at hval; exact hle_int.trans_eq hval
    simpa only [mul_zero] using hI1_zero.const_mul ((-1 : ℝ) ^ (k + 1) * (a.choose k : ℝ))
  simpa only [mul_zero] using
    (tendsto_finset_sum_zero (Finset.Icc 1 a) hterm).const_mul (2 * Real.pi * lam_b)

/-- **Refutation of a finite $\Xi_1$ limit as $\alpha_t \to 2^+$ (Corollary 2)**: for every valid
parameter tuple, $\Xi_1(\alpha_t)$ has no finite real limit as $\alpha_t \to 2^+$, refuting the
well-definedness of substituting $\alpha_t = 2$ into Theorem 2's hypergeometric coefficient
$\Xi_1$. -/
theorem not_exists_tendsto_xiBig1_alpha_two {lam_b : ℝ} {a : ℕ} {b ρ_I η_t Υ : ℝ} {k : ℕ}
    (hlam : 0 < lam_b) (ha : 1 ≤ a) (hb : 0 < b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 < η_t) (hΥ : 0 < Υ) (hk : 1 ≤ k) :
    ¬ ∃ L : ℝ, Tendsto (fun α_t : ℝ ↦ xiBig1 lam_b α_t a b ρ_I η_t Υ k) (𝓝[>] 2) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have htop := tendsto_xiBig1_alpha_two_atTop hlam ha hb hρ0 hρ1 hη hΥ hk
  have hgt : ∀ᶠ α_t in 𝓝[>] (2 : ℝ), L + 1 ≤ xiBig1 lam_b α_t a b ρ_I η_t Υ k :=
    htop.eventually (eventually_ge_atTop (L + 1))
  have hlt : ∀ᶠ α_t in 𝓝[>] (2 : ℝ), xiBig1 lam_b α_t a b ρ_I η_t Υ k < L + 1 :=
    hL.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨α_t, h1, h2⟩ := (hgt.and hlt).exists
  linarith

/-- **Refutation of Corollary 2 (``, Eq. (25)) closed-form coverage at
$\alpha_t = 2$**: for every valid positive parameter tuple (`a = 1`) and every finite real
coefficient $\Xi_1$ with $\Xi_1 + \Xi_2 > 0$, the limiting typical-user coverage probability as
$\alpha_t \to 2^+$ does not equal Corollary 2's closed-form expression
$\pi \lambda_b / (\Xi_1 + \Xi_2)$. -/
theorem corollary2_alpha_two_not_tendsto_closed_form {lam_b : ℝ}
    {b ρ_I η_t Υ σ_sq P_t C_t Ξ₁ : ℝ}
    (hlam : 0 < lam_b) (hb : 0 < b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hη : 0 < η_t) (hΥ : 0 < Υ) (hσ : 0 ≤ σ_sq) (hPt : 0 < P_t) (hCt : 0 < C_t)
    (hΞ : 0 < Ξ₁ + xiBig2 η_t Υ σ_sq P_t C_t 1) :
    ¬ Tendsto (fun α_t : ℝ ↦ coverageProbTypical lam_b α_t 1 b ρ_I η_t Υ σ_sq P_t C_t)
      (𝓝[>] 2) (𝓝 (Real.pi * lam_b / (Ξ₁ + xiBig2 η_t Υ σ_sq P_t C_t 1))) := by
  intro hlim
  have hzero := tendsto_coverageProbTypical_alpha_two_zero hlam le_rfl hb hρ0 hρ1 hη hΥ hσ hPt hCt
  have heq : Real.pi * lam_b / (Ξ₁ + xiBig2 η_t Υ σ_sq P_t C_t 1) = 0 :=
    tendsto_nhds_unique hlim hzero
  have hpos : 0 < Real.pi * lam_b / (Ξ₁ + xiBig2 η_t Υ σ_sq P_t C_t 1) :=
    div_pos (mul_pos Real.pi_pos hlam) hΞ
  linarith

/-- **Corollary 3 radial integral evaluation (``, Prudnikov–Brychkov–Marichev
Eq. [2.3.15.4])**: when $\alpha_t = 4$ and $\Xi_2 > 0$,
$I_1 = \frac{1}{4}\sqrt{\frac{\pi}{\Xi_2}}\exp\left(\frac{\Xi_1^2}{4\Xi_2}\right)
\mathrm{erfc}\left(\frac{\Xi_1}{2\sqrt{\Xi_2}}\right)$. -/
theorem typicalCoverageIntegralI1_four (Ξ₁ : ℝ) {Ξ₂ : ℝ} (hΞ₂ : 0 < Ξ₂) :
    typicalCoverageIntegralI1 4 Ξ₁ Ξ₂ =
      (1 / 4 : ℝ) * Real.sqrt (Real.pi / Ξ₂) * Real.exp (Ξ₁ ^ 2 / (4 * Ξ₂)) *
        TauCeti.Real.erfc (Ξ₁ / (2 * Real.sqrt Ξ₂)) := by
  rw [typicalCoverageIntegralI1_def]
  let c : ℝ := (1 / 4 : ℝ) * Real.sqrt (Real.pi / Ξ₂) * Real.exp (Ξ₁ ^ 2 / (4 * Ξ₂))
  let F : ℝ → ℝ := fun x ↦ c * TauCeti.Real.erf (Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F (x * Real.exp (-Ξ₂ * x ^ (4 : ℝ)) * Real.exp (-Ξ₁ * x ^ 2)) x := fun x _ ↦ by
    have herf := HasDerivAt.comp x
      (TauCeti.Real.hasDerivAt_erf (Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂)))
      (((hasDerivAt_pow 2 x).const_mul (Real.sqrt Ξ₂)).add_const (Ξ₁ / (2 * Real.sqrt Ξ₂)))
    refine (herf.const_mul c).congr_deriv ?_
    dsimp only [c]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hΞs : Real.sqrt Ξ₂ ≠ 0 := Real.sqrt_ne_zero'.mpr hΞ₂
    have hexp_arg : Ξ₁ ^ 2 / (4 * Ξ₂) + -(Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂)) ^ 2 =
        -Ξ₂ * x ^ 4 + -Ξ₁ * x ^ 2 := by
      have h1 : Ξ₁ ^ 2 / (4 * Ξ₂) + -(Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂)) ^ 2 =
          Ξ₁ ^ 2 / (4 * Ξ₂) -
            (Real.sqrt Ξ₂ ^ 2 * x ^ 4 + Ξ₁ * x ^ 2 + Ξ₁ ^ 2 / (4 * Real.sqrt Ξ₂ ^ 2)) := by
        field_simp [hΞs]; ring
      rw [h1, Real.sq_sqrt hΞ₂.le]; ring
    rw [show x ^ (4 : ℝ) = x ^ 4 by norm_cast, Real.sqrt_div Real.pi_pos.le]
    calc 1 / 4 * (Real.sqrt Real.pi / Real.sqrt Ξ₂) * Real.exp (Ξ₁ ^ 2 / (4 * Ξ₂)) *
            (2 / Real.sqrt Real.pi *
              Real.exp (-(Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂)) ^ 2) *
              (Real.sqrt Ξ₂ * (2 * x ^ (2 - 1))))
        = x * (Real.exp (Ξ₁ ^ 2 / (4 * Ξ₂)) *
            Real.exp (-(Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂)) ^ 2)) *
            ((Real.sqrt Real.pi / Real.sqrt Ξ₂) * (2 / Real.sqrt Real.pi) *
              Real.sqrt Ξ₂ / 2) := by ring
      _ = x * Real.exp (-Ξ₂ * x ^ 4) * Real.exp (-Ξ₁ * x ^ 2) := by
          rw [← Real.exp_add, hexp_arg, Real.exp_add]; field_simp [hpi, hΞs]
  have hlim : Tendsto F atTop (𝓝 c) := by
    have hquad : Tendsto (fun x : ℝ ↦ Real.sqrt Ξ₂ * x ^ 2 + Ξ₁ / (2 * Real.sqrt Ξ₂))
        atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (Real.sqrt_pos.mpr hΞ₂)).atTop_add tendsto_const_nhds
    simpa [F] using (TauCeti.Real.tendsto_erf_atTop.comp hquad).const_mul c
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by dsimp [F]; fun_prop) hderiv
    (fun x hx ↦ mul_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) (Real.exp_pos _).le) hlim]
  simp only [F, c, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    TauCeti.Real.erfc_def]
  ring

/-- **Corollary 3 (``, Eq. (26), lines 299–305)**: closed-form typical-user coverage
probability for $\alpha_t = 4$. -/
theorem coverageProbTypical_alpha_four (lam_b : ℝ) (a : ℕ) (b ρ_I η_t Υ σ_sq P_t C_t : ℝ)
    (hΞ₂ : ∀ k ∈ Finset.Icc 1 a, 0 < xiBig2 η_t Υ σ_sq P_t C_t k) :
    coverageProbTypical lam_b 4 a b ρ_I η_t Υ σ_sq P_t C_t =
      ∑ k ∈ Finset.Icc 1 a,
        (Real.pi * lam_b / (2 * (-1 : ℝ) ^ (k + 1))) * (a.choose k : ℝ) *
          Real.sqrt (Real.pi / xiBig2 η_t Υ σ_sq P_t C_t k) *
          Real.exp (xiBig1 lam_b 4 a b ρ_I η_t Υ k ^ 2 / (4 * xiBig2 η_t Υ σ_sq P_t C_t k)) *
          TauCeti.Real.erfc
            (xiBig1 lam_b 4 a b ρ_I η_t Υ k / (2 * Real.sqrt (xiBig2 η_t Υ σ_sq P_t C_t k))) := by
  rw [coverageProbTypical_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [typicalCoverageIntegralI1_four _ (hΞ₂ k hk)]
  have hsign : (-1 : ℝ) ^ (k + 1) = 1 / (-1 : ℝ) ^ (k + 1) := by
    rw [eq_div_iff (pow_ne_zero _ (by norm_num))]
    have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination hsq
  conv_lhs => rw [hsign]
  ring

/-! ### 4. Theorem 3: Connected-User Coverage Probability -/

/-- Connected-user fading rate parameter $\eta_c = 1$ from Theorem 3 (line 314). -/
def etaConnected : ℝ := 1

theorem etaConnected_def : etaConnected = 1 := by rfl

/-- Coefficient $\Xi_3 = \frac{\eta_c \gamma_c^{th} \sigma^2}{(a_c - \gamma_c^{th} a_t) P_t C_c}$
from Theorem 3 (lines 312–314). -/
def xiBig3 (η_c γ_c_th σ_sq a_c a_t P_t C_c : ℝ) : ℝ :=
  η_c * γ_c_th * σ_sq / ((a_c - γ_c_th * a_t) * P_t * C_c)

theorem xiBig3_def (η_c γ_c_th σ_sq a_c a_t P_t C_c : ℝ) :
    xiBig3 η_c γ_c_th σ_sq a_c a_t P_t C_c =
      η_c * γ_c_th * σ_sq / ((a_c - γ_c_th * a_t) * P_t * C_c) := by rfl

/-- Coefficient $\Xi_4 = \pi \lambda_b\left({}_2F_1\left(-\frac{2}{\alpha_c}, 1;
1 - \frac{2}{\alpha_c}; -\frac{\eta_c \gamma_c^{th}}{a_c - \gamma_c^{th} a_t}\right) - 1\right)$
from Theorem 3 (line 312), expressed using `gaussHypergeometricPfaff`. -/
def xiBig4 (lam_b α_c η_c γ_c_th a_c a_t : ℝ) : ℝ :=
  Real.pi * lam_b *
    (gaussHypergeometricPfaff (-2 / α_c) 1 (1 - 2 / α_c)
      (-(η_c * γ_c_th / (a_c - γ_c_th * a_t))) - 1)

theorem xiBig4_def (lam_b α_c η_c γ_c_th a_c a_t : ℝ) :
    xiBig4 lam_b α_c η_c γ_c_th a_c a_t =
      Real.pi * lam_b *
        (gaussHypergeometricPfaff (-2 / α_c) 1 (1 - 2 / α_c)
          (-(η_c * γ_c_th / (a_c - γ_c_th * a_t))) - 1) := by rfl

/-- Connected-user coverage probability $P_{\mathrm{cov}, c} = \exp(-\Xi_3 r_c^{\alpha_c})
\exp(-\Xi_4 r_c^2)$ from Theorem 3 (``, Eq. (27), line 310). -/
def coverageProbConnected (lam_b r_c α_c η_c γ_c_th σ_sq a_c a_t P_t C_c : ℝ) : ℝ :=
  Real.exp (-xiBig3 η_c γ_c_th σ_sq a_c a_t P_t C_c * r_c ^ α_c) *
    Real.exp (-xiBig4 lam_b α_c η_c γ_c_th a_c a_t * r_c ^ 2)

theorem coverageProbConnected_def (lam_b r_c α_c η_c γ_c_th σ_sq a_c a_t P_t C_c : ℝ) :
    coverageProbConnected lam_b r_c α_c η_c γ_c_th σ_sq a_c a_t P_t C_c =
      Real.exp (-xiBig3 η_c γ_c_th σ_sq a_c a_t P_t C_c * r_c ^ α_c) *
        Real.exp (-xiBig4 lam_b α_c η_c γ_c_th a_c a_t * r_c ^ 2) := by rfl

/-- **Theorem 3 (``, Eq. (27), lines 307–318)**: multiplying the AWGN survival factor
by `interferenceLaplaceConnected` yields `coverageProbConnected`. -/
theorem coverageProbConnected_eq_noise_mul_laplace (lam_b : ℝ) {r_c : ℝ} (hrc : 0 < r_c)
    (α_c η_c γ_c_th σ_sq a_c a_t : ℝ) {P_t C_c : ℝ} (hPt : P_t ≠ 0) (hCc : C_c ≠ 0) :
    Real.exp (-(η_c * γ_c_th * r_c ^ α_c * σ_sq / ((a_c - γ_c_th * a_t) * P_t * C_c))) *
        interferenceLaplaceConnected lam_b r_c α_c P_t C_c
          (η_c * γ_c_th * r_c ^ α_c / ((a_c - γ_c_th * a_t) * P_t * C_c)) =
      coverageProbConnected lam_b r_c α_c η_c γ_c_th σ_sq a_c a_t P_t C_c := by
  have hrc_pow : r_c ^ α_c ≠ 0 := (Real.rpow_pos_of_pos hrc α_c).ne'
  rw [coverageProbConnected_def, interferenceLaplaceConnected_def, xiBig3_def, xiBig4_def, xi3_def,
    show -(η_c * γ_c_th * r_c ^ α_c * σ_sq / ((a_c - γ_c_th * a_t) * P_t * C_c)) =
      -(η_c * γ_c_th * σ_sq / ((a_c - γ_c_th * a_t) * P_t * C_c)) * r_c ^ α_c by ring,
    show -(P_t * C_c / r_c ^ α_c) *
      (η_c * γ_c_th * r_c ^ α_c / ((a_c - γ_c_th * a_t) * P_t * C_c)) =
      -(η_c * γ_c_th / (a_c - γ_c_th * a_t)) by field_simp [hrc_pow, hPt, hCc]]
  congr 2; ring

/-- **End-to-end probabilistic Theorem 3 (``, Eq. (27))**: for a connected user at
distance $r_c > 0$ with Rayleigh small-scale fading power `hcSq` independent of a marked 2-D HPPP
interference process `M`, $\Pr\{\gamma_c > \gamma_c^{th}\}$ equals `coverageProbConnected`. -/
theorem coverageProbConnected_eq_hppp_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {hcSq : Ω → ℝ} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b r_c α_c γ_c_th σ_sq a_c a_t P_t C_c : ℝ}
    (hhc : HasLaw hcSq (expMeasure 1) P)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hind : IndepFun hcSq M P)
    (hlam : 0 ≤ lam_b) (hrc : 0 < r_c) (hα : 2 < α_c) (hγ : 0 ≤ γ_c_th) (hσ : 0 < σ_sq)
    (ha : 0 < a_c - γ_c_th * a_t) (hat : 0 < a_t) (hPt : 0 < P_t) (hCc : 0 < C_c) :
    P.real {ω | γ_c_th < sinrConnected a_c a_t P_t (hcSq ω) (C_c * r_c ^ (-α_c))
        (P_t * C_c * (exteriorPowerLawShotNoise M r_c α_c ω).toReal) σ_sq} =
      coverageProbConnected lam_b r_c α_c etaConnected γ_c_th σ_sq a_c a_t P_t C_c := by
  let _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let I_c : Ω → ℝ := fun ω ↦ P_t * C_c * (exteriorPowerLawShotNoise M r_c α_c ω).toReal
  let T : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun μ ↦
    γ_c_th * r_c ^ α_c * (P_t * C_c * (exteriorPowerLawShotNoise id r_c α_c μ).toReal + σ_sq) /
      ((a_c - γ_c_th * a_t) * P_t * C_c)
  have hT_meas : Measurable T := by
    have hm := (measurable_exteriorPowerLawShotNoise measurable_id r_c α_c).ennreal_toReal
    fun_prop
  let Z : Ω → ℝ := T ∘ M
  have hZ_eq : ∀ ω, Z ω =
      γ_c_th * r_c ^ α_c * (I_c ω + σ_sq) / ((a_c - γ_c_th * a_t) * P_t * C_c) := fun ω ↦ by
    dsimp only [Z, T, Function.comp_apply, I_c]; rw [exteriorPowerLawShotNoise_comp]
  have hIc_nn : ∀ ω, 0 ≤ I_c ω :=
    fun _ ↦ mul_nonneg (mul_nonneg hPt.le hCc.le) ENNReal.toReal_nonneg
  have hr : 0 < r_c ^ α_c := Real.rpow_pos_of_pos hrc α_c
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    have hW : 0 < I_c ω + σ_sq := by linarith [hIc_nn ω]
    rw [hZ_eq]; positivity
  have hae_set :
      ({ω | γ_c_th < sinrConnected a_c a_t P_t (hcSq ω) (C_c * r_c ^ (-α_c)) (I_c ω) σ_sq} :
          Set Ω) =ᵐ[P] {ω | Z ω < hcSq ω} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hhc] with ω hω
    rw [hZ_eq]; exact sinrConnected_gt_iff ha hat hPt hCc hrc hω.le (by linarith [hIc_nn ω])
  rw [measureReal_congr hae_set,
    measureReal_gt_of_indepFun hhc (hT_meas.comp hM.measurable) (hind.comp measurable_id hT_meas)]
  let s_c : ℝ := etaConnected * γ_c_th * r_c ^ α_c / ((a_c - γ_c_th * a_t) * P_t * C_c)
  have hpt : ∀ ω, (expMeasure 1).real (Ioi (Z ω)) =
      Real.exp (-(etaConnected * γ_c_th * r_c ^ α_c * σ_sq /
        ((a_c - γ_c_th * a_t) * P_t * C_c))) * Real.exp (-(s_c * I_c ω)) := fun ω ↦ by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (Z ω),
      ite_eq_left_iff.mpr fun h ↦ (h (hZ_nn ω)).elim, ← Real.exp_add]
    congr 1; rw [hZ_eq]; dsimp only [s_c]; rw [etaConnected_def]; ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    interferenceLaplaceConnected_eq_hppp_laplace hM hlam hrc hα hPt.le hCc.le
      (by dsimp only [s_c]; rw [etaConnected_def]; positivity)]
  exact coverageProbConnected_eq_noise_mul_laplace lam_b hrc α_c etaConnected γ_c_th σ_sq a_c a_t
    hPt.ne' hCc.ne'

/-! ### 5. Section V Joint Non-Vacuity and Probabilistic Model Witnesses -/

/-- **Intended-domain joint non-vacuity verification on Section V benchmark parameters**
(`double.tex` line 324). -/
theorem sectionV_benchmark_joint_hypotheses :
    let α_t : ℝ := 4
    let α_c : ℝ := 4
    let lam_b : ℝ := 1 / (300 ^ 2 * Real.pi)
    let γ_SIC_th : ℝ := 1 / 100
    let γ_t_th : ℝ := 1 / 100
    let γ_c_th : ℝ := 1 / 100
    let a_c : ℝ := 6 / 10
    let a_t : ℝ := 4 / 10
    let a : ℕ := 5
    let b : ℝ := 5
    let ρ_I : ℝ := 1 / 2
    let σ_sq : ℝ := 1 / 10 ^ 9
    let P_t : ℝ := 1 / 10
    let C_t : ℝ := 1
    2 < α_t ∧ 2 < α_c ∧ 0 < lam_b ∧ a_c + a_t = 1 ∧ 0 < a_t ∧ a_t < a_c ∧
      0 < a_c - γ_SIC_th * a_t ∧ 0 < a_c - γ_c_th * a_t ∧
      upsilonThreshold γ_SIC_th γ_t_th a_c a_t = 1 / 40 ∧
      (∀ k ∈ Finset.Icc 1 a,
        0 < xiBig1 lam_b α_t a b ρ_I (etaTypical a b)
          (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) k) ∧
      (∀ k ∈ Finset.Icc 1 a,
        0 < xiBig2 (etaTypical a b) (upsilonThreshold γ_SIC_th γ_t_th a_c a_t) σ_sq P_t C_t k) := by
  have hlam : 0 < (1 : ℝ) / (300 ^ 2 * Real.pi) := by positivity
  have hUps : upsilonThreshold (1 / 100) (1 / 100) (6 / 10) (4 / 10) = 1 / 40 := by
    rw [upsilonThreshold_def]; norm_num
  have hη : 0 < etaTypical 5 5 := etaTypical_pos 5 (by norm_num)
  refine ⟨by norm_num, by norm_num, hlam, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hUps, ?_, ?_⟩
  · intro k _; rw [hUps]
    exact xiBig1_pos 5 k hlam (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη.le
      (by norm_num)
  · intro k hk; rw [hUps]
    exact xiBig2_pos hη (by norm_num) (by norm_num) (by norm_num) one_pos (Finset.mem_Icc.mp hk).1

/-- **Large-threshold regime non-vacuity witness ($u \ge 1$)**: valid NOMA parameters where the
fourth hypergeometric argument in `xiBig4` lies outside the power-series unit disk ($|z| =
  5 \ge 1$). -/
theorem large_threshold_regime_joint_hypotheses :
    let α_c : ℝ := 4
    let lam_b : ℝ := 1 / (300 ^ 2 * Real.pi)
    let γ_c_th : ℝ := 1
    let a_c : ℝ := 6 / 10
    let a_t : ℝ := 4 / 10
    2 < α_c ∧ 0 < lam_b ∧ a_c + a_t = 1 ∧ 0 < a_t ∧ a_t < a_c ∧
      0 < a_c - γ_c_th * a_t ∧
      1 ≤ |-(etaConnected * γ_c_th / (a_c - γ_c_th * a_t))| := by
  refine ⟨by norm_num, by positivity, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [etaConnected_def]; norm_num

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  exact Measure.map_id

private lemma indepFun_comp_map {Ω Ω' β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Ω → Ω'} {f : Ω' → β} {g : Ω' → γ} (hp : Measurable p) (hf : Measurable f)
    (hg : Measurable g) (hind : IndepFun f g (P.map p)) :
    IndepFun (f ∘ p) (g ∘ p) P := by
  let _ : IsProbabilityMeasure (P.map p) :=
    ⟨by rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hp).aemeasurable (hg.comp hp).aemeasurable,
    ← Measure.map_map hf hp, ← Measure.map_map hg hp,
    ← (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind,
    Measure.map_map (hf.prodMk hg) hp]
  rfl

/-- **Probabilistic model existence witness for Theorems 2 and 3**: for any $\lambda_b > 0$,
$a \ge 1$, and $b > 0$, constructs a genuine probability space `(Ω, P)` carrying independent
fading powers `hcSq`, `fBuSq` and marked 2-D HPPPs `M₂`, `M₃` satisfying all hypotheses of
Theorems 2 and 3 simultaneously. -/
theorem exists_hppp_model_witness {lam_b : ℝ} {a : ℕ} {b : ℝ}
    (hlam : 0 < lam_b) (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hcSq fBuSq : Ω → ℝ) (M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      HasLaw hcSq (expMeasure 1) P ∧
      HasLaw fBuSq (gammaMeasure (a : ℝ) b⁻¹) P ∧
      TauCeti.Probability.IsPoissonRandomMeasure P M₂
        ((hpppIntensity lam_b).prod (expMeasure 1)) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P M₃
        ((hpppIntensity lam_b).prod (gammaMeasure (a : ℝ) b⁻¹)) ∧
      IndepFun hcSq M₂ P ∧
      IndepFun fBuSq (fun ω ↦ (M₂ ω, M₃ ω)) P ∧
      IndepFun M₂ M₃ P := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (a : ℝ) b⁻¹) :=
    isProbabilityMeasure_gammaMeasure ha_pos (inv_pos.mpr hb)
  have hsf_hppp : SigmaFinite (hpppIntensity lam_b) := by
    let rlam : ℝ≥0 := ⟨lam_b, hlam.le⟩
    rw [show hpppIntensity lam_b = rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2))) by
      rw [hpppIntensity_def, ENNReal.ofReal_eq_coe_nnreal hlam.le]; rfl]
    infer_instance
  let Λ₂ := (hpppIntensity lam_b).prod (expMeasure 1)
  let Λ₃ := (hpppIntensity lam_b).prod (gammaMeasure (a : ℝ) b⁻¹)
  let MS := Measure (EuclideanSpace ℝ (Fin 2) × ℝ)
  let P₃ : Measure (MS × MS) := Λ₂.poissonLaw.prod Λ₃.poissonLaw
  let P₂ : Measure (ℝ × (MS × MS)) := (gammaMeasure (a : ℝ) b⁻¹).prod P₃
  let P : Measure (ℝ × ℝ × (MS × MS)) := (expMeasure 1).prod P₂
  have hmap_snd : P.map Prod.snd = P₂ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_snd2 : P.map (Prod.snd ∘ Prod.snd) = P₃ := by
    rw [← Measure.map_map measurable_snd measurable_snd, hmap_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hlaw_hc : HasLaw (Prod.fst : ℝ × ℝ × (MS × MS) → ℝ) (expMeasure 1) P :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlaw_fBu : HasLaw (Prod.fst ∘ Prod.snd : ℝ × ℝ × (MS × MS) → ℝ)
      (gammaMeasure (a : ℝ) b⁻¹) P :=
    ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
      rw [← Measure.map_map measurable_fst measurable_snd, hmap_snd,
        Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlaw_M2 : HasLaw (Prod.fst ∘ (Prod.snd ∘ Prod.snd) : ℝ × ℝ × (MS × MS) → MS)
      Λ₂.poissonLaw P :=
    ⟨(measurable_fst.comp (measurable_snd.comp measurable_snd)).aemeasurable, by
      rw [← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd), hmap_snd2,
        Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlaw_M3 : HasLaw (Prod.snd ∘ (Prod.snd ∘ Prod.snd) : ℝ × ℝ × (MS × MS) → MS)
      Λ₃.poissonLaw P :=
    ⟨(measurable_snd.comp (measurable_snd.comp measurable_snd)).aemeasurable, by
      rw [← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd), hmap_snd2,
        Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact ⟨ℝ × ℝ × (MS × MS), inferInstance, P, inferInstance,
    Prod.fst, Prod.fst ∘ Prod.snd, Prod.fst ∘ (Prod.snd ∘ Prod.snd),
    Prod.snd ∘ (Prod.snd ∘ Prod.snd), hlaw_hc, hlaw_fBu,
    (TauCeti.Probability.isPoissonRandomMeasure_iff_hasLaw_poissonLaw
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).mpr hlaw_M2,
    (TauCeti.Probability.isPoissonRandomMeasure_iff_hasLaw_poissonLaw
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).mpr hlaw_M3,
    (indepFun_prod_fst_snd (expMeasure 1) P₂).comp measurable_id
      (measurable_fst.comp measurable_snd),
    indepFun_comp_map measurable_snd measurable_fst measurable_snd
      (by rw [hmap_snd]; exact indepFun_prod_fst_snd (gammaMeasure (a : ℝ) b⁻¹) P₃),
    indepFun_comp_map (measurable_snd.comp measurable_snd) measurable_fst measurable_snd
      (by rw [hmap_snd2]; exact indepFun_prod_fst_snd Λ₂.poissonLaw Λ₃.poissonLaw)⟩

end Papers.arxiv_2103_02450

end
