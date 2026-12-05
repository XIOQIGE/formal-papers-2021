module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, "SIRSi-Vaccine dynamical model for Covid-19 pandemic",
arXiv:2104.07402 (v1), https://arxiv.org/abs/2104.07402. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07402.Models
public import Papers.arxiv_2104_07402.StabilityBridges
public import Papers.arxiv_2104_07402.SIRSiVaccineEquilibria
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# SIRSi-Vaccine Stability, Instability, and Transcritical Dichotomy (`arXiv:2104.07402v1`)

This module formalizes the stability and bifurcation analysis of the reduced three-compartment
SIRSi-Vaccine model (`Papers.arxiv_2104_07402.sirsiVaccineReducedField`) from Section 3.2
(``, lines 722–772) and Section 6 (``) of
Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira,
*SIRSi-Vaccine dynamical model for Covid-19 pandemic* (`arXiv:2104.07402v1`):

1. **Disease-free spectrum and stability/instability regimes**:
   closed-form Jacobian eigenvalues $\lambda_1 = -(\gamma + \mu + \omega)$,
   $\lambda_2 = -(\beta_1 + \beta_2 + \mu) + \alpha(1 - \theta)\frac{\mu + \gamma}{\mu + \gamma +
   \omega}$,
   and $\lambda_3 = -(\beta_3 + \mu)$, Hurwitz equivalence and nonlinear local asymptotic /
   exponential stability for $\omega > (R_0 - 1)(\mu + \gamma)$, nonlinear Lyapunov instability
   for $0 \le \omega < (R_0 - 1)(\mu + \gamma)$, and critical-threshold simplex Lyapunov
   stability at $\omega = (R_0 - 1)(\mu + \gamma)$.
2. **Analytical cubic Routh–Hurwitz proof of endemic local asymptotic stability**:
   closed-form endemic Jacobian determinant and analytical proof that $P_{e2}$ is Hurwitz stable,
   locally asymptotically stable, and simplex-exponentially stable whenever
   $\omega < (R_0 - 1)(\mu + \gamma)$ ($\psi > 0$).
3. **Supercritical-$\omega$ disproofs and transcritical dichotomy**:
   proofs that $\lambda_3 < 0$ holds unconditionally without implying $\omega >
   \omega_{\mathrm{crit}}$,
   that $P_{e2}$ lies outside `Papers.arxiv_2104_07402.sirsiReducedSimplex` with positive
   Jacobian determinant and is neither Lyapunov stable nor locally asymptotically stable when
   $\omega > (R_0 - 1)(\mu + \gamma)$, and the complete transcritical dichotomy.

## Formalization notes

- Following Eqs. ``–``, line 736 writes $\lambda_3$ for
  $\lambda_2$ in connection with ``, and line 746 writes $P_{e2}$
  for $P_{df2}$. See `Papers.arxiv_2104_07402.sirsiVaccineEig2_neg_iff`,
  `Papers.arxiv_2104_07402.not_threshold_of_sirsiVaccineEig3_neg`,
  `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree`, and
  `Papers.arxiv_2104_07402.not_isLocallyAsymptoticallyStable_sirsiVaccineEndemic_of_gt`.
- At equality $\omega = (R_0 - 1)(\mu + \gamma)$ in ``
  (cf. Section 6 lines 1160–1161), $P_{df2}$ is Lyapunov stable relative to
  `Papers.arxiv_2104_07402.sirsiReducedSimplex`
  (`Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold`).
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Filter Matrix Metric Polynomial Set Topology

/-! ## 3. Disease-Free Eigenvalues, Stability, Instability, and Critical Boundary -/

section DiseaseFreeStability

private lemma sirsiVaccinePsi_num_eq_mul_sub {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ : ℝ} (ω : ℝ)
    (hβ : β₁ + β₂ + μ ≠ 0) :
    α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω) =
      (β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω) := by
  rw [sirsiVaccineThreshold_eq]
  field_simp
  ring

private lemma sirsiVaccinePsi_denom_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
  add_pos_of_pos_of_nonneg
    (mul_pos (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hβ₁ hβ₂) hγ) hμ)
      (add_pos_of_nonneg_of_pos hβ₃ hμ))
    (mul_nonneg hβ₂ hγ)

/-- First Jacobian eigenvalue $\lambda_1 = -(\gamma + \mu + \omega)$ at the disease-free state
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`. -/
def sirsiVaccineEig1 (μ γ ω : ℝ) : ℝ := -(γ + μ + ω)

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineEig1`. -/
theorem sirsiVaccineEig1_def (μ γ ω : ℝ) : sirsiVaccineEig1 μ γ ω = -(γ + μ + ω) := by rfl

/-- Second Jacobian eigenvalue
$\lambda_2 = -(\beta_1 + \beta_2 + \mu) + \alpha(1 - \theta)\frac{\mu + \gamma}{\mu + \gamma +
\omega}$ at the disease-free state `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`. -/
noncomputable def sirsiVaccineEig2 (μ γ α θ β₁ β₂ ω : ℝ) : ℝ :=
  -(β₁ + β₂ + μ) + α * (1 - θ) * ((μ + γ) / (μ + γ + ω))

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineEig2`. -/
theorem sirsiVaccineEig2_def (μ γ α θ β₁ β₂ ω : ℝ) :
    sirsiVaccineEig2 μ γ α θ β₁ β₂ ω =
      -(β₁ + β₂ + μ) + α * (1 - θ) * ((μ + γ) / (μ + γ + ω)) := by rfl

/-- Third Jacobian eigenvalue $\lambda_3 = -(\beta_3 + \mu)$ at the disease-free state
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`. -/
def sirsiVaccineEig3 (μ β₃ : ℝ) : ℝ := -(β₃ + μ)

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineEig3`. -/
theorem sirsiVaccineEig3_def (μ β₃ : ℝ) : sirsiVaccineEig3 μ β₃ = -(β₃ + μ) := by rfl

/-- **Characteristic polynomial of `Papers.arxiv_2104_07402.sirsiVaccineJacobian` at
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` **:
because the Jacobian at $P_{df2}$ has vanishing $(1, 0)$, $(2, 0)$, and $(1, 2)$ entries, its
characteristic polynomial factors unconditionally into linear factors with roots
`Papers.arxiv_2104_07402.sirsiVaccineEig1`, `Papers.arxiv_2104_07402.sirsiVaccineEig2`,
  and `Papers.arxiv_2104_07402.sirsiVaccineEig3`. -/
theorem charpoly_sirsiVaccineJacobian_sirsiVaccineDiseaseFree (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω (sirsiVaccineDiseaseFree μ γ ω)).charpoly =
      (X - C (sirsiVaccineEig1 μ γ ω)) *
        (X - C (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω)) *
        (X - C (sirsiVaccineEig3 μ β₃)) := by
  set J := sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω (sirsiVaccineDiseaseFree μ γ ω)
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [J, sirsiVaccineJacobian_apply_zero_zero, sirsiVaccineJacobian_apply_zero_one,
    sirsiVaccineJacobian_apply_zero_two, sirsiVaccineJacobian_apply_one_zero,
    sirsiVaccineJacobian_apply_one_one, sirsiVaccineJacobian_apply_one_two,
    sirsiVaccineJacobian_apply_two_zero, sirsiVaccineJacobian_apply_two_one,
    sirsiVaccineJacobian_apply_two_two, sirsiVaccineDiseaseFree_apply_zero,
    sirsiVaccineDiseaseFree_apply_one, sirsiVaccineEig1_def, sirsiVaccineEig2_def,
    sirsiVaccineEig3_def, mul_zero, zero_mul, sub_zero, add_zero,
    map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- Whenever $0 < \gamma + \mu + \omega$ , the first disease-free eigenvalue
`Papers.arxiv_2104_07402.sirsiVaccineEig1`
is strictly negative. -/
theorem sirsiVaccineEig1_neg {μ γ ω : ℝ} (hγμω : 0 < γ + μ + ω) :
    sirsiVaccineEig1 μ γ ω < 0 := by
  rw [sirsiVaccineEig1_def]
  exact neg_lt_zero.mpr hγμω

/-- Whenever $0 < \beta_3 + \mu$ , the third disease-free eigenvalue
`Papers.arxiv_2104_07402.sirsiVaccineEig3` is
strictly negative. -/
theorem sirsiVaccineEig3_neg {μ β₃ : ℝ} (hβ₃μ : 0 < β₃ + μ) :
    sirsiVaccineEig3 μ β₃ < 0 := by
  rw [sirsiVaccineEig3_def]
  exact neg_lt_zero.mpr hβ₃μ

/-- **Counterexample to the literal $\lambda_3$ slip**: whenever $0 < \beta_3 + \mu$ and
$\omega \le (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`), the
third disease-free eigenvalue `Papers.arxiv_2104_07402.sirsiVaccineEig3` is strictly negative
while the supercritical vaccination threshold $\omega > (R_0 - 1)(\mu + \gamma)$ fails. -/
theorem not_threshold_of_sirsiVaccineEig3_neg {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hβ₃μ : 0 < β₃ + μ) (hω : ω ≤ sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    sirsiVaccineEig3 μ β₃ < 0 ∧ ¬ sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω :=
  ⟨sirsiVaccineEig3_neg hβ₃μ, not_lt_of_ge hω⟩

/-- **Sign characterization of the bifurcation eigenvalue $\lambda_2$** (noting the typographical
slips in the source prose where $\lambda_3$ is written for $\lambda_2$ and $P_{e2}$ for $P_{df2}$):
under $0 < \mu + \gamma + \omega$ and $0 < \beta_1 + \beta_2 + \mu$ ,
`Papers.arxiv_2104_07402.sirsiVaccineEig2` is
strictly negative iff $\omega > (R_0 - 1)(\mu +
  \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccineEig2_neg_iff {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ ω : ℝ}
    (hμγω : 0 < μ + γ + ω) (hβ : 0 < β₁ + β₂ + μ) :
    sirsiVaccineEig2 μ γ α θ β₁ β₂ ω < 0 ↔ sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω := by
  have hmul :
      sirsiVaccineEig2 μ γ α θ β₁ β₂ ω * (μ + γ + ω) =
        (β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω) := by
    rw [sirsiVaccineEig2_def, ← sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne', add_mul,
      mul_assoc, div_mul_cancel₀ _ hμγω.ne']
    ring
  rw [← mul_lt_mul_iff_left₀ hμγω, zero_mul, hmul]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hβ.le),
    fun h ↦ mul_neg_of_pos_of_neg hβ (sub_neg.mpr h)⟩

/-- Dual sign characterization for $\lambda_2 > 0$: under $0 < \mu + \gamma + \omega$ and
$0 < \beta_1 + \beta_2 + \mu$ , `Papers.arxiv_2104_07402.sirsiVaccineEig2` is strictly positive
if and only if
$\omega < (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccineEig2_pos_iff {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ ω : ℝ}
    (hμγω : 0 < μ + γ + ω) (hβ : 0 < β₁ + β₂ + μ) :
    0 < sirsiVaccineEig2 μ γ α θ β₁ β₂ ω ↔ ω < sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  have hmul :
      sirsiVaccineEig2 μ γ α θ β₁ β₂ ω * (μ + γ + ω) =
        (β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω) := by
    rw [sirsiVaccineEig2_def, ← sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne', add_mul,
      mul_assoc, div_mul_cancel₀ _ hμγω.ne']
    ring
  rw [← mul_lt_mul_iff_left₀ hμγω, zero_mul, hmul, mul_pos_iff_of_pos_left hβ, sub_pos]

/-- **Hurwitz stability characterization of $P_{df2}$**: under $0 < \gamma + \mu + \omega$,
$0 < \beta_3 + \mu$, and $0 < \beta_1 + \beta_2 + \mu$, the Jacobian at
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Hurwitz stable if and only if
$\omega > (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineDiseaseFree_iff
    {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ ω : ℝ}
    (hγμω : 0 < γ + μ + ω) (hβ₃μ : 0 < β₃ + μ) (hβ : 0 < β₁ + β₂ + μ) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineDiseaseFree μ γ ω)).IsHurwitzStable ↔
      sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω := by
  have hμγω : 0 < μ + γ + ω := by linarith [hγμω]
  rw [Matrix.isHurwitzStable_iff, charpoly_sirsiVaccineJacobian_sirsiVaccineDiseaseFree,
    ← sirsiVaccineEig2_neg_iff α θ hμγω hβ]
  constructor
  · intro hall
    have hz : aeval (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω : ℂ)
        ((X - C (sirsiVaccineEig1 μ γ ω)) *
          (X - C (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω)) *
          (X - C (sirsiVaccineEig3 μ β₃))) = 0 := by
      simp only [map_mul, map_sub, aeval_X, aeval_C]
      change _ * ((sirsiVaccineEig2 μ γ α θ β₁ β₂ ω : ℂ) -
        (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω : ℂ)) * _ = 0
      simp
    simpa only [Complex.ofReal_re] using hall (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω : ℂ) hz
  · intro hlam2 z hz
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at hz
    rcases hz with (h1 | h2) | h3
    · have hzr : z = (sirsiVaccineEig1 μ γ ω : ℂ) := sub_eq_zero.mp h1
      simpa only [hzr, Complex.ofReal_re] using sirsiVaccineEig1_neg hγμω
    · have hzr : z = (sirsiVaccineEig2 μ γ α θ β₁ β₂ ω : ℂ) := sub_eq_zero.mp h2
      simpa only [hzr, Complex.ofReal_re] using hlam2
    · have hzr : z = (sirsiVaccineEig3 μ β₃ : ℂ) := sub_eq_zero.mp h3
      simpa only [hzr, Complex.ofReal_re] using sirsiVaccineEig3_neg hβ₃μ

/-- **Nonlinear local asymptotic and exponential stability of $P_{df2}$**: when
$0 < \gamma + \mu + \omega$, $0 < \beta_3 + \mu$, $0 < \beta_1 + \beta_2 + \mu$, and
$\omega > (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`), the
disease-free equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and
both exponentially and asymptotically stable on `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hγμω : 0 < γ + μ + ω) (hβ₃μ : 0 < β₃ + μ) (hβ : 0 < β₁ + β₂ + μ)
    (hω : sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω) :
    IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      IsAsympStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineDiseaseFree μ γ ω) := by
  have hμγω_ne : μ + γ + ω ≠ 0 := by linarith [hγμω]
  have hJ : (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineDiseaseFree μ γ ω)).IsHurwitzStable :=
    (isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineDiseaseFree_iff α θ hγμω hβ₃μ hβ).mpr hω
  obtain ⟨hlas, hdom⟩ :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
      (sirsiVaccineReducedField_sirsiVaccineDiseaseFree α θ β₁ β₂ β₃ hμγω_ne)
      (hasFDerivAt_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (sirsiVaccineDiseaseFree μ γ ω))
      hJ
  exact ⟨hlas, hdom sirsiReducedSimplex⟩

private lemma sirsiVaccine_mul_one_sub_pos_of_lt_threshold {μ γ α θ β₁ β₂ ω : ℝ}
    (hμγ : 0 < μ + γ) (hβ : 0 < β₁ + β₂ + μ) (hω : 0 ≤ ω)
    (hlt : ω < sirsiVaccineThreshold μ γ α θ β₁ β₂) : 0 < α * (1 - θ) := by
  rw [sirsiVaccineThreshold_def] at hlt
  have hR₀_sub : 0 < sirsiBasicReproductionNumber μ α θ β₁ β₂ - 1 :=
    pos_of_mul_pos_left (hω.trans_lt hlt) hμγ.le
  have hR₀ : 1 < α * (1 - θ) / (β₁ + β₂ + μ) := by
    rw [← sirsiBasicReproductionNumber_def]; linarith
  exact hβ.trans ((one_lt_div hβ).mp hR₀)

/-- **Nonlinear Lyapunov instability of $P_{df2}$ below the critical vaccination threshold**: when
$0 \le \mu$, $0 \le \gamma$, $0 < \mu + \gamma$, $0 \le \beta_1$, $0 \le \beta_2$,
$0 \le \beta_3$, $0 < \beta_1 + \beta_2 + \mu$, $0 \le \omega$, and
$\omega < (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`),
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is
neither Lyapunov stable relative to `Papers.arxiv_2104_07402.sirsiReducedSimplex` nor Lyapunov
stable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isLyapunovStable_sirsiVaccineDiseaseFree_of_lt
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hμγ : 0 < μ + γ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hβ : 0 < β₁ + β₂ + μ)
    (hω : 0 ≤ ω) (hlt : ω < sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    ¬ IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree μ γ ω) ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) := by
  have hμγω : 0 < μ + γ + ω := add_pos_of_pos_of_nonneg hμγ hω
  have hαθ : 0 < α * (1 - θ) := sirsiVaccine_mul_one_sub_pos_of_lt_threshold hμγ hβ hω hlt
  have hlam2 : 0 < sirsiVaccineEig2 μ γ α θ β₁ β₂ ω :=
    (sirsiVaccineEig2_pos_iff α θ hμγω hβ).mpr hlt
  have hrate : 0 < α * (1 - θ) * ((μ + γ) / (μ + γ + ω)) - (β₁ + β₂ + μ) := by
    rw [sirsiVaccineEig2_def] at hlam2; linarith
  exact not_isLyapunovStableOn_sirsiVaccineDiseaseFree_of_rate_pos
    hμ hγ hαθ hβ₁ hβ₂ hβ₃ hω (sirsiVaccineDiseaseFree_def μ γ ω)
    (div_pos hμγ hμγω) ((div_le_one hμγω).mpr (le_add_of_nonneg_right hω)) hrate

private lemma sirsiVaccine_abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

private lemma sirsiVaccine_hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) s t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma sirsiVaccine_coord_zero_one_le_of_eq_threshold
    {μ γ α θ β₁ β₂ β₃ ω r : ℝ}
    (hγ : 0 ≤ γ) (hm : 0 < μ + γ + ω) (ha : 0 < α * (1 - θ))
    (ha_sStar : α * (1 - θ) * ((μ + γ) / (μ + γ + ω)) = β₁ + β₂ + μ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      sirsiReducedSimplex x₀ x)
    (hr : 0 ≤ r) (hu0 : x₀ 0 - (μ + γ) / (μ + γ + ω) ≤ r) :
    (∀ t ≥ 0, x t 0 - (μ + γ) / (μ + γ + ω) ≤ r * Real.exp (-(μ + γ + ω) * t)) ∧
      (∀ t ≥ 0, x t 1 ≤ x₀ 1 * Real.exp (α * (1 - θ) * r / (μ + γ + ω))) := by
  set m : ℝ := μ + γ + ω
  set a : ℝ := α * (1 - θ)
  set sStar : ℝ := (μ + γ) / m
  have hm_sStar : m * sStar = μ + γ := mul_div_cancel₀ (μ + γ) hm.ne'
  have hu_le : ∀ t ≥ 0, x t 0 - sStar ≤ r * Real.exp (-m * t) := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ x s 0 - sStar) (Ici 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).sub
        continuousOn_const
    have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ x τ 0 - sStar)
        (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 0) (Ici s) s :=
      fun s hs ↦ (sirsiVaccine_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 0).sub_const _
    have hineq : ∀ s ∈ Ici (0 : ℝ),
        sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 0 ≤ -m * (x s 0 - sStar) := fun s hs ↦ by
      obtain ⟨hx0, hx1, hx2, _⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain hs)
      rw [sirsiVaccineReducedField_apply_zero]
      change μ + γ - a * x s 0 * x s 1 - m * x s 0 - γ * x s 1 - γ * x s 2 ≤ -m * (x s 0 - sStar)
      have ha01 : 0 ≤ a * x s 0 * x s 1 := mul_nonneg (mul_nonneg ha.le hx0) hx1
      have hγ1 : 0 ≤ γ * x s 1 := mul_nonneg hγ hx1
      have hγ2 : 0 ≤ γ * x s 2 := mul_nonneg hγ hx2
      linarith
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hderiv hineq ht
    rw [hx.apply_zero, sub_zero] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hu0 (Real.exp_pos _).le)
  refine ⟨hu_le, fun t ht ↦ ?_⟩
  let E : ℝ → ℝ := fun s ↦ Real.exp (a * r / m * Real.exp (-m * s))
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (E s * (-(a * r * Real.exp (-m * s)))) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -m * τ) (-m) s :=
      ((hasDerivAt_id' s).const_mul (-m)).congr_deriv (mul_one (-m))
    have h2 : HasDerivAt (fun τ : ℝ ↦ a * r / m * Real.exp (-m * τ))
        (-(a * r * Real.exp (-m * s))) s := by
      refine (h1.exp.const_mul (a * r / m)).congr_deriv ?_
      field_simp [hm.ne']
    exact h2.exp
  have hcont_g : ContinuousOn (fun s ↦ x s 1 * E s) (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).mul
      (fun s _ ↦ (hE_deriv s).continuousAt.continuousWithinAt)
  have hderiv_g : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ x τ 1 * E τ)
      (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 1 * E s +
        x s 1 * (E s * (-(a * r * Real.exp (-m * s))))) (Ici s) s :=
    fun s hs ↦ (sirsiVaccine_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 1).mul
      (hE_deriv s).hasDerivWithinAt
  have hineq_g : ∀ s ∈ Ici (0 : ℝ),
      sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 1 * E s +
        x s 1 * (E s * (-(a * r * Real.exp (-m * s)))) ≤ -(0 : ℝ) * (x s 1 * E s) :=
    fun s hs ↦ by
      obtain ⟨_, hx1, _, _⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain hs)
      have hE_nn : 0 ≤ E s := (Real.exp_pos _).le
      have hv1 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 1 =
          a * (x s 0 - sStar) * x s 1 := by
        rw [sirsiVaccineReducedField_apply_one, ← ha_sStar]; ring
      have hfac : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (x s) 1 * E s +
          x s 1 * (E s * (-(a * r * Real.exp (-m * s)))) =
          a * (x s 0 - sStar - r * Real.exp (-m * s)) * (x s 1 * E s) := by
        rw [hv1]; ring
      rw [hfac, neg_zero, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (hu_le s hs)))
        (mul_nonneg hx1 hE_nn)
  have hle_g := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont_g hderiv_g hineq_g ht
  simp only [hx.apply_zero, mul_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, E] at hle_g
  obtain ⟨_, hxt1_nn, _, _⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain ht)
  have hone_le_E : 1 ≤ Real.exp (a * r / m * Real.exp (-m * t)) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (mul_nonneg ha.le hr) hm.le) (Real.exp_pos _).le)
  exact (le_mul_of_one_le_right hxt1_nn hone_le_E).trans hle_g

/-- **Lyapunov stability of $P_{df2}$ on `Papers.arxiv_2104_07402.sirsiReducedSimplex` at the
critical vaccination
threshold**: although the linearization at $P_{df2}$ has zero bifurcation eigenvalue $\lambda_2 = 0$
when $\omega = (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`), for
$0 < \mu$ and
nonnegative $\gamma, \beta_1, \beta_2, \beta_3, \omega$, every forward trajectory in
`Papers.arxiv_2104_07402.sirsiReducedSimplex` starting sufficiently close to
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` remains
uniformly close for all $t \ge 0$. -/
theorem isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    (heq : ω = sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree μ γ ω) := by
  have hμγ : 0 < μ + γ := add_pos_of_pos_of_nonneg hμ hγ
  set m : ℝ := μ + γ + ω
  have hm : 0 < m := add_pos_of_pos_of_nonneg hμγ hω
  set β : ℝ := β₁ + β₂ + μ
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  set d : ℝ := β₃ + μ
  have hd : 0 < d := add_pos_of_nonneg_of_pos hβ₃ hμ
  set a : ℝ := α * (1 - θ)
  set sStar : ℝ := (μ + γ) / m
  have hm_sStar : m * sStar = μ + γ := mul_div_cancel₀ (μ + γ) hm.ne'
  have ha_mul : a * (μ + γ) = β * m := by
    have hnum := sirsiVaccinePsi_num_eq_mul_sub (γ := γ) α θ ω hβ.ne'
    rw [← heq, sub_self, mul_zero] at hnum
    dsimp only [a, β, m]
    linear_combination hnum
  have ha_sStar : a * sStar = β := by
    dsimp only [sStar]
    rw [← mul_div_assoc, ha_mul, mul_div_cancel_right₀ β hm.ne']
  have ha : 0 < a := pos_of_mul_pos_left (ha_mul.symm ▸ mul_pos hβ hm) hμγ.le
  let C₁ : ℝ := Real.exp 1
  have hC₁_pos : 0 < C₁ := Real.exp_pos 1
  let K₂ : ℝ := 1 + β₂ * C₁ / d
  have hK₂_ge : 1 ≤ K₂ := le_add_of_nonneg_right (div_nonneg (mul_nonneg hβ₂ hC₁_pos.le) hd.le)
  let K₀ : ℝ := 1 + (a * C₁ + γ * C₁ + γ * K₂) / m
  have hK₀_ge : 1 ≤ K₀ := le_add_of_nonneg_right (div_nonneg (by positivity) hm.le)
  let K : ℝ := K₀ + C₁ + K₂
  have hK_pos : 0 < K := by linarith
  rw [isLyapunovStableOn_iff]
  intro ε hε
  refine ⟨min (m / a) (ε / K), lt_min (div_pos hm ha) (div_pos hε hK_pos),
    fun x₀ _ hdist x hx t ht ↦ ?_⟩
  set r : ℝ := dist x₀ (sirsiVaccineDiseaseFree μ γ ω)
  have hr_nn : 0 ≤ r := dist_nonneg
  have hr_ma : r < m / a := hdist.trans_le (min_le_left _ _)
  have hKr_lt : K * r < ε := (lt_div_iff₀' hK_pos).mp (hdist.trans_le (min_le_right _ _))
  have hr_coord (i : Fin 3) : |x₀ i - sirsiVaccineDiseaseFree μ γ ω i| ≤ r := by
    dsimp only [r]; rw [dist_eq_norm]
    exact sirsiVaccine_abs_coord_le_norm (x₀ - sirsiVaccineDiseaseFree μ γ ω) i
  have hu0_upper : x₀ 0 - sStar ≤ r := by
    have h0 := (abs_le.mp (hr_coord 0)).2
    rwa [sirsiVaccineDiseaseFree_apply_zero] at h0
  have hu0_lower : sStar - x₀ 0 ≤ r := by
    have h0 := (abs_le.mp (hr_coord 0)).1
    rw [sirsiVaccineDiseaseFree_apply_zero] at h0
    change -r ≤ x₀ 0 - sStar at h0
    linarith
  have hx0_1_le : x₀ 1 ≤ r := by simpa using (abs_le.mp (hr_coord 1)).2
  have hx0_2_le : x₀ 2 ≤ r := by simpa using (abs_le.mp (hr_coord 2)).2
  obtain ⟨hu_upper, h1_raw⟩ :=
    sirsiVaccine_coord_zero_one_le_of_eq_threshold hγ hm ha ha_sStar hx hr_nn hu0_upper
  have har_le_one : a * r / m ≤ 1 := by
    rw [div_le_one hm]
    calc a * r ≤ a * (m / a) := mul_le_mul_of_nonneg_left hr_ma.le ha.le
      _ = m := mul_div_cancel₀ m ha.ne'
  have h1_bound : ∀ s ≥ 0, x s 1 ≤ C₁ * r := fun s hs ↦ by
    calc x s 1 ≤ x₀ 1 * Real.exp (a * r / m) := h1_raw s hs
      _ ≤ r * C₁ := mul_le_mul hx0_1_le (Real.exp_le_exp.mpr har_le_one) (Real.exp_pos _).le hr_nn
      _ = C₁ * r := mul_comm r C₁
  have h2_bound : ∀ s ∈ Ici (0 : ℝ), x s 2 ≤ K₂ * r :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
      (fun s hs ↦ sirsiVaccine_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 2)
      (by rw [hx.apply_zero]; exact hx0_2_le.trans (le_mul_of_one_le_left hr_nn hK₂_ge))
      (fun s hs hgt ↦ by
        have hle_K₂ : β₂ * (C₁ * r) / d ≤ K₂ * r := by
          rw [show β₂ * (C₁ * r) / d = (β₂ * C₁ / d) * r by ring]
          exact mul_le_mul_of_nonneg_right (by dsimp [K₂]; linarith) hr_nn
        have hmul : β₂ * (C₁ * r) < d * x s 2 := (div_lt_iff₀' hd).mp (hle_K₂.trans_lt hgt)
        have h1s : β₂ * x s 1 ≤ β₂ * (C₁ * r) := mul_le_mul_of_nonneg_left (h1_bound s hs) hβ₂
        rw [sirsiVaccineReducedField_apply_two]
        change β₂ * x s 1 - d * x s 2 ≤ 0
        linarith)
  have h0_lower : ∀ s ∈ Ici (0 : ℝ), sStar - x s 0 ≤ K₀ * r :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuousOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn))
      (fun s hs ↦ (sirsiVaccine_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 0).const_sub _)
      (by rw [hx.apply_zero]; exact hu0_lower.trans (le_mul_of_one_le_left hr_nn hK₀_ge))
      (fun s hs hgt ↦ by
        obtain ⟨_, hx1_nn, hx2_nn, hsum⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain hs)
        have h1s := h1_bound s hs
        have h2s := h2_bound s hs
        have hx0_le1 : x s 0 ≤ 1 := by linarith
        have ha_term : a * x s 0 * x s 1 ≤ a * C₁ * r := by
          calc a * x s 0 * x s 1 ≤ a * 1 * x s 1 := by gcongr
            _ = a * x s 1 := by ring
            _ ≤ a * (C₁ * r) := mul_le_mul_of_nonneg_left h1s ha.le
            _ = a * C₁ * r := by ring
        have hγ1 : γ * x s 1 ≤ γ * C₁ * r := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1s hγ
        have hγ2 : γ * x s 2 ≤ γ * K₂ * r := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2s hγ
        have hle_K₀ : (a * C₁ + γ * C₁ + γ * K₂) * r / m ≤ K₀ * r := by
          rw [← div_mul_eq_mul_div]
          exact mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) hr_nn
        have hmul : (a * C₁ + γ * C₁ + γ * K₂) * r < m * (sStar - x s 0) :=
          (div_lt_iff₀' hm).mp (hle_K₀.trans_lt hgt)
        rw [sirsiVaccineReducedField_apply_zero]
        change -((μ + γ) - a * x s 0 * x s 1 - m * x s 0 - γ * x s 1 - γ * x s 2) ≤ 0
        linarith)
  obtain ⟨_, hxt1_nn, hxt2_nn, _⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain ht)
  have hu_t_up : x t 0 - sStar ≤ K₀ * r := by
    have hexp_le : Real.exp (-m * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) ht)
    calc x t 0 - sStar ≤ r * Real.exp (-m * t) := hu_upper t ht
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hexp_le hr_nn
      _ = r := mul_one r
      _ ≤ K₀ * r := le_mul_of_one_le_left hr_nn hK₀_ge
  have hu_t_abs : |x t 0 - sStar| ≤ K₀ * r := abs_le.mpr ⟨by linarith [h0_lower t ht], hu_t_up⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, sirsiVaccineDiseaseFree_apply_zero, sirsiVaccineDiseaseFree_apply_one,
    sirsiVaccineDiseaseFree_apply_two, sub_zero]
  have hsq_sum : (x t 0 - sStar) ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 ≤ (K * r) ^ 2 := by
    have h0_sq : (x t 0 - sStar) ^ 2 ≤ (K₀ * r) ^ 2 :=
      sq_abs (x t 0 - sStar) ▸ pow_le_pow_left₀ (abs_nonneg _) hu_t_abs 2
    have h1_sq : x t 1 ^ 2 ≤ (C₁ * r) ^ 2 := pow_le_pow_left₀ hxt1_nn (h1_bound t ht) 2
    have h2_sq : x t 2 ^ 2 ≤ (K₂ * r) ^ 2 := pow_le_pow_left₀ hxt2_nn (h2_bound t ht) 2
    have hcross : (K₀ * r) ^ 2 + (C₁ * r) ^ 2 + (K₂ * r) ^ 2 ≤ (K * r) ^ 2 := by
      have hdiff : (K * r) ^ 2 - ((K₀ * r) ^ 2 + (C₁ * r) ^ 2 + (K₂ * r) ^ 2) =
          2 * (K₀ * C₁ + K₀ * K₂ + C₁ * K₂) * r ^ 2 := by dsimp only [K]; ring
      have hnn : 0 ≤ 2 * (K₀ * C₁ + K₀ * K₂ + C₁ * K₂) * r ^ 2 := by positivity
      linarith
    linarith
  exact hsq_sum.trans_lt (pow_lt_pow_left₀ hKr_lt (by positivity) two_ne_zero)

end DiseaseFreeStability

/-! ## 4. Analytical Local Asymptotic Stability of $P_{e2}$ and Supercritical-$\omega$ Disproof -/

section EndemicStability

/-- Closed-form determinant of `Papers.arxiv_2104_07402.sirsiVaccineJacobian` at
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` :
$\det J(P_{e2}) = -(\beta_3 + \mu)\bigl(\alpha(1 - \theta)(\gamma + \mu) -
(\beta_1 + \beta_2 + \mu)(\gamma + \mu + \omega)\bigr)$. -/
theorem det_sirsiVaccineJacobian_sirsiVaccineEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hαθ : α * (1 - θ) ≠ 0)
    (hD : (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ ≠ 0) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).det =
      -(β₃ + μ) * (α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω)) := by
  set x := sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω
  set J := sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x
  have hJ01 : J 0 1 = -(β₁ + β₂ + μ) - γ := by
    simp only [J, x, sirsiVaccineJacobian_apply_zero_one, sirsiVaccineEndemic_apply_zero,
      neg_mul, mul_div_cancel₀ _ hαθ]
  have hJ10 : J 1 0 = α * (1 - θ) * ((β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω) := by
    simp only [J, x, sirsiVaccineJacobian_apply_one_zero, sirsiVaccineEndemic_apply_one]
  have hJ11 : J 1 1 = 0 := by
    simp only [J, x, sirsiVaccineJacobian_apply_one_one, sirsiVaccineEndemic_apply_zero,
      mul_div_cancel₀ _ hαθ, sub_self]
  rw [Matrix.det_fin_three, hJ01, hJ10, hJ11]
  simp only [J, sirsiVaccineJacobian_apply_zero_two, sirsiVaccineJacobian_apply_one_two,
    sirsiVaccineJacobian_apply_two_zero, sirsiVaccineJacobian_apply_two_one,
    sirsiVaccineJacobian_apply_two_two, sirsiVaccinePsi_def, zero_mul, mul_zero, sub_zero]
  set a := α * (1 - θ)
  set D := (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ
  have haD : a * D ≠ 0 := mul_ne_zero hαθ hD
  field_simp
  ring

/-- **Analytical cubic Routh–Hurwitz stability of $P_{e2}$ (`0 < ψ` form)**: under positive rates
$0 < \mu$, $0 < \gamma$, $0 < \alpha$, $\theta < 1$, $0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$,
$0 \le \omega$, and $0 < \psi$ (`Papers.arxiv_2104_07402.sirsiVaccinePsi`), the Jacobian matrix
`Papers.arxiv_2104_07402.sirsiVaccineJacobian` evaluated at
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is Hurwitz stable. -/
theorem isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic_of_psi_pos
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω : 0 ≤ ω)
    (hψ : 0 < sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).IsHurwitzStable := by
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  let d : ℝ := β₃ + μ
  let m : ℝ := μ + γ + ω
  let q : ℝ := β₁ + β₂ + μ + γ
  let k : ℝ := α * (1 - θ) * d * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω
  have hd : 0 < d := add_pos hβ₃ hμ
  have hm : 0 < m := add_pos_of_pos_of_nonneg (add_pos hμ hγ) hω
  have hq : 0 < q := add_pos (add_pos (add_pos hβ₁ hβ₂) hμ) hγ
  have hk : 0 < k := mul_pos (mul_pos hαθ hd) hψ
  let A₁ : ℝ := k + m + d
  let A₂ : ℝ := (k + m) * d + k * q
  let A₃ : ℝ := k * (q * d + γ * β₂)
  have hchar :
      (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).charpoly =
        X ^ 3 + C A₁ * X ^ 2 + C A₂ * X + C A₃ := by
    set x := sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω
    set J := sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x
    have hJ00 : J 0 0 = -(k + m) := by
      simp only [J, x, k, m, d, sirsiVaccineJacobian_apply_zero_zero,
        sirsiVaccineEndemic_apply_one]; ring
    have hJ01 : J 0 1 = -q := by
      simp only [J, x, q, sirsiVaccineJacobian_apply_zero_one, sirsiVaccineEndemic_apply_zero,
        neg_mul, mul_div_cancel₀ _ hαθ.ne']; ring
    have hJ10 : J 1 0 = k := by
      simp only [J, x, k, d, sirsiVaccineJacobian_apply_one_zero,
        sirsiVaccineEndemic_apply_one]; ring
    have hJ11 : J 1 1 = 0 := by
      simp only [J, x, sirsiVaccineJacobian_apply_one_one, sirsiVaccineEndemic_apply_zero,
        mul_div_cancel₀ _ hαθ.ne', sub_self]
    rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three,
      hJ00, hJ01, hJ10, hJ11]
    simp only [J, d, A₁, A₂, A₃, sirsiVaccineJacobian_apply_zero_two,
      sirsiVaccineJacobian_apply_one_two, sirsiVaccineJacobian_apply_two_zero,
      sirsiVaccineJacobian_apply_two_one, sirsiVaccineJacobian_apply_two_two,
      mul_zero, zero_mul, sub_zero, add_zero, map_add, map_sub, map_mul, map_neg, map_zero]
    ring
  have hm_gt : γ < m := by dsimp [m]; linarith [hμ, hω]
  have hq_gt : β₂ < q := by dsimp [q]; linarith [hβ₁, hμ, hγ]
  have hmq : 0 < m * q - γ * β₂ := sub_pos.mpr (mul_lt_mul'' hm_gt hq_gt hγ.le hβ₂.le)
  have hrouth : A₃ < A₁ * A₂ := by
    have hid : A₁ * A₂ - A₃ = (k + m + d) * (k + m) * d + k ^ 2 * q + k * (m * q - γ * β₂) := by
      dsimp [A₁, A₂, A₃]; ring
    have hdiff : 0 < A₁ * A₂ - A₃ := by
      rw [hid]
      exact add_pos (add_pos (mul_pos (mul_pos (add_pos (add_pos hk hm) hd) (add_pos hk hm)) hd)
        (mul_pos (sq_pos_of_pos hk) hq)) (mul_pos hk hmq)
    linarith
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz hchar
    (add_pos (add_pos hk hm) hd)
    (add_pos (mul_pos (add_pos hk hm) hd) (mul_pos hk hq))
    (mul_pos hk (add_pos (mul_pos hq hd) (mul_pos hγ hβ₂)))
    hrouth

/-- **Analytical cubic Routh–Hurwitz stability of $P_{e2}$ (`ω < sirsiVaccineThreshold` form)**:
whenever $0 < \mu$, $0 < \gamma$, $0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$, $0 \le \omega$, and
$\omega < (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`),
`Papers.arxiv_2104_07402.sirsiVaccineJacobian`
evaluated at `Papers.arxiv_2104_07402.sirsiVaccineEndemic` is Hurwitz stable. -/
theorem isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hω : 0 ≤ ω) (hlt : ω < sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).IsHurwitzStable := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hαθ : 0 < α * (1 - θ) :=
    sirsiVaccine_mul_one_sub_pos_of_lt_threshold (add_pos hμ hγ) hβ hω hlt
  have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
    sirsiVaccinePsi_denom_pos hμ hγ.le hβ₁.le hβ₂.le hβ₃.le
  have hψ : 0 < sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω := by
    rw [sirsiVaccinePsi_def, sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne']
    exact div_pos (mul_pos hβ (sub_pos.mpr hlt)) (mul_pos hαθ hD)
  exact isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic_of_psi_pos
    (α := α * (1 - θ)) (θ := 0) hμ hγ (by simpa using hαθ) zero_lt_one hβ₁ hβ₂ hβ₃ hω
    (by simpa [sirsiVaccinePsi_def] using hψ)
  |> fun hJ ↦ by simpa [sirsiVaccineJacobian_def, sirsiVaccineEndemic_def, sirsiVaccinePsi_def]
    using hJ

/-- **Hurwitz stability characterization of $P_{e2}$**: under positive rates $0 < \mu$,
$0 < \gamma$, $0 < \alpha$, $\theta < 1$, $0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$, and
$0 \le \omega$, the Jacobian `Papers.arxiv_2104_07402.sirsiVaccineJacobian` evaluated at
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is Hurwitz stable if and only if
$\omega < (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic_iff
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω : 0 ≤ ω) :
    (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).IsHurwitzStable ↔
      ω < sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  constructor
  · intro hJ
    by_contra hnot
    push Not at hnot
    have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
    have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
    have hβ₃μ : 0 < β₃ + μ := add_pos hβ₃ hμ
    have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
      sirsiVaccinePsi_denom_pos hμ hγ.le hβ₁.le hβ₂.le hβ₃.le
    have hdet_nn : 0 ≤ (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).det := by
      rw [det_sirsiVaccineJacobian_sirsiVaccineEndemic ω hαθ.ne' hD.ne',
        sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne']
      have heq :
          -(β₃ + μ) * ((β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω)) =
            (β₃ + μ) * (β₁ + β₂ + μ) * (ω - sirsiVaccineThreshold μ γ α θ β₁ β₂) := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg hβ₃μ.le hβ.le) (sub_nonneg.mpr hnot)
    exact not_lt_of_ge hdet_nn (hJ.det_neg_of_odd (by decide : Odd (Fintype.card (Fin 3))))
  · exact isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic hμ hγ hβ₁ hβ₂ hβ₃ hω

/-- **Nonlinear local asymptotic and exponential stability of $P_{e2}$ (`0 < ψ` form)**: under
$0 < \mu$, $0 < \gamma$, $0 < \alpha$, $\theta < 1$, $0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$,
$0 \le \omega$ , and $0 < \psi$ , the endemic equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is locally
asymptotically stable on `EuclideanSpace ℝ (Fin 3)` and both exponentially and asymptotically
stable on `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiVaccineEndemic_of_psi_pos
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω : 0 ≤ ω)
    (hψ : 0 < sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω) :
    IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsAsympStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := by
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
    sirsiVaccinePsi_denom_pos hμ hγ.le hβ₁.le hβ₂.le hβ₃.le
  obtain ⟨hlas, hdom⟩ :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
      (sirsiVaccineReducedField_sirsiVaccineEndemic ω hαθ.ne' hD.ne')
      (hasFDerivAt_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω))
      (isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic_of_psi_pos
        hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω hψ)
  exact ⟨hlas, hdom sirsiReducedSimplex⟩

/-- **Nonlinear local asymptotic and exponential stability of $P_{e2}$**: whenever $0 < \mu$,
$0 < \gamma$, $0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$, $0 \le \omega$, and
$\omega < (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`), the
endemic equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and both
exponentially and asymptotically stable on `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiVaccineEndemic
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hω : 0 ≤ ω) (hlt : ω < sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsAsympStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := by
  have hαθ : 0 < α * (1 - θ) :=
    sirsiVaccine_mul_one_sub_pos_of_lt_threshold (add_pos hμ hγ)
      (add_pos (add_pos hβ₁ hβ₂) hμ) hω hlt
  have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
    sirsiVaccinePsi_denom_pos hμ hγ.le hβ₁.le hβ₂.le hβ₃.le
  obtain ⟨hlas, hdom⟩ :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
      (sirsiVaccineReducedField_sirsiVaccineEndemic ω hαθ.ne' hD.ne')
      (hasFDerivAt_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω))
      (isHurwitzStable_sirsiVaccineJacobian_sirsiVaccineEndemic hμ hγ hβ₁ hβ₂ hβ₃ hω hlt)
  exact ⟨hlas, hdom sirsiReducedSimplex⟩

/-- **Infeasibility and Lyapunov instability of $P_{e2}$ above the critical vaccination threshold**
(disproving the literal symbol $P_{e2}$ written for $P_{df2}$ in the supercritical condition
$\omega > (R_0 - 1)(\mu + \gamma)$): for $0 < \mu$, $0 < \gamma$, $0 < \alpha$, $\theta < 1$,
$0 < \beta_1$, $0 < \beta_2$, $0 < \beta_3$, and $\omega > (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`),
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex` , has
strictly positive Jacobian determinant, is not Hurwitz stable, and is not Lyapunov stable. -/
theorem not_isLyapunovStable_sirsiVaccineEndemic_of_gt
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hgt : sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex ∧
      0 < (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).det ∧
      ¬ (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).IsHurwitzStable ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := by
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hβ₃μ : 0 < β₃ + μ := add_pos hβ₃ hμ
  have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
    add_pos (mul_pos (add_pos (add_pos (add_pos hβ₁ hβ₂) hγ) hμ) hβ₃μ) (mul_pos hβ₂ hγ)
  have hnot_mem : sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex := fun hmem ↦
    not_le_of_gt hgt
      (le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem
        hμ hγ.le hα hθ hβ₁.le hβ₂.le hβ₃.le hmem)
  have hdet : 0 < (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).det := by
    rw [det_sirsiVaccineJacobian_sirsiVaccineEndemic ω hαθ.ne' hD.ne',
      sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne']
    have heq :
        -(β₃ + μ) * ((β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω)) =
          (β₃ + μ) * (β₁ + β₂ + μ) * (ω - sirsiVaccineThreshold μ γ α θ β₁ β₂) := by ring
    rw [heq]
    exact mul_pos (mul_pos hβ₃μ hβ) (sub_pos.mpr hgt)
  have hnot_hurw : ¬ (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)).IsHurwitzStable := fun hJ ↦
    not_lt_of_gt hdet (hJ.det_neg_of_odd (by decide : Odd (Fintype.card (Fin 3))))
  have hc1 : ContDiffAt ℝ 1 (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) :=
    ((contDiff_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω).of_le (by simp)).contDiffAt
  have hnot_lyap : ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) :=
    not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_det_pos hc1
      (sirsiVaccineReducedField_sirsiVaccineEndemic ω hαθ.ne' hD.ne')
      (hasFDerivAt_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω))
      hdet
  exact ⟨hnot_mem, hdet, hnot_hurw, hnot_lyap⟩

/-- **Nonlinear local asymptotic instability of $P_{e2}$ above the critical vaccination
threshold**: under $0 < \mu$, $0 < \gamma$, $0 < \alpha$, $\theta < 1$, $0 < \beta_1$,
$0 < \beta_2$, $0 < \beta_3$, and $\omega > (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`), the endemic equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is not locally asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStable_sirsiVaccineEndemic_of_gt
    {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hgt : sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω) :
    ¬ IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := fun h ↦
  (not_isLyapunovStable_sirsiVaccineEndemic_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hgt).2.2.2 h.1

/-- **Interchangeable stability and transcritical dichotomy of the SIRSi-Vaccine model**:
for positive rates $0 < \mu, \gamma, \alpha, \beta_1, \beta_2, \beta_3$, $\theta < 1$, and
$0 \le \omega$:
1. Above the vaccination threshold (`Papers.arxiv_2104_07402.sirsiVaccineThreshold` $< \omega$
   ), $P_{df2}$ belongs to
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` , is the unique simplex equilibrium, and is
   locally asymptotically and
   exponentially stable, whereas $P_{e2}$ lies outside
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` and is Lyapunov
   unstable.
2. Below the vaccination threshold ($\omega <$ `Papers.arxiv_2104_07402.sirsiVaccineThreshold`
   ), $P_{e2}$ belongs to
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` with $i^\ast > 0$ and is locally asymptotically
   and exponentially
   stable, whereas $P_{df2}$ is Lyapunov unstable on
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` and on
   `EuclideanSpace ℝ (Fin 3)`.
3. At the vaccination threshold ($\omega =$ `Papers.arxiv_2104_07402.sirsiVaccineThreshold` ),
   $P_{e2} = P_{df2}$ and
   $P_{df2}$ is Lyapunov stable relative to `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiVaccine_transcritical_dichotomy {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω : 0 ≤ ω) :
    (sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω →
      sirsiVaccineDiseaseFree μ γ ω ∈ sirsiReducedSimplex ∧
      IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω)) ∧
    (ω < sirsiVaccineThreshold μ γ α θ β₁ β₂ →
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 1 ∧
      IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      ¬ IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree μ γ ω) ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω)) ∧
    (ω = sirsiVaccineThreshold μ γ α θ β₁ β₂ →
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω = sirsiVaccineDiseaseFree μ γ ω ∧
      IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree μ γ ω)) := by
  have hμγ : 0 < μ + γ := add_pos hμ hγ
  have hγμω : 0 < γ + μ + ω := add_pos_of_pos_of_nonneg (add_pos hγ hμ) hω
  have hμγω : 0 < μ + γ + ω := add_pos_of_pos_of_nonneg hμγ hω
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hβ₃μ : 0 < β₃ + μ := add_pos hβ₃ hμ
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦
    ⟨(sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff β₃ hμγω.ne' hαθ.ne' hβ.ne').mpr heq,
      isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold
        hμ hγ.le hβ₁.le hβ₂.le hβ₃.le hω heq⟩⟩
  · obtain ⟨hlas, hexp, _⟩ :=
      isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree hγμω hβ₃μ hβ hgt
    obtain ⟨hnmem, _, _, hnlyap⟩ :=
      not_isLyapunovStable_sirsiVaccineEndemic_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hgt
    exact ⟨sirsiVaccineDiseaseFree_mem_sirsiReducedSimplex hμγ hω, hlas, hexp, hnmem, hnlyap⟩
  · obtain ⟨hmem, hpos⟩ :=
      (sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff
        hμ hγ.le hα hθ hβ₁.le hβ₂.le hβ₃.le hω).mpr hlt
    obtain ⟨hlas, hexp, _⟩ :=
      isLocallyAsymptoticallyStable_sirsiVaccineEndemic hμ hγ hβ₁ hβ₂ hβ₃ hω hlt
    obtain ⟨hnlyapOn, hnlyap⟩ :=
      not_isLyapunovStable_sirsiVaccineDiseaseFree_of_lt
        hμ.le hγ.le hμγ hβ₁.le hβ₂.le hβ₃.le hβ hω hlt
    exact ⟨hmem, hpos, hlas, hexp, hnlyapOn, hnlyap⟩

/-- **Concrete epidemiological witness in the intended parameter domain** ($\mu = 1/10$,
$\gamma = 1/5$, $\alpha = 1$, $\theta = 1/5 \in (0, 1)$, $\beta_1 = 1/5$, $\beta_2 = 1/10$,
$\beta_3 = 1/5$, giving $R_0 = 2 > 1$ and critical threshold $(R_0 - 1)(\mu + \gamma) = 3/10$):
1. At supercritical vaccination rate $\omega = 1/2 > 3/10$, $P_{df2}$ is locally asymptotically
   stable while $P_{e2}$ lies outside `Papers.arxiv_2104_07402.sirsiReducedSimplex` , has
   strictly positive Jacobian
   determinant, and is not Lyapunov stable (concrete counterexample to supercritical stability of
   $P_{e2}$).
2. At subcritical vaccination rate $\omega = 1/10 < 3/10$, $P_{e2}$ lies in
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` with $i^\ast > 0$ and is locally asymptotically
   stable while $P_{df2}$ is not Lyapunov stable on
   `Papers.arxiv_2104_07402.sirsiReducedSimplex`.
3. At the critical vaccination threshold $\omega = 3/10 = (R_0 - 1)(\mu + \gamma)$,
   $P_{e2} = P_{df2}$ and $P_{df2}$ is Lyapunov stable relative to
   `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiVaccineEndemic_instability_and_stability_witness :
    sirsiBasicReproductionNumber (1 / 10) 1 (1 / 5) (1 / 5) (1 / 10) = 2 ∧
    sirsiVaccineThreshold (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) = 3 / 10 ∧
    (IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2))
        (sirsiVaccineDiseaseFree (1 / 10) (1 / 5) (1 / 2)) ∧
      sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2) ∉
        sirsiReducedSimplex ∧
      0 < (sirsiVaccineJacobian (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2)
        (sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2))).det ∧
      ¬ IsLyapunovStable
        (sirsiVaccineReducedField (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2))
        (sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 2))) ∧
    (sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 10) ∈
        sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 10) 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 10))
        (sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 10)) ∧
      ¬ IsLyapunovStableOn
        (sirsiVaccineReducedField (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (1 / 10))
        sirsiReducedSimplex (sirsiVaccineDiseaseFree (1 / 10) (1 / 5) (1 / 10))) ∧
    (sirsiVaccineEndemic (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (3 / 10) =
        sirsiVaccineDiseaseFree (1 / 10) (1 / 5) (3 / 10) ∧
      IsLyapunovStableOn
        (sirsiVaccineReducedField (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) (1 / 5) (3 / 10))
        sirsiReducedSimplex (sirsiVaccineDiseaseFree (1 / 10) (1 / 5) (3 / 10))) := by
  have hR₀ : sirsiBasicReproductionNumber (1 / 10) 1 (1 / 5) (1 / 5) (1 / 10) = 2 := by
    rw [sirsiBasicReproductionNumber_def]; norm_num
  have hT : sirsiVaccineThreshold (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) = 3 / 10 := by
    rw [sirsiVaccineThreshold_def, hR₀]; norm_num
  have hgt : sirsiVaccineThreshold (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) < 1 / 2 := by
    rw [hT]; norm_num
  have hlt : 1 / 10 < sirsiVaccineThreshold (1 / 10) (1 / 5) 1 (1 / 5) (1 / 5) (1 / 10) := by
    rw [hT]; norm_num
  obtain ⟨hlas_df, _⟩ := isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree
    (α := 1) (θ := 1 / 5) (β₁ := 1 / 5) (β₂ := 1 / 10) (β₃ := 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 5 + 1 / 10 + 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 5 + 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 5 + 1 / 10 + 1 / 10) hgt
  obtain ⟨hnmem, hdet, _, hnlyap_e⟩ := not_isLyapunovStable_sirsiVaccineEndemic_of_gt
    (β₃ := 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 / 5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 5) hgt
  obtain ⟨hmem_e, hpos_e⟩ := (sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff
    (β₃ := 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 / 5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10)).mpr hlt
  obtain ⟨hlas_e, _⟩ := isLocallyAsymptoticallyStable_sirsiVaccineEndemic
    (β₃ := 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10) hlt
  obtain ⟨hnlyap_df, _⟩ := not_isLyapunovStable_sirsiVaccineDiseaseFree_of_lt
    (β₃ := 1 / 5)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (0 : ℝ) < 1 / 10 + 1 / 5)
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) < 1 / 5 + 1 / 10 + 1 / 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hlt
  obtain ⟨_, _, hcrit⟩ := sirsiVaccine_transcritical_dichotomy
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 / 5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) ≤ 3 / 10)
  exact ⟨hR₀, hT, ⟨hlas_df, hnmem, hdet, hnlyap_e⟩, ⟨hmem_e, hpos_e, hlas_e, hnlyap_df⟩,
    hcrit hT.symm⟩

end EndemicStability

end Papers.arxiv_2104_07402
