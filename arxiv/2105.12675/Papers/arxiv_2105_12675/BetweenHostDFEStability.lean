module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized DFE Spectral Analysis and Local Stability (Theorem 2)

Formalization of Section 3.2 (`\label{sec:3}`, Theorem 2) of Beryl Musundi, *An
Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of Cholera*
(`arXiv:2105.12675v1`): linearized DFE eigenvalue problem (`Cholera.IsDFEEigenmode`),
exact exponential-integral solution (`Cholera.IsDFEEigenmode.eq_inflow_mul_survivalKernel_exp`),
characteristic equation equivalence (`Cholera.isDFEEigenmode_nontrivial_iff`), real
characteristic function `Cholera.dfeCharFnReal`, modulus bound `Cholera.norm_dfeCharFn_le`,
Theorem 2 (`Cholera.dfe_spectral_stability_of_reproductionNumber_lt_one` and
`Cholera.dfe_unstable_of_one_lt_reproductionNumber`), and concrete cholera benchmarks.

## Main declarations

- `Cholera.IsDFEEigenmode`, `Cholera.isDFEEigenmode_def`, `Cholera.isDFEEigenmode_iff`,
  `Cholera.IsDFEEigenmode.eq_inflow_mul_survivalKernel_exp`,
  `Cholera.hasDerivWithinAt_g_mul_survivalKernel_exp`, `Cholera.isDFEEigenmode_nontrivial_iff`,
  `Cholera.neg_mu1_re_neg`, `Cholera.neg_rho_add_mu3_re_neg`, `Cholera.neg_sigma_re_neg`,
  `Cholera.isDFEEigenmode_neg_mu1`, `Cholera.isDFEEigenmode_neg_rho_add_mu3`
- `Cholera.dfeCharFnReal`, `Cholera.dfeCharFnReal_def`, `Cholera.dfeCharFn_ofReal`,
  `Cholera.dfeCharFnReal_zero_eq`, `Cholera.dfeCharFnReal_nonneg`,
  `Cholera.continuousOn_dfeCharFnReal`, `Cholera.antitoneOn_dfeCharFnReal`,
  `Cholera.strictAntiOn_dfeCharFnReal`, `Cholera.tendsto_dfeCharFnReal_atTop`,
  `Cholera.norm_dfeCharFn_le`
- `Cholera.dfeCharFn_ne_one_of_re_nonneg`,
  `Cholera.dfe_spectral_stability_of_reproductionNumber_lt_one`,
  `Cholera.exists_unique_pos_dfeCharFnReal_eq_one_of_one_lt_reproductionNumber`,
  `Cholera.dfe_unstable_of_one_lt_reproductionNumber`,
  `Cholera.choleraSubcritParams_dfe_spectral_stability`,
  `Cholera.choleraSupercritParams_dfe_unstable`

## Source correspondence & errata

- `template.tex:357-430` (`\label{sec:3}`, `\label{3.3}`–`\label{3.5}`, Theorem 2).
- `template.tex:411` prints `\sigma(\omega)` instead of `\xi(\omega)` in `J` (`q.ξ ω` is used);
  `template.tex:396-406` omits the pole exclusions `\lambda \neq -\sigma, -\mu_1, -(\rho + \mu_3)`;
  `template.tex:410` states `G'(\lambda) < 0` without requiring an active transmission integral.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Linearized DFE Eigenvalue Problem -/

/-- Linearized eigenvalue problem `\label{3.3}` around the disease-free equilibrium
$\mathcal{E}_0 = (\mathrm{dfeS}\; q, 0, 0, 0)$ for eigenvalue `lam : ℂ` and eigenvector
`(xbar, I1bar, ybar, zbar)`. -/
def IsDFEEigenmode (q : BetweenHostParams) (lam xbar ybar zbar : ℂ) (I1bar : ℝ → ℂ) : Prop :=
  ContinuousOn I1bar (Icc 0 q.ω₀) ∧
    lam * xbar = -(q.μ₁ : ℂ) * xbar -
      (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) -
      (q.βe : ℂ) * (dfeS q : ℂ) * zbar + (q.ρ : ℂ) * ybar ∧
    (∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
      (-((q.μ₂ ω : ℂ) + lam) * I1bar ω) (Icc 0 q.ω₀) ω) ∧
    (q.g 0 : ℂ) * I1bar 0 =
      (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) +
        (q.βe : ℂ) * (dfeS q : ℂ) * zbar ∧
    lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - (q.ρ : ℂ) * ybar - (q.μ₃ : ℂ) * ybar ∧
    lam * zbar = (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω : ℂ) * (q.P ω : ℂ) * I1bar ω) - (q.σ : ℂ) * zbar

/-- Defining equality for `Cholera.IsDFEEigenmode`. -/
theorem isDFEEigenmode_def (q : BetweenHostParams) (lam xbar ybar zbar : ℂ) (I1bar : ℝ → ℂ) :
    IsDFEEigenmode q lam xbar ybar zbar I1bar =
      (ContinuousOn I1bar (Icc 0 q.ω₀) ∧
        lam * xbar = -(q.μ₁ : ℂ) * xbar -
          (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) -
          (q.βe : ℂ) * (dfeS q : ℂ) * zbar + (q.ρ : ℂ) * ybar ∧
        (∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
          (-((q.μ₂ ω : ℂ) + lam) * I1bar ω) (Icc 0 q.ω₀) ω) ∧
        (q.g 0 : ℂ) * I1bar 0 =
          (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) +
            (q.βe : ℂ) * (dfeS q : ℂ) * zbar ∧
        lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - (q.ρ : ℂ) * ybar - (q.μ₃ : ℂ) * ybar ∧
        lam * zbar = (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω : ℂ) * (q.P ω : ℂ) * I1bar ω) -
          (q.σ : ℂ) * zbar) := rfl

@[simp, grind =]
theorem isDFEEigenmode_iff {q : BetweenHostParams} {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ} :
    IsDFEEigenmode q lam xbar ybar zbar I1bar ↔
      ContinuousOn I1bar (Icc 0 q.ω₀) ∧
        lam * xbar = -(q.μ₁ : ℂ) * xbar -
          (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) -
          (q.βe : ℂ) * (dfeS q : ℂ) * zbar + (q.ρ : ℂ) * ybar ∧
        (∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
          (-((q.μ₂ ω : ℂ) + lam) * I1bar ω) (Icc 0 q.ω₀) ω) ∧
        (q.g 0 : ℂ) * I1bar 0 =
          (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) +
            (q.βe : ℂ) * (dfeS q : ℂ) * zbar ∧
        lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - (q.ρ : ℂ) * ybar - (q.μ₃ : ℂ) * ybar ∧
        lam * zbar = (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω : ℂ) * (q.P ω : ℂ) * I1bar ω) -
          (q.σ : ℂ) * zbar := Iff.rfl

private lemma continuousOn_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
  hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'

private lemma hasDerivWithinAt_cexp_int_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun y ↦ Complex.exp ((∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ : ℝ) : ℂ))
      (Complex.exp ((∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ : ℝ) : ℂ) *
        ((q.μ₂ ω / q.g ω : ℝ) : ℂ)) (Icc 0 q.ω₀) ω := by
  have hint : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 ω :=
    ((continuousOn_div_μ₂_g hq).mono (uIcc_subset_Icc ⟨le_rfl, hq.ω₀_pos.le⟩ hω)).intervalIntegrable
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  exact (integral_hasDerivWithinAt_right hint
    ((continuousOn_div_μ₂_g hq).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω)
    ((continuousOn_div_μ₂_g hq) ω hω)).ofReal_comp.cexp

private lemma hasDerivWithinAt_cexp_mul_charAge {q : BetweenHostParams} (hq : q.IsAdmissible)
    (c : ℂ) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun y ↦ Complex.exp (c * (charAge q y : ℂ)))
      (Complex.exp (c * (charAge q ω : ℂ)) * (c * ((q.g ω : ℂ))⁻¹)) (Icc 0 q.ω₀) ω :=
  (by simpa only [Complex.ofReal_inv] using
    (hasDerivWithinAt_charAge hq hω).ofReal_comp.const_mul c :
    HasDerivWithinAt (fun y ↦ c * (charAge q y : ℂ)) (c * ((q.g ω : ℂ))⁻¹) (Icc 0 q.ω₀) ω).cexp

/-- Exact exponential-integral representation of the infected eigenfunction: under
`q.IsAdmissible`, every solution of `\label{3.3}` satisfies
`I1bar ω = I1bar 0 * (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) * exp(-lam * charAge q ω)`
on `[0, q.ω₀]`. -/
theorem IsDFEEigenmode.eq_inflow_mul_survivalKernel_exp {q : BetweenHostParams}
    {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ}
    (heig : IsDFEEigenmode q lam xbar ybar zbar I1bar) (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    I1bar ω = I1bar 0 * (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) *
      Complex.exp (-lam * (charAge q ω : ℂ)) := by
  let E₁ : ℝ → ℂ := fun y ↦ Complex.exp ((∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ : ℝ) : ℂ)
  let E₂ : ℝ → ℂ := fun y ↦ Complex.exp (lam * (charAge q y : ℂ))
  let F : ℝ → ℂ := fun y ↦ ((q.g y : ℂ) * I1bar y) * (E₁ y * E₂ y)
  have hF_deriv : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt F 0 (Icc 0 q.ω₀) y := fun y hy ↦ by
    have hgy : (q.g y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hy).ne'
    have hE : HasDerivWithinAt (fun x ↦ E₁ x * E₂ x)
        ((E₁ y * E₂ y) * (((q.μ₂ y : ℂ) + lam) / (q.g y : ℂ))) (Icc 0 q.ω₀) y :=
      ((hasDerivWithinAt_cexp_int_μ₂_g hq hy).mul
        (hasDerivWithinAt_cexp_mul_charAge hq lam hy)).congr_deriv
        (by push_cast; field_simp [hgy]; ring)
    exact ((heig.2.2.1 y hy).mul hE).congr_deriv (by field_simp [hgy]; ring)
  have hconst := constant_of_has_deriv_right_zero (fun y hy ↦ (hF_deriv y hy).continuousWithinAt)
    (fun y hy ↦ (hF_deriv y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)) ω hω
  rw [show F 0 = (q.g 0 : ℂ) * I1bar 0 by simp [F, E₁, E₂]] at hconst
  have hgω : (q.g ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hω).ne'
  have h1 := eq_div_of_mul_eq (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hconst
  rw [survivalKernel_def]; push_cast; rw [Complex.exp_neg, neg_mul, Complex.exp_neg]
  calc I1bar ω = ((q.g ω : ℂ) * I1bar ω) * ((q.g ω : ℂ))⁻¹ := by field_simp [hgω]
    _ = (((q.g 0 : ℂ) * I1bar 0) / (E₁ ω * E₂ ω)) * ((q.g ω : ℂ))⁻¹ := by rw [h1]
    _ = I1bar 0 * (q.g 0 : ℂ) * (((q.g ω : ℂ))⁻¹ * (E₁ ω)⁻¹) * (E₂ ω)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv_rev, mul_comm (E₂ ω)⁻¹ (E₁ ω)⁻¹]; ring

/-- Differential identity `(q.g * (survivalKernel q * exp(-lam * charAge q)))' =
-(q.μ₂ + lam) * (survivalKernel q * exp(-lam * charAge q))` within `[0, q.ω₀]`. -/
theorem hasDerivWithinAt_g_mul_survivalKernel_exp {q : BetweenHostParams} (hq : q.IsAdmissible)
    (lam : ℂ) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt
      (fun y ↦ (q.g y : ℂ) * ((survivalKernel q y : ℂ) * Complex.exp (-lam * (charAge q y : ℂ))))
      (-((q.μ₂ ω : ℂ) + lam) *
        ((survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))))
      (Icc 0 q.ω₀) ω := by
  have hcongr : EqOn
      (fun y ↦ (q.g y : ℂ) * ((survivalKernel q y : ℂ) * Complex.exp (-lam * (charAge q y : ℂ))))
      ((fun y ↦ ((q.g y * survivalKernel q y : ℝ) : ℂ)) *
        fun y ↦ Complex.exp (-lam * (charAge q y : ℂ)))
      (Icc 0 q.ω₀) := fun y _ ↦ by dsimp only [Pi.mul_apply]; push_cast; ring
  have hgω : (q.g ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hω).ne'
  refine (((hasDerivWithinAt_g_mul_survivalKernel hq hω).ofReal_comp.mul
    (hasDerivWithinAt_cexp_mul_charAge hq (-lam) hω)).congr hcongr (hcongr hω)).congr_deriv ?_
  rw [survivalKernel_def]; push_cast; field_simp [hgω]; ring

private lemma integral_weight_eq_of_rep {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam c : ℂ} {w : ℝ → ℝ} {I1bar : ℝ → ℂ}
    (hrep : ∀ ω ∈ Icc 0 q.ω₀, I1bar ω = c * (survivalKernel q ω : ℂ) *
      Complex.exp (-lam * (charAge q ω : ℂ))) (a : ℂ) :
    (∫ ω in (0 : ℝ)..q.ω₀, a * (w ω : ℂ) * I1bar ω) =
      (c * a) * ∫ ω in (0 : ℝ)..q.ω₀,
        ((w ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ)) := by
  have hcongr : EqOn (fun ω ↦ a * (w ω : ℂ) * I1bar ω)
      (fun ω ↦ (c * a) * (((w ω * survivalKernel q ω : ℝ) : ℂ) *
        Complex.exp (-lam * (charAge q ω : ℂ)))) (uIcc 0 q.ω₀) := fun ω hω ↦ by
    dsimp only; rw [uIcc_of_le hq.ω₀_pos.le] at hω; rw [hrep ω hω]; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private lemma inflow_ne_zero_of_nontriv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ}
    (hμ₁ : lam ≠ -(q.μ₁ : ℂ)) (hμ₃ : lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ))
    (hσ : lam ≠ -(q.σ : ℂ)) (heig : IsDFEEigenmode q lam xbar ybar zbar I1bar)
    (hnontriv : xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0) :
    I1bar 0 ≠ 0 := by
  intro h0
  have hI_zero : ∀ ω ∈ Icc 0 q.ω₀, I1bar ω = 0 := fun ω hω ↦ by
    rw [heig.eq_inflow_mul_survivalKernel_exp hq hω, h0]; ring
  have hint_zero : ∀ w : ℝ → ℂ, (∫ ω in (0 : ℝ)..q.ω₀, w ω * I1bar ω) = 0 := fun w ↦ by
    have hc : EqOn (fun ω ↦ w ω * I1bar ω) (fun _ ↦ 0) (uIcc 0 q.ω₀) := fun ω hω ↦ by
      dsimp only; rw [uIcc_of_le hq.ω₀_pos.le] at hω; rw [hI_zero ω hω, mul_zero]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hz_zero : zbar = 0 := by
    have hz_eq := heig.2.2.2.2.2
    rw [hint_zero (fun ω ↦ (q.ξ ω : ℂ) * (q.P ω : ℂ)), zero_sub] at hz_eq
    exact (mul_eq_zero.mp (by linear_combination hz_eq : (lam + (q.σ : ℂ)) * zbar = 0)).resolve_left
      (fun h ↦ hσ (eq_neg_of_add_eq_zero_left h))
  have hy_zero : ybar = 0 := by
    have hy_eq := heig.2.2.2.2.1
    rw [hI_zero q.ω₀ ⟨hq.ω₀_pos.le, le_rfl⟩, mul_zero, zero_sub] at hy_eq
    have hmul : (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) * ybar = 0 := by push_cast; linear_combination hy_eq
    exact (mul_eq_zero.mp hmul).resolve_left (fun h ↦ hμ₃ (eq_neg_of_add_eq_zero_left h))
  have hx_zero : xbar = 0 := by
    have hx_eq := heig.2.1
    rw [hint_zero (fun ω ↦ (q.βh : ℂ) * (q.P ω : ℂ)), hz_zero, hy_zero] at hx_eq
    have hmul : (lam + (q.μ₁ : ℂ)) * xbar = 0 := by linear_combination hx_eq
    exact (mul_eq_zero.mp hmul).resolve_left fun h ↦ hμ₁ (eq_neg_of_add_eq_zero_left h)
  rcases hnontriv with hx | hy | hz | ⟨ω, hω, hI⟩
  exacts [hx hx_zero, hy hy_zero, hz hz_zero, hI (hI_zero ω hω)]

/-- Equivalence of nontrivial DFE eigenmodes on `[0, q.ω₀]` with the characteristic equation
`dfeCharFn q lam = 1` away from the boundary/compartment poles `-(q.μ₁ : ℂ)`,
`-(q.ρ + q.μ₃ : ℂ)`, and `-(q.σ : ℂ)`. -/
theorem isDFEEigenmode_nontrivial_iff {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam : ℂ} (hμ₁ : lam ≠ -(q.μ₁ : ℂ)) (hμ₃ : lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ))
    (hσ : lam ≠ -(q.σ : ℂ)) :
    (∃ (xbar ybar zbar : ℂ) (I1bar : ℝ → ℂ),
      IsDFEEigenmode q lam xbar ybar zbar I1bar ∧
        (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0)) ↔
      dfeCharFn q lam = 1 := by
  have hσ_ne : lam + (q.σ : ℂ) ≠ 0 := fun h ↦ hσ (eq_neg_of_add_eq_zero_left h)
  have hμ₃_ne : lam + ((q.ρ + q.μ₃ : ℝ) : ℂ) ≠ 0 := fun h ↦ hμ₃ (eq_neg_of_add_eq_zero_left h)
  have hμ₁_ne : lam + (q.μ₁ : ℂ) ≠ 0 := fun h ↦ hμ₁ (eq_neg_of_add_eq_zero_left h)
  have hg0_ne : (q.g 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩).ne'
  let intP : ℂ := ∫ ω in (0 : ℝ)..q.ω₀,
    ((q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))
  let intξ : ℂ := ∫ ω in (0 : ℝ)..q.ω₀,
    ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))
  have hintξ_rw : ∀ J : ℝ → ℂ, (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω : ℂ) * (q.P ω : ℂ) * J ω) =
      ∫ ω in (0 : ℝ)..q.ω₀, (1 : ℂ) * ((q.ξ ω * q.P ω : ℝ) : ℂ) * J ω := fun J ↦
    intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring
  constructor
  · rintro ⟨xbar, ybar, zbar, I1bar, heig, hnontriv⟩
    have h0_ne := inflow_ne_zero_of_nontriv hq hμ₁ hμ₃ hσ heig hnontriv
    have hI_rep : ∀ ω ∈ Icc 0 q.ω₀, I1bar ω = (I1bar 0 * (q.g 0 : ℂ)) *
        (survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ)) :=
      fun ω hω ↦ heig.eq_inflow_mul_survivalKernel_exp hq hω
    have hz_eq : zbar = ((I1bar 0 * (q.g 0 : ℂ)) / (lam + (q.σ : ℂ))) * intξ := by
      have h1 := heig.2.2.2.2.2; rw [hintξ_rw, integral_weight_eq_of_rep hq hI_rep 1, mul_one] at h1
      rw [div_mul_eq_mul_div, eq_div_iff hσ_ne]; linear_combination h1
    have hbd := heig.2.2.2.1
    rw [integral_weight_eq_of_rep hq hI_rep (q.βh : ℂ), hz_eq, dfeS_def] at hbd
    exact (mul_left_cancel₀ (mul_ne_zero h0_ne hg0_ne)
      (by rw [dfeCharFn_def]; linear_combination hbd :
        (I1bar 0 * (q.g 0 : ℂ)) * 1 = (I1bar 0 * (q.g 0 : ℂ)) * dfeCharFn q lam)).symm
  · intro hchar
    let I1bar : ℝ → ℂ := fun ω ↦
      (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))
    let zbar : ℂ := ((q.g 0 : ℂ) / (lam + (q.σ : ℂ))) * intξ
    let ybar : ℂ := ((q.g q.ω₀ : ℂ) * I1bar q.ω₀) / (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ))
    let xbar : ℂ := (-(q.g 0 : ℂ) + (q.ρ : ℂ) * ybar) / (lam + (q.μ₁ : ℂ))
    have hI0 : I1bar 0 = 1 := by
      dsimp only [I1bar]; rw [survivalKernel_zero, charAge_zero]; push_cast
      simp [mul_inv_cancel₀ hg0_ne]
    have hI_cont : ContinuousOn I1bar (Icc 0 q.ω₀) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_survivalKernel hq))).mul (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_charAge hq))))
    have hI_ode : ∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
        (-((q.μ₂ ω : ℂ) + lam) * I1bar ω) (Icc 0 q.ω₀) ω := fun ω hω ↦ by
      have hd := (hasDerivWithinAt_g_mul_survivalKernel_exp hq lam hω).const_mul (q.g 0 : ℂ)
      rw [show (fun y ↦ (q.g 0 : ℂ) * ((q.g y : ℂ) * ((survivalKernel q y : ℂ) *
          Complex.exp (-lam * (charAge q y : ℂ))))) = (fun y ↦ (q.g y : ℂ) * I1bar y) by
        ext y; dsimp only [I1bar]; ring] at hd
      exact hd.congr_deriv (by dsimp only [I1bar]; ring)
    have hz_rel : lam * zbar =
        (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω : ℂ) * (q.P ω : ℂ) * I1bar ω) - (q.σ : ℂ) * zbar := by
      rw [hintξ_rw, integral_weight_eq_of_rep hq (fun _ _ ↦ rfl) 1, mul_one]
      have hcancel : (lam + (q.σ : ℂ)) * zbar = (q.g 0 : ℂ) * intξ := by
        dsimp only [zbar]; rw [← mul_assoc, mul_div_cancel₀ _ hσ_ne]
      dsimp only [intξ] at hcancel; linear_combination hcancel
    have hbd_rel : (q.g 0 : ℂ) * I1bar 0 =
        (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) +
          (q.βe : ℂ) * (dfeS q : ℂ) * zbar := by
      rw [hI0, mul_one, integral_weight_eq_of_rep hq (fun _ _ ↦ rfl) (q.βh : ℂ), dfeS_def]
      have hfactor : ((q.r / q.μ₁ : ℝ) : ℂ) * (((q.g 0 : ℂ) * (q.βh : ℂ)) * intP) +
          (q.βe : ℂ) * ((q.r / q.μ₁ : ℝ) : ℂ) * zbar = (q.g 0 : ℂ) * dfeCharFn q lam := by
        dsimp only [zbar, intP, intξ]; rw [dfeCharFn_def]; ring
      dsimp only [intP] at hfactor; rw [hfactor, hchar, mul_one]
    have hy_rel :
        lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - (q.ρ : ℂ) * ybar - (q.μ₃ : ℂ) * ybar := by
      have hcancel : (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ :=
        mul_div_cancel₀ _ hμ₃_ne
      push_cast at hcancel; linear_combination hcancel
    have hx_rel : lam * xbar = -(q.μ₁ : ℂ) * xbar -
        (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) -
        (q.βe : ℂ) * (dfeS q : ℂ) * zbar + (q.ρ : ℂ) * ybar := by
      have hsub : (dfeS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, (q.βh : ℂ) * (q.P ω : ℂ) * I1bar ω) +
          (q.βe : ℂ) * (dfeS q : ℂ) * zbar = (q.g 0 : ℂ) := by rw [← hbd_rel, hI0, mul_one]
      linear_combination (mul_div_cancel₀ (-(q.g 0 : ℂ) + (q.ρ : ℂ) * ybar) hμ₁_ne :
        (lam + (q.μ₁ : ℂ)) * xbar = -(q.g 0 : ℂ) + (q.ρ : ℂ) * ybar) + hsub
    exact ⟨xbar, ybar, zbar, I1bar, ⟨hI_cont, hx_rel, hI_ode, hbd_rel, hy_rel, hz_rel⟩,
      Or.inr (Or.inr (Or.inr ⟨0, ⟨le_rfl, hq.ω₀_pos.le⟩, by rw [hI0]; exact one_ne_zero⟩))⟩

/-- Under `q.IsAdmissible`, `-(q.μ₁ : ℂ)` has strictly negative real part. -/
theorem neg_mu1_re_neg {q : BetweenHostParams} (hq : q.IsAdmissible) : (-(q.μ₁ : ℂ)).re < 0 := by
  simp [hq.μ₁_pos]

/-- Under `q.IsAdmissible`, `-((q.ρ + q.μ₃ : ℝ) : ℂ)` has strictly negative real part. -/
theorem neg_rho_add_mu3_re_neg {q : BetweenHostParams} (hq : q.IsAdmissible) :
    (-((q.ρ + q.μ₃ : ℝ) : ℂ)).re < 0 := by simp; linarith [hq.ρ_nonneg, hq.μ₃_pos]

/-- Under `q.IsAdmissible`, `-(q.σ : ℂ)` has strictly negative real part. -/
theorem neg_sigma_re_neg {q : BetweenHostParams} (hq : q.IsAdmissible) : (-(q.σ : ℂ)).re < 0 := by
  simp [hq.σ_pos]

/-- `-(q.μ₁ : ℂ)` always admits the decoupled nontrivial eigenmode `(1, 0, 0, 0)`. -/
theorem isDFEEigenmode_neg_mu1 (q : BetweenHostParams) :
    IsDFEEigenmode q (-(q.μ₁ : ℂ)) 1 0 0 (fun _ ↦ 0) := by
  rw [isDFEEigenmode_iff]
  refine ⟨continuousOn_const, by simp, fun ω _ ↦ ?_, by simp, by simp, by simp⟩
  simpa using hasDerivWithinAt_const ω (Icc 0 q.ω₀) (0 : ℂ)

/-- When `q.ρ + q.μ₃ ≠ q.μ₁`, `-((q.ρ + q.μ₃ : ℝ) : ℂ)` admits a decoupled nontrivial eigenmode
with `ybar = 1` and `I1bar ≡ 0`. -/
theorem isDFEEigenmode_neg_rho_add_mu3 {q : BetweenHostParams} (hne : q.ρ + q.μ₃ ≠ q.μ₁) :
    IsDFEEigenmode q (-((q.ρ + q.μ₃ : ℝ) : ℂ))
      (((q.ρ / (q.μ₁ - (q.ρ + q.μ₃)) : ℝ) : ℂ)) 1 0 (fun _ ↦ 0) := by
  have hdiff : ((q.μ₁ : ℂ) - ((q.ρ : ℂ) + (q.μ₃ : ℂ))) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne.symm
  rw [isDFEEigenmode_iff]
  refine ⟨continuousOn_const, ?_, fun ω _ ↦ ?_, by simp, ?_, by simp⟩
  · simp only [mul_zero, intervalIntegral.integral_zero, sub_zero, mul_one]
    push_cast; field_simp [hdiff]; ring
  · simpa using hasDerivWithinAt_const ω (Icc 0 q.ω₀) (0 : ℂ)
  · simp only [mul_one, mul_zero, zero_sub]; push_cast; ring

/-! ## 2. Real DFE Characteristic Function and Modulus Bound -/

/-- Real characteristic function $G(\lambda)$ for $\lambda \in (-\sigma, \infty)$, agreeing with
`dfeCharFn q (lam : ℂ)`. -/
def dfeCharFnReal (q : BetweenHostParams) (lam : ℝ) : ℝ :=
  (q.r / q.μ₁) *
    (q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω)) +
      q.βe / (lam + q.σ) * (∫ ω in (0 : ℝ)..q.ω₀,
        q.ξ ω * q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω)))

/-- Defining equality for `Cholera.dfeCharFnReal`. -/
theorem dfeCharFnReal_def (q : BetweenHostParams) (lam : ℝ) :
    dfeCharFnReal q lam =
      (q.r / q.μ₁) *
        (q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω)) +
          q.βe / (lam + q.σ) * (∫ ω in (0 : ℝ)..q.ω₀,
            q.ξ ω * q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω))) := rfl

/-- On the real axis, `dfeCharFn q (lam : ℂ)` coincides with `(dfeCharFnReal q lam : ℂ)`. -/
theorem dfeCharFn_ofReal (q : BetweenHostParams) (lam : ℝ) :
    dfeCharFn q (lam : ℂ) = (dfeCharFnReal q lam : ℂ) := by
  rw [dfeCharFn_def, dfeCharFnReal_def]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    intervalIntegral.integral_ofReal]; push_cast; ring

/-- At `lam = 0`, `dfeCharFnReal q 0 = reproductionNumber q`. -/
theorem dfeCharFnReal_zero_eq (q : BetweenHostParams) :
    dfeCharFnReal q 0 = reproductionNumber q :=
  Complex.ofReal_injective (by rw [← dfeCharFn_ofReal, Complex.ofReal_zero, dfeCharFn_zero_eq])

private lemma continuousOn_weight_P {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun ω ↦ q.P ω * survivalKernel q ω) (Icc 0 q.ω₀) :=
  hq.P_cont.mul (continuousOn_survivalKernel hq)

private lemma continuousOn_weight_ξP {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω) (Icc 0 q.ω₀) :=
  (hq.ξ_cont.mul hq.P_cont).mul (continuousOn_survivalKernel hq)

private lemma weight_P_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ q.P ω * survivalKernel q ω :=
  mul_nonneg (hq.P_nonneg hω) (survivalKernel_pos hq hω).le

private lemma weight_ξP_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ q.ξ ω * q.P ω * survivalKernel q ω :=
  mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω)) (survivalKernel_pos hq hω).le

private lemma charAge_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ charAge q ω := by
  rw [← charAge_zero q]; exact (strictMonoOn_charAge hq).monotoneOn ⟨le_rfl, hq.ω₀_pos.le⟩ hω hω.1

private lemma intervalIntegrable_laplace {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀)) (r : ℝ)
    {u v : ℝ} (hu : u ∈ Icc 0 q.ω₀) (hv : v ∈ Icc 0 q.ω₀) :
    IntervalIntegrable (fun ω ↦ f ω * Real.exp (-r * charAge q ω)) volume u v :=
  ((hf_cont.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_charAge hq)))).mono
    (uIcc_subset_Icc hu hv)).intervalIntegrable

private lemma intervalIntegrable_laplace_full {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀)) (r : ℝ) :
    IntervalIntegrable (fun ω ↦ f ω * Real.exp (-r * charAge q ω)) volume 0 q.ω₀ :=
  intervalIntegrable_laplace hq hf_cont r ⟨le_rfl, hq.ω₀_pos.le⟩ ⟨hq.ω₀_pos.le, le_rfl⟩

private lemma laplace_integral_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω) (lam : ℝ) :
    0 ≤ ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam * charAge q ω) :=
  intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
    mul_nonneg (hf_nonneg ω hω) (Real.exp_pos _).le

/-- Nonnegativity `0 ≤ dfeCharFnReal q lam` for `lam > -q.σ` under `q.IsAdmissible`. -/
theorem dfeCharFnReal_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam : ℝ} (hlam : -q.σ < lam) : 0 ≤ dfeCharFnReal q lam := by
  rw [dfeCharFnReal_def]; have hden : 0 < lam + q.σ := by linarith
  exact mul_nonneg (div_nonneg hq.r_pos.le hq.μ₁_pos.le) (add_nonneg
    (mul_nonneg hq.βh_nonneg (laplace_integral_nonneg hq (fun _ hω ↦ weight_P_nonneg hq hω) lam))
    (mul_nonneg (div_nonneg hq.βe_nonneg hden.le)
      (laplace_integral_nonneg hq (fun _ hω ↦ weight_ξP_nonneg hq hω) lam)))

private lemma exp_sub_exp_le_of_le {x y B : ℝ} (hyx : y ≤ x) (hx : x ≤ B) (hd : x - y ≤ 1 / 2) :
    Real.exp x - Real.exp y ≤ 2 * Real.exp B * (x - y) := by
  have h1 : 1 - (x - y) ≤ (Real.exp (x - y))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(x - y))]
  have h2 : Real.exp (x - y) ≤ (1 - (x - y))⁻¹ := by
    rw [← inv_inv (Real.exp (x - y))]; exact inv_anti₀ (by linarith) h1
  have h3 : (1 - (x - y))⁻¹ ≤ 1 + 2 * (x - y) := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (x - y)]
  have hmul := mul_le_mul (Real.exp_le_exp.mpr (hyx.trans hx))
    (by linarith : Real.exp (x - y) - 1 ≤ 2 * (x - y))
    (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hyx))) (Real.exp_pos B).le
  linarith [show Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]]

private lemma abs_exp_sub_exp_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B)
    (hxy : |x - y| ≤ 1 / 2) : |Real.exp x - Real.exp y| ≤ 2 * Real.exp B * |x - y| := by
  rcases le_total y x with hyx | hxy_le
  · have hnn : 0 ≤ x - y := sub_nonneg.mpr hyx
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)), abs_of_nonneg hnn]
    exact exp_sub_exp_le_of_le hyx hx (by rwa [abs_of_nonneg hnn] at hxy)
  · have hnn : 0 ≤ y - x := sub_nonneg.mpr hxy_le
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy_le)),
      abs_of_nonneg hnn]
    exact exp_sub_exp_le_of_le hxy_le hy (by rwa [abs_sub_comm, abs_of_nonneg hnn] at hxy)

private lemma continuous_laplace_integral {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀))
    (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω) :
    Continuous (fun lam : ℝ ↦ ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam * charAge q ω)) := by
  rw [continuous_iff_continuousAt]; intro lam₀; rw [Metric.continuousAt_iff]; intro ε hε
  let T : ℝ := maxTransitAge q; have hT_pos : 0 < T := maxTransitAge_pos hq
  let B : ℝ := (|lam₀| + 1) * T
  let L : ℝ := 2 * Real.exp B * T * ((∫ ω in (0 : ℝ)..q.ω₀, f ω) + 1)
  have hM_nonneg : 0 ≤ ∫ ω in (0 : ℝ)..q.ω₀, f ω :=
    intervalIntegral.integral_nonneg hq.ω₀_pos.le hf_nonneg
  have hL_pos : 0 < L := by positivity
  refine ⟨min (1 / (2 * (T + 1))) (ε / L),
    lt_min (div_pos zero_lt_one (by positivity)) (div_pos hε hL_pos), fun {lam} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hdist1 : |lam - lam₀| < 1 / (2 * (T + 1)) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hlam_abs : |lam| ≤ |lam₀| + 1 := by
    have h1 : |lam - lam₀| ≤ 1 := hdist1.le.trans ((div_le_one (by positivity)).mpr (by linarith))
    linarith [abs_sub_abs_le_abs_sub lam lam₀]
  have hpt : ∀ ω ∈ Icc 0 q.ω₀,
      |f ω * Real.exp (-lam * charAge q ω) - f ω * Real.exp (-lam₀ * charAge q ω)| ≤
        f ω * (2 * Real.exp B * T * |lam - lam₀|) := fun ω hω ↦ by
    have hG_nonneg := charAge_nonneg hq hω; have hG_le : charAge q ω ≤ T := (mapsTo_charAge hq hω).2
    have hx_le : -lam * charAge q ω ≤ B :=
      (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs lam]) hG_nonneg).trans
        (mul_le_mul_of_nonneg_left hG_le (by positivity))
    have hy_le : -lam₀ * charAge q ω ≤ B :=
      (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs lam₀]) hG_nonneg).trans
        (mul_le_mul_of_nonneg_left hG_le (by positivity))
    have hdiff_eq : |-lam * charAge q ω - -lam₀ * charAge q ω| = charAge q ω * |lam - lam₀| := by
      rw [show -lam * charAge q ω - -lam₀ * charAge q ω = charAge q ω * -(lam - lam₀) by ring,
        abs_mul, abs_of_nonneg hG_nonneg, abs_neg]
    have hdiff_le : |-lam * charAge q ω - -lam₀ * charAge q ω| ≤ 1 / 2 := hdiff_eq ▸
      (mul_le_mul (by linarith : charAge q ω ≤ T + 1) hdist1.le
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [show T + 1 ≠ 0 by linarith])
    rw [← mul_sub, abs_mul, abs_of_nonneg (hf_nonneg ω hω)]
    refine mul_le_mul_of_nonneg_left ((abs_exp_sub_exp_le hx_le hy_le hdiff_le).trans ?_)
      (hf_nonneg ω hω)
    rw [hdiff_eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG_le (abs_nonneg _))
      (by positivity)).trans_eq (by ring)
  rw [← intervalIntegral.integral_sub (intervalIntegrable_laplace_full hq hf_cont lam)
    (intervalIntegrable_laplace_full hq hf_cont lam₀)]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hq.ω₀_pos.le
    (f := fun ω ↦ f ω * Real.exp (-lam * charAge q ω) - f ω * Real.exp (-lam₀ * charAge q ω))
  simp only [Real.norm_eq_abs] at hnorm
  have hmono := intervalIntegral.integral_mono_on hq.ω₀_pos.le
    ((intervalIntegrable_laplace_full hq hf_cont lam).sub
      (intervalIntegrable_laplace_full hq hf_cont lam₀)).abs
    ((hf_cont.mono (by rw [uIcc_of_le hq.ω₀_pos.le])).intervalIntegrable.mul_const _) hpt
  rw [intervalIntegral.integral_mul_const] at hmono
  have hle_L : (∫ (x : ℝ) in (0 : ℝ)..q.ω₀, f x) * (2 * Real.exp B * T * |lam - lam₀|) ≤
      L * |lam - lam₀| := by dsimp only [L]; nlinarith [Real.exp_pos B, abs_nonneg (lam - lam₀)]
  exact (hnorm.trans (hmono.trans hle_L)).trans_lt
    ((lt_div_iff₀' hL_pos).mp (lt_of_lt_of_le hdist (min_le_right _ _)))

/-- Continuity of `dfeCharFnReal q` on `(-q.σ, ∞)` under `q.IsAdmissible`. -/
theorem continuousOn_dfeCharFnReal {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (dfeCharFnReal q) (Ioi (-q.σ)) := by
  have hI1 := continuous_laplace_integral hq
    (continuousOn_weight_P hq) (fun _ hω ↦ weight_P_nonneg hq hω)
  have hI2 := continuous_laplace_integral hq
    (continuousOn_weight_ξP hq) (fun _ hω ↦ weight_ξP_nonneg hq hω)
  have hden : ContinuousOn (fun lam : ℝ ↦ q.βe / (lam + q.σ)) (Ioi (-q.σ)) :=
    continuousOn_const.div (continuous_id.add continuous_const).continuousOn
      fun lam (hlam : -q.σ < lam) ↦ by linarith
  exact continuousOn_const.mul
    ((continuousOn_const.mul hI1.continuousOn).add (hden.mul hI2.continuousOn))

private lemma antitone_laplace_integral {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀))
    (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω) :
    Antitone (fun lam : ℝ ↦ ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam * charAge q ω)) :=
  fun _ _ hle ↦ intervalIntegral.integral_mono_on hq.ω₀_pos.le
    (intervalIntegrable_laplace_full hq hf_cont _)
    (intervalIntegrable_laplace_full hq hf_cont _) fun ω hω ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) (charAge_nonneg hq hω)))
      (hf_nonneg ω hω)

/-- Antitone monotonicity of `dfeCharFnReal q` on `(-q.σ, ∞)` under `q.IsAdmissible`. -/
theorem antitoneOn_dfeCharFnReal {q : BetweenHostParams} (hq : q.IsAdmissible) :
    AntitoneOn (dfeCharFnReal q) (Ioi (-q.σ)) := by
  intro lam₁ (h1 : -q.σ < lam₁) lam₂ (h2 : -q.σ < lam₂) hle
  rw [dfeCharFnReal_def, dfeCharFnReal_def]; have hden1 : 0 < lam₁ + q.σ := by linarith
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (antitone_laplace_integral hq
      (continuousOn_weight_P hq) (fun _ hω ↦ weight_P_nonneg hq hω) hle) hq.βh_nonneg)
    (mul_le_mul (div_le_div_of_nonneg_left hq.βe_nonneg hden1 (by linarith))
      (antitone_laplace_integral hq (continuousOn_weight_ξP hq)
        (fun _ hω ↦ weight_ξP_nonneg hq hω) hle)
      (laplace_integral_nonneg hq (fun _ hω ↦ weight_ξP_nonneg hq hω) lam₂)
      (div_nonneg hq.βe_nonneg hden1.le)))
    (div_nonneg hq.r_pos.le hq.μ₁_pos.le)

private lemma exists_Ioo_pos_of_integral_pos {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 a))
    (hint_pos : 0 < ∫ ω in (0 : ℝ)..a, f ω) : ∃ ω ∈ Ioo 0 a, 0 < f ω := by
  by_contra hno; push Not at hno
  have hle_Icc : ∀ ω ∈ Icc 0 a, f ω ≤ 0 := fun ω hω ↦ by
    have hclosed : IsClosed {ω ∈ Icc 0 a | f ω ≤ 0} :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    rw [← closure_Ioo ha.ne] at hω
    exact (hclosed.closure_subset_iff.mpr (fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hno x hx⟩) hω).2
  linarith [(intervalIntegral.integral_mono_on ha.le
    (hf_cont.mono (by rw [uIcc_of_le ha.le])).intervalIntegrable
    intervalIntegrable_const hle_Icc).trans_eq (by simp : (∫ _ in (0 : ℝ)..a, (0 : ℝ)) = 0)]

private lemma strictAnti_laplace_integral_of_pos {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀))
    (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω)
    (hint_pos : 0 < ∫ ω in (0 : ℝ)..q.ω₀, f ω) :
    StrictAnti (fun lam : ℝ ↦ ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam * charAge q ω)) := by
  intro lam₁ lam₂ hlt
  obtain ⟨ω₀', hω₀'_mem, hfω₀'⟩ := exists_Ioo_pos_of_integral_pos hq.ω₀_pos hf_cont hint_pos
  have hω₀'_Icc : ω₀' ∈ Icc 0 q.ω₀ := Ioo_subset_Icc_self hω₀'_mem
  have hG_pos : 0 < charAge q ω₀' := by
    rw [← charAge_zero q]; exact strictMonoOn_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω₀'_Icc hω₀'_mem.1
  let d : ℝ → ℝ :=
    fun ω ↦ f ω * Real.exp (-lam₁ * charAge q ω) - f ω * Real.exp (-lam₂ * charAge q ω)
  have hd_cont : ContinuousOn d (Icc 0 q.ω₀) :=
    (hf_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_charAge hq)))).sub
      (hf_cont.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_charAge hq))))
  have hd_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ d ω := fun ω hω ↦
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) (charAge_nonneg hq hω))) (hf_nonneg ω hω))
  have hd_pos : 0 < d ω₀' := sub_pos.mpr (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hlt) hG_pos)) hfω₀')
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hd_cont ω₀' hω₀'_Icc) (d ω₀' / 2) (half_pos hd_pos)
  let a : ℝ := max (ω₀' / 2) (ω₀' - δ / 2); let b : ℝ := min ((ω₀' + q.ω₀) / 2) (ω₀' + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hω₀'_mem.1, hω₀'_mem.2]
  have hsub_Icc : Icc a b ⊆ Icc 0 q.ω₀ := Icc_subset_Icc
    (le_trans (by linarith [hω₀'_mem.1]) (le_max_left _ _))
    (le_trans (min_le_left _ _) (by linarith [hω₀'_mem.2]))
  have hlow : ∀ ω ∈ Icc a b, d ω₀' / 2 ≤ d ω := fun ω hω ↦ by
    have hbd := hδ_ball (hsub_Icc hω) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (ω₀' / 2) (ω₀' - δ / 2), hω.1],
        by linarith [min_le_right ((ω₀' + q.ω₀) / 2) (ω₀' + δ / 2), hω.2]⟩)
    rw [Real.dist_eq, abs_lt] at hbd; linarith
  have hd_int : ∀ u v : ℝ, u ∈ Icc 0 q.ω₀ → v ∈ Icc 0 q.ω₀ → IntervalIntegrable d volume u v :=
    fun u v hu hv ↦ (hd_cont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have ha_mem := hsub_Icc ⟨le_rfl, hab.le⟩; have hb_mem := hsub_Icc ⟨hab.le, le_rfl⟩
  have hp1 : 0 ≤ ∫ ω in (0 : ℝ)..a, d ω := intervalIntegral.integral_nonneg (μ := volume) ha_mem.1
    fun ω hω ↦ hd_nonneg ω ⟨hω.1, hω.2.trans ha_mem.2⟩
  have hp3 : 0 ≤ ∫ ω in b..q.ω₀, d ω := intervalIntegral.integral_nonneg (μ := volume) hb_mem.2
    fun ω hω ↦ hd_nonneg ω ⟨hb_mem.1.trans hω.1, hω.2⟩
  have hp2 : 0 < ∫ ω in a..b, d ω := by
    have hc : ∫ _ in a..b, (d ω₀' / 2) = (d ω₀' / 2) * (b - a) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith [intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hd_int a b ha_mem hb_mem) hlow, mul_pos (half_pos hd_pos) (sub_pos.mpr hab)]
  have hd_total : (∫ ω in (0 : ℝ)..q.ω₀, d ω) =
      (∫ ω in (0 : ℝ)..a, d ω) + ((∫ ω in a..b, d ω) + ∫ ω in b..q.ω₀, d ω) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hd_int 0 a ⟨le_rfl, hq.ω₀_pos.le⟩ ha_mem) (hd_int a q.ω₀ ha_mem ⟨hq.ω₀_pos.le, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hd_int a b ha_mem hb_mem) (hd_int b q.ω₀ hb_mem ⟨hq.ω₀_pos.le, le_rfl⟩)]
  have hint_sub : (∫ ω in (0 : ℝ)..q.ω₀, d ω) =
      (∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam₁ * charAge q ω)) -
        ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam₂ * charAge q ω) :=
    intervalIntegral.integral_sub
      (intervalIntegrable_laplace_full hq hf_cont lam₁)
      (intervalIntegrable_laplace_full hq hf_cont lam₂)
  dsimp only
  linarith

/-- Strict antitone monotonicity of `dfeCharFnReal q` on `(-q.σ, ∞)` whenever direct or indirect
transmission is active. -/
theorem strictAntiOn_dfeCharFnReal {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hpos : 0 < q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω ∨
      0 < q.βe * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω) :
    StrictAntiOn (dfeCharFnReal q) (Ioi (-q.σ)) := by
  intro lam₁ (h1 : -q.σ < lam₁) lam₂ (h2 : -q.σ < lam₂) hlt
  rw [dfeCharFnReal_def, dfeCharFnReal_def]
  have hI2_nonneg := laplace_integral_nonneg hq (fun _ hω ↦ weight_ξP_nonneg hq hω) lam₂
  have hden1 : 0 < lam₁ + q.σ := by linarith
  refine mul_lt_mul_of_pos_left ?_ (div_pos hq.r_pos hq.μ₁_pos)
  rcases hpos with hβh_pos | hβe_pos
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strictAnti_laplace_integral_of_pos hq
      (continuousOn_weight_P hq) (fun _ hω ↦ weight_P_nonneg hq hω)
      (pos_of_mul_pos_right hβh_pos hq.βh_nonneg) hlt) (pos_of_mul_pos_left hβh_pos
        (intervalIntegral.integral_nonneg hq.ω₀_pos.le fun _ hω ↦ weight_P_nonneg hq hω)))
      (mul_le_mul (div_le_div_of_nonneg_left hq.βe_nonneg hden1 (by linarith))
        (antitone_laplace_integral hq (continuousOn_weight_ξP hq)
          (fun _ hω ↦ weight_ξP_nonneg hq hω) hlt.le) hI2_nonneg (div_nonneg hq.βe_nonneg hden1.le))
  · have hstrict2 := strictAnti_laplace_integral_of_pos hq (continuousOn_weight_ξP hq)
      (fun _ hω ↦ weight_ξP_nonneg hq hω) (pos_of_mul_pos_right hβe_pos hq.βe_nonneg) hlt
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (antitone_laplace_integral hq
      (continuousOn_weight_P hq) (fun _ hω ↦ weight_P_nonneg hq hω) hlt.le) hq.βh_nonneg)
      (mul_lt_mul_of_nonneg_of_pos (div_lt_div_of_pos_left (pos_of_mul_pos_left hβe_pos
        (intervalIntegral.integral_nonneg hq.ω₀_pos.le fun _ hω ↦ weight_ξP_nonneg hq hω))
        hden1 (by linarith)) hstrict2.le (div_nonneg hq.βe_nonneg (by linarith))
        (lt_of_le_of_lt hI2_nonneg hstrict2))

private lemma tendsto_laplace_integral_atTop {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 q.ω₀))
    (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω) :
    Tendsto (fun lam : ℝ ↦ ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam * charAge q ω))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ω_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hq.ω₀_pos.le⟩ : (Icc (0 : ℝ) q.ω₀).Nonempty) hf_cont
  let K : ℝ := max (f ω_max) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le : ∀ ω ∈ Icc 0 q.ω₀, f ω ≤ K :=
    fun ω hω ↦ (isMaxOn_iff.mp hmax ω hω).trans (le_max_left _ _)
  let δ : ℝ := min (q.ω₀ / 2) (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min (half_pos hq.ω₀_pos) (div_pos hε (by positivity))
  have hδ_lt : δ < q.ω₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hq.ω₀_pos)
  have hδ_mem : δ ∈ Icc 0 q.ω₀ := ⟨hδ_pos.le, hδ_lt.le⟩
  have hKδ : K * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hGδ_pos : 0 < charAge q δ := by
    rw [← charAge_zero q]; exact strictMonoOn_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩ hδ_mem hδ_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_mul_const hGδ_pos)).const_mul (K * q.ω₀) :
    Tendsto (fun lam : ℝ ↦ K * q.ω₀ * Real.exp (-lam * charAge q δ)) atTop (𝓝 0)))
    (ε / 2) (half_pos hε)
  refine ⟨max 0 N, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 ≤ lam := le_trans (le_max_left _ _) hlam
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (laplace_integral_nonneg hq hf_nonneg lam),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_laplace hq hf_cont lam ⟨le_rfl, hq.ω₀_pos.le⟩ hδ_mem)
      (intervalIntegrable_laplace hq hf_cont lam hδ_mem ⟨hq.ω₀_pos.le, le_rfl⟩)]
  have hpart1 : (∫ ω in (0 : ℝ)..δ, f ω * Real.exp (-lam * charAge q ω)) ≤ K * δ :=
    (intervalIntegral.integral_mono_on hδ_pos.le
      (intervalIntegrable_laplace hq hf_cont lam ⟨le_rfl, hq.ω₀_pos.le⟩ hδ_mem)
      intervalIntegrable_const fun ω hω ↦ by
        have hω' : ω ∈ Icc 0 q.ω₀ := ⟨hω.1, hω.2.trans hδ_lt.le⟩
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam0) (charAge_nonneg hq hω')))
          (hf_nonneg ω hω')).trans (by rw [mul_one]; exact hf_le ω hω')).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  have hpart2 : (∫ ω in δ..q.ω₀, f ω * Real.exp (-lam * charAge q ω)) ≤
      K * q.ω₀ * Real.exp (-lam * charAge q δ) :=
    ((intervalIntegral.integral_mono_on hδ_lt.le
      (intervalIntegrable_laplace hq hf_cont lam hδ_mem ⟨hq.ω₀_pos.le, le_rfl⟩)
      intervalIntegrable_const fun ω hω ↦ mul_le_mul (hf_le ω ⟨hδ_pos.le.trans hω.1, hω.2⟩)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((strictMonoOn_charAge hq).monotoneOn
          hδ_mem ⟨hδ_pos.le.trans hω.1, hω.2⟩ hω.1) (neg_nonpos.mpr hlam0)))
        (Real.exp_pos _).le hK_pos.le).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul]; ring)).trans
      ((mul_le_mul_of_nonneg_left (sub_le_self q.ω₀ hδ_pos.le)
        (mul_nonneg hK_pos.le (Real.exp_pos _).le)).trans_eq (by ring))
  have htail_lt := hN lam (le_trans (le_max_right _ _) hlam)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg hK_pos.le hq.ω₀_pos.le) (Real.exp_pos _).le)] at htail_lt
  linarith

/-- Decay of `dfeCharFnReal q` as `lam → ∞` under `q.IsAdmissible`. -/
theorem tendsto_dfeCharFnReal_atTop {q : BetweenHostParams} (hq : q.IsAdmissible) :
    Tendsto (dfeCharFnReal q) atTop (𝓝 0) := by
  have ht1 := (tendsto_laplace_integral_atTop hq
    (continuousOn_weight_P hq) (fun _ hω ↦ weight_P_nonneg hq hω)).const_mul q.βh
  have ht_den : Tendsto (fun lam : ℝ ↦ q.βe / (lam + q.σ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have ht2 := ht_den.mul (tendsto_laplace_integral_atTop hq
    (continuousOn_weight_ξP hq) (fun _ hω ↦ weight_ξP_nonneg hq hω))
  have hfn : dfeCharFnReal q = fun lam : ℝ ↦ (q.r / q.μ₁) *
      ((q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω)) +
        q.βe / (lam + q.σ) * ∫ ω in (0 : ℝ)..q.ω₀,
          q.ξ ω * q.P ω * survivalKernel q ω * Real.exp (-lam * charAge q ω)) :=
    funext fun lam ↦ dfeCharFnReal_def q lam
  rw [hfn]
  simpa only [mul_zero, add_zero] using (ht1.add ht2).const_mul (q.r / q.μ₁)

private lemma norm_laplace_integral_le {q : BetweenHostParams} (hq : q.IsAdmissible)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ f ω) (lam : ℂ) :
    ‖∫ ω in (0 : ℝ)..q.ω₀, ((f ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))‖ ≤
      ∫ ω in (0 : ℝ)..q.ω₀, f ω * Real.exp (-lam.re * charAge q ω) := by
  refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hq.ω₀_pos.le).trans
    (le_of_eq (intervalIntegral.integral_congr fun ω hω ↦ ?_))
  rw [uIcc_of_le hq.ω₀_pos.le] at hω
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_nonneg ω hω), Complex.norm_exp]; simp

/-- Complex modulus bound `‖dfeCharFn q lam‖ ≤ dfeCharFnReal q lam.re` in the closed right
half-plane `0 ≤ lam.re` (where `lam.re > -q.σ` automatically holds under `q.IsAdmissible`). -/
theorem norm_dfeCharFn_le {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam : ℂ} (hre : 0 ≤ lam.re) : ‖dfeCharFn q lam‖ ≤ dfeCharFnReal q lam.re := by
  rw [dfeCharFn_def, dfeCharFnReal_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hq.r_pos.le hq.μ₁_pos.le)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    (div_nonneg hq.r_pos.le hq.μ₁_pos.le)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.βh_nonneg]
    exact mul_le_mul_of_nonneg_left
      (norm_laplace_integral_le hq (fun _ hω ↦ weight_P_nonneg hq hω) lam) hq.βh_nonneg
  · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hq.βe_nonneg]
    have hden_pos : 0 < lam.re + q.σ := by linarith [hq.σ_pos]
    exact mul_le_mul
      (div_le_div_of_nonneg_left hq.βe_nonneg hden_pos
        (by simpa using Complex.re_le_norm (lam + (q.σ : ℂ))))
      (norm_laplace_integral_le hq (fun _ hω ↦ weight_ξP_nonneg hq hω) lam)
      (norm_nonneg _) (div_nonneg hq.βe_nonneg hden_pos.le)

/-! ## 3. Local Spectral Stability and Instability of the DFE (Theorem 2) -/

private lemma ne_poles_of_re_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam : ℂ} (hre : 0 ≤ lam.re) :
    lam ≠ -(q.μ₁ : ℂ) ∧ lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ) ∧ lam ≠ -(q.σ : ℂ) :=
  ⟨fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hq.μ₁_pos],
   fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hq.ρ_nonneg, hq.μ₃_pos],
   fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hq.σ_pos]⟩

/-- When `q.IsAdmissible` and `reproductionNumber q < 1`, the characteristic equation
`dfeCharFn q lam = 1` has no roots in the closed right half-plane `0 ≤ lam.re`. -/
theorem dfeCharFn_ne_one_of_re_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hR0 : reproductionNumber q < 1) {lam : ℂ} (hre : 0 ≤ lam.re) : dfeCharFn q lam ≠ 1 := by
  intro heq
  have h1 : (1 : ℝ) ≤ dfeCharFnReal q lam.re :=
    (by simp [heq] : (1 : ℝ) = ‖dfeCharFn q lam‖).trans_le (norm_dfeCharFn_le hq hre)
  have h2 : dfeCharFnReal q lam.re ≤ reproductionNumber q := by
    rw [← dfeCharFnReal_zero_eq]
    exact antitoneOn_dfeCharFnReal hq (show -q.σ < 0 by linarith [hq.σ_pos])
      (show -q.σ < lam.re by linarith [hq.σ_pos]) hre
  linarith

/-- Theorem 2 (subcritical spectral stability): when `q.IsAdmissible` and
`reproductionNumber q < 1`, every nontrivial eigenmode of `\label{3.3}` on `[0, q.ω₀]` has
strictly negative real part `lam.re < 0`. -/
theorem dfe_spectral_stability_of_reproductionNumber_lt_one {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR0 : reproductionNumber q < 1)
    {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ}
    (heig : IsDFEEigenmode q lam xbar ybar zbar I1bar)
    (hnontriv : xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0) :
    lam.re < 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨hμ₁, hμ₃, hσ⟩ := ne_poles_of_re_nonneg hq hnot
  exact dfeCharFn_ne_one_of_re_nonneg hq hR0 hnot
    ((isDFEEigenmode_nontrivial_iff hq hμ₁ hμ₃ hσ).mp ⟨xbar, ybar, zbar, I1bar, heig, hnontriv⟩)

/-- Existence and uniqueness of a positive real characteristic root `lam > 0` with
`dfeCharFnReal q lam = 1` whenever `q.IsAdmissible` and `1 < reproductionNumber q`. -/
theorem exists_unique_pos_dfeCharFnReal_eq_one_of_one_lt_reproductionNumber
    {q : BetweenHostParams} (hq : q.IsAdmissible) (hR0 : 1 < reproductionNumber q) :
    ∃! lam : ℝ, 0 < lam ∧ dfeCharFnReal q lam = 1 := by
  have hpos_int : 0 < q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω ∨
      0 < q.βe * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
    by_contra hno; push Not at hno; rw [reproductionNumber_def] at hR0
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq.r_pos.le hq.μ₁_pos.le) hno.1,
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hq.r_pos.le (mul_nonneg hq.μ₁_pos.le hq.σ_pos.le)) hno.2,
      show (q.r * q.βh / q.μ₁) * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω =
        (q.r / q.μ₁) * (q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) by ring,
      show (q.r * q.βe / (q.μ₁ * q.σ)) *
          ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω =
        (q.r / (q.μ₁ * q.σ)) * (q.βe * ∫ ω in (0 : ℝ)..q.ω₀,
          q.ξ ω * q.P ω * survivalKernel q ω) by ring]
  have hstrict := strictAntiOn_dfeCharFnReal hq hpos_int
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_dfeCharFnReal_atTop hq)) 1 zero_lt_one
  let b : ℝ := max 1 M
  have hb_lt1 := hM b (le_max_right _ _)
  have hb_gt : -q.σ < b := by linarith [hq.σ_pos, le_max_left (1 : ℝ) M]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dfeCharFnReal_nonneg hq hb_gt)] at hb_lt1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc'
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
    ((continuousOn_dfeCharFnReal hq).mono fun x (hx : x ∈ Icc 0 b) ↦
      show -q.σ < x by linarith [hq.σ_pos, hx.1])
    ⟨hb_lt1.le, by rw [dfeCharFnReal_zero_eq]; exact hR0.le⟩
  have hlam_pos : 0 < lam :=
    lt_of_le_of_ne hlam_mem.1 (fun h ↦ by rw [← h] at hlam_eq; linarith [dfeCharFnReal_zero_eq q])
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · linarith [hstrict (show -q.σ < lam' by linarith [hq.σ_pos])
      (show -q.σ < lam by linarith [hq.σ_pos]) hlt]
  · rfl
  · linarith [hstrict (show -q.σ < lam by linarith [hq.σ_pos])
      (show -q.σ < lam' by linarith [hq.σ_pos]) hgt]

/-- Theorem 2 (supercritical instability): when `q.IsAdmissible` and `1 < reproductionNumber q`,
there exists a unique real unstable eigenvalue `lam > 0` solving `dfeCharFnReal q lam = 1`, and a
nontrivial eigenmode of `\label{3.3}` with strictly positive real part `0 < lam.re`. -/
theorem dfe_unstable_of_one_lt_reproductionNumber {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR0 : 1 < reproductionNumber q) :
    (∃! lam : ℝ, 0 < lam ∧ dfeCharFnReal q lam = 1) ∧
      ∃ (lam xbar ybar zbar : ℂ) (I1bar : ℝ → ℂ),
        0 < lam.re ∧ IsDFEEigenmode q lam xbar ybar zbar I1bar ∧
          (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0) := by
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, huniq⟩ :=
    exists_unique_pos_dfeCharFnReal_eq_one_of_one_lt_reproductionNumber hq hR0
  have hre : 0 < (lam : ℂ).re := by simpa using hlam_pos
  obtain ⟨hμ₁, hμ₃, hσ⟩ := ne_poles_of_re_nonneg hq hre.le
  obtain ⟨xbar, ybar, zbar, I1bar, heig, hnontriv⟩ :=
    (isDFEEigenmode_nontrivial_iff hq hμ₁ hμ₃ hσ).mpr
      (by rw [dfeCharFn_ofReal, hlam_eq, Complex.ofReal_one])
  exact ⟨⟨lam, ⟨hlam_pos, hlam_eq⟩, huniq⟩, (lam : ℂ), xbar, ybar, zbar, I1bar, hre, heig, hnontriv⟩

/-! ## 4. Concrete Cholera Benchmark Corollaries -/

/-- On the subcritical cholera benchmark `Cholera.choleraSubcritParams`, every nontrivial DFE
eigenmode has strictly negative real part `lam.re < 0`. -/
theorem choleraSubcritParams_dfe_spectral_stability
    {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ}
    (heig : IsDFEEigenmode choleraSubcritParams lam xbar ybar zbar I1bar)
    (hnontriv : xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨
      ∃ ω ∈ Icc 0 choleraSubcritParams.ω₀, I1bar ω ≠ 0) : lam.re < 0 :=
  dfe_spectral_stability_of_reproductionNumber_lt_one
    choleraSubcritParams_isAdmissible reproductionNumber_choleraSubcritParams_lt_one heig hnontriv

/-- On the supercritical cholera benchmark `Cholera.choleraSupercritParams`, there exists a
unique real unstable eigenvalue `lam > 0` and a nontrivial DFE eigenmode with `0 < lam.re`. -/
theorem choleraSupercritParams_dfe_unstable :
    (∃! lam : ℝ, 0 < lam ∧ dfeCharFnReal choleraSupercritParams lam = 1) ∧
      ∃ (lam xbar ybar zbar : ℂ) (I1bar : ℝ → ℂ),
        0 < lam.re ∧ IsDFEEigenmode choleraSupercritParams lam xbar ybar zbar I1bar ∧
          (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨
            ∃ ω ∈ Icc 0 choleraSupercritParams.ω₀, I1bar ω ≠ 0) :=
  dfe_unstable_of_one_lt_reproductionNumber
    choleraSupercritParams_isAdmissible one_lt_reproductionNumber_choleraSupercritParams

end

end Papers.arxiv_2105_12675.Cholera

end
