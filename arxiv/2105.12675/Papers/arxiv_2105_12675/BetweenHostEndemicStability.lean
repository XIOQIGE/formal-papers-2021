module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostEndemic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Asymptotic Stability of the Endemic Equilibrium

This module formalizes the local stability analysis of the endemic equilibrium
`(endemicS q, endemicI q, endemicV q, endemicB q)` from Section 3.4 of Beryl Musundi's
immuno-epidemiological cholera paper (`arXiv:2105.12675v1`):

1. **Linearized endemic eigenvalue problem**: `Cholera.endemicDirectForce`
   defines the endemic direct transmission force $K = \int_0^{\omega_0} \beta_h P(\omega)
   I^*(\omega)\,\mathrm{d}\omega$, and `Cholera.IsEndemicEigenmode` formalizes the complex
   eigenvalue system `\label{3.10}` obtained by linearizing `\label{3.1}` around the endemic
   steady state with ansatz $e^{\lambda t}$.
2. **Exact eigenfunction representation and general characteristic equation**: Under
`q.IsAdmissible`, every eigenmode satisfies
   $I_1(\omega) = I_1(0) g(0) \pi(\omega) e^{-\lambda G(\omega)}$ on $[0, \omega_0]$
   (`Cholera.IsEndemicEigenmode.eq_inflow_mul_survivalKernel_cexp`). For
   $\lambda \notin \{-\mu_1, -(\rho + \mu_3), -\sigma\}$, `Cholera.endemicCharFn` defines the
   characteristic function of `\label{ex.2}`, and
   `Cholera.exists_nontrivial_isEndemicEigenmode_iff` proves exact equivalence between nontrivial
   eigenmodes of `\label{3.10}` and `endemicCharFn q lam = 1`.
3. **Permanent-immunity direct-transmission reduction and Theorem 3**: When
   `q.IsNoWaning` ($\rho = 0$), `q.βe = 0`, and $g(\omega) = 1$ on $[0, \omega_0]$,
   `Cholera.hatPi₁` defines $\hat{\pi}_1(\omega) = \exp(-\int_0^\omega \mu_2(\tau)\,
   \mathrm{d}\tau)$, `Cholera.endemicCharFn_eq_one_iff_reduced` reduces `\label{ex.2}` to
   `\label{ex.1}`, and `Cholera.endemic_spectral_stability_of_noWaning_direct` (Theorem 3)
   proves that for $\mathrm{Re}(\lambda) \ge 0$ the left-hand side has modulus strictly
   greater than $1$ while the right-hand side has modulus at most $1$, forcing
   $\mathrm{Re}(\lambda) < 0$ for every nontrivial eigenmode.
4. **Concrete supercritical direct-transmission benchmark**:
   `Cholera.choleraSupercritDirectParams_endemic_stability_benchmark` instantiates Theorem 3 on
   `{ choleraSupercritParams with βe := 0 }`, verifying $1 < \mathcal{R}_0$ and
   $\mathrm{Re}(\lambda) < 0$ for all nontrivial eigenmodes.

## Main declarations

- `Cholera.endemicDirectForce`, `Cholera.endemicDirectForce_def`,
  `Cholera.endemicDirectForce_pos`
- `Cholera.IsEndemicEigenmode`, `Cholera.isEndemicEigenmode_def`,
  `Cholera.isEndemicEigenmode_iff`,
  `Cholera.IsEndemicEigenmode.eq_inflow_mul_survivalKernel_cexp`,
  `Cholera.IsEndemicEigenmode.ybar_eq`, `Cholera.IsEndemicEigenmode.xbar_eq`,
  `Cholera.IsEndemicEigenmode.zbar_eq`
- `Cholera.endemicCharFn`, `Cholera.endemicCharFn_def`,
  `Cholera.exists_nontrivial_isEndemicEigenmode_iff`
- `Cholera.hatPi₁`, `Cholera.hatPi₁_def`, `Cholera.charAge_eq_self_of_g_eq_one`,
  `Cholera.survivalKernel_eq_hatPi₁_of_g_eq_one`, `Cholera.endemicCharFn_eq_one_iff_reduced`,
  `Cholera.endemic_spectral_stability_of_noWaning_direct`
- `Cholera.choleraSupercritDirectParams`, `Cholera.choleraSupercritDirectParams_def`,
  `Cholera.choleraSupercritDirectParams_endemic_stability_benchmark`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.4.
- Linearized endemic eigenvalue problem `\label{3.10}`, eigenfunction `\label{3.11}`, and
  characteristic equation `\label{ex.2}`: `Cholera.endemicDirectForce`,
  `Cholera.IsEndemicEigenmode`, `Cholera.endemicCharFn`,
  `Cholera.exists_nontrivial_isEndemicEigenmode_iff`.
- Reduced characteristic equation `\label{ex.1}` and Theorem 3: `Cholera.hatPi₁`,
  `Cholera.endemicCharFn_eq_one_iff_reduced`,
  `Cholera.endemic_spectral_stability_of_noWaning_direct`.

## Formalization Notes

- In `template.tex` lines 499 and 506 of `arXiv:2105.12675v1`, the exponential factor
  evaluated at the upper boundary $\omega_0$ in the formulas for $y$, $x$, and `\label{ex.2}`
  is misprinted with upper integration limit $\omega$ instead of $\omega_0$; the evaluation at
  $\omega_0$ comes from $I_1(\omega_0)$ in $\lambda y = g(\omega_0)I_1(\omega_0) - (\rho +
  \mu_3)y$.
- In `template.tex` line 502, the formula for $z$ misprints the upper integration limit as
  $\infty$ instead of $\omega_0$ (matching the bacterial equation in `\label{3.10}` and the
  corresponding term in `\label{ex.2}`).
- In `template.tex` line 530, the proof of Theorem 3 summarizes the bound $\le 1$ on line 528
  as "strictly less than one", though $\le 1$ already suffices since the left-hand side has
  modulus strictly greater than $1$.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Linearized Endemic Eigenvalue Problem -/

/-- Endemic direct human-to-human force of infection
`K = ∫₀^{ω₀} βh P(ω) I*(ω) dω` from Section 3.4 (`template.tex:504`). -/
def endemicDirectForce (q : BetweenHostParams) : ℝ :=
  ∫ ω in (0 : ℝ)..q.ω₀, q.βh * q.P ω * endemicI q ω

/-- Defining equality for `Cholera.endemicDirectForce`. -/
theorem endemicDirectForce_def (q : BetweenHostParams) :
    endemicDirectForce q = ∫ ω in (0 : ℝ)..q.ω₀, q.βh * q.P ω * endemicI q ω := rfl

/-- Factorization `endemicDirectForce q = endemicInflow q * (q.βh * ∫₀^{ω₀} P(ω) π(ω) dω)`. -/
theorem endemicDirectForce_eq_mul_integral (q : BetweenHostParams) :
    endemicDirectForce q =
      endemicInflow q * (q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) := by
  rw [endemicDirectForce_def]
  have hcongr : (∫ ω in (0 : ℝ)..q.ω₀, q.βh * q.P ω * endemicI q ω) =
      ∫ ω in (0 : ℝ)..q.ω₀, endemicInflow q * (q.βh * (q.P ω * survivalKernel q ω)) :=
    intervalIntegral.integral_congr fun ω _ ↦ by rw [endemicI_def]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- When `q.βe = 0`, `endemicDirectForce q = endemicInflow q * endemicForceDenom q`. -/
theorem endemicDirectForce_eq_mul_endemicForceDenom_of_betae_zero {q : BetweenHostParams}
    (hβe : q.βe = 0) :
    endemicDirectForce q = endemicInflow q * endemicForceDenom q := by
  rw [endemicDirectForce_eq_mul_integral, endemicForceDenom_def, hβe]
  simp only [zero_div, zero_mul, add_zero]

/-- Under `q.IsAdmissible`, `1 < reproductionNumber q`, and `q.βe = 0`, the endemic direct force
`endemicDirectForce q` is strictly positive. -/
theorem endemicDirectForce_pos {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hR : 1 < reproductionNumber q) (hβe : q.βe = 0) :
    0 < endemicDirectForce q := by
  rw [endemicDirectForce_eq_mul_endemicForceDenom_of_betae_zero hβe]
  exact mul_pos (endemicInflow_pos hq hR) (endemicForceDenom_pos hq (lt_trans zero_lt_one hR))

/-- Linearized eigenvalue problem `\label{3.10}` around the endemic equilibrium
`(endemicS q, endemicI q, endemicV q, endemicB q)` with complex growth rate `lam : ℂ` and
perturbation amplitudes `(xbar, ybar, zbar, I1bar)`. -/
def IsEndemicEigenmode (q : BetweenHostParams) (lam : ℂ) (xbar ybar zbar : ℂ)
    (I1bar : ℝ → ℂ) : Prop :=
  ContinuousOn I1bar (Icc 0 q.ω₀) ∧
    lam * xbar = -(q.μ₁ : ℂ) * xbar -
        (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) -
        xbar * (endemicDirectForce q : ℂ) -
        (q.βe : ℂ) * (endemicS q : ℂ) * zbar -
        (q.βe : ℂ) * (endemicB q : ℂ) * xbar + (q.ρ : ℂ) * ybar ∧
    (∀ ω ∈ Icc 0 q.ω₀,
      HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
        (-(((q.μ₂ ω : ℂ) + lam) * I1bar ω)) (Icc 0 q.ω₀) ω) ∧
    (q.g 0 : ℂ) * I1bar 0 =
      (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) +
        xbar * (endemicDirectForce q : ℂ) +
        (q.βe : ℂ) * (endemicS q : ℂ) * zbar +
        (q.βe : ℂ) * (endemicB q : ℂ) * xbar ∧
    lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - ((q.ρ + q.μ₃ : ℝ) : ℂ) * ybar ∧
    lam * zbar = (∫ ω in (0 : ℝ)..q.ω₀, ((q.ξ ω * q.P ω : ℝ) : ℂ) * I1bar ω) - (q.σ : ℂ) * zbar

/-- Defining equality for `Cholera.IsEndemicEigenmode`. -/
theorem isEndemicEigenmode_def (q : BetweenHostParams) (lam : ℂ) (xbar ybar zbar : ℂ)
    (I1bar : ℝ → ℂ) :
    IsEndemicEigenmode q lam xbar ybar zbar I1bar =
      (ContinuousOn I1bar (Icc 0 q.ω₀) ∧
        lam * xbar = -(q.μ₁ : ℂ) * xbar -
            (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) -
            xbar * (endemicDirectForce q : ℂ) -
            (q.βe : ℂ) * (endemicS q : ℂ) * zbar -
            (q.βe : ℂ) * (endemicB q : ℂ) * xbar + (q.ρ : ℂ) * ybar ∧
        (∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
            (-(((q.μ₂ ω : ℂ) + lam) * I1bar ω)) (Icc 0 q.ω₀) ω) ∧
        (q.g 0 : ℂ) * I1bar 0 =
          (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) +
            xbar * (endemicDirectForce q : ℂ) +
            (q.βe : ℂ) * (endemicS q : ℂ) * zbar +
            (q.βe : ℂ) * (endemicB q : ℂ) * xbar ∧
        lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - ((q.ρ + q.μ₃ : ℝ) : ℂ) * ybar ∧
        lam * zbar =
          (∫ ω in (0 : ℝ)..q.ω₀, ((q.ξ ω * q.P ω : ℝ) : ℂ) * I1bar ω) - (q.σ : ℂ) * zbar) := rfl

/-- Characterization of `Cholera.IsEndemicEigenmode`. -/
@[simp, grind =]
theorem isEndemicEigenmode_iff {q : BetweenHostParams} {lam xbar ybar zbar : ℂ}
    {I1bar : ℝ → ℂ} :
    IsEndemicEigenmode q lam xbar ybar zbar I1bar ↔
      ContinuousOn I1bar (Icc 0 q.ω₀) ∧
        lam * xbar = -(q.μ₁ : ℂ) * xbar -
            (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) -
            xbar * (endemicDirectForce q : ℂ) -
            (q.βe : ℂ) * (endemicS q : ℂ) * zbar -
            (q.βe : ℂ) * (endemicB q : ℂ) * xbar + (q.ρ : ℂ) * ybar ∧
        (∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun y ↦ (q.g y : ℂ) * I1bar y)
            (-(((q.μ₂ ω : ℂ) + lam) * I1bar ω)) (Icc 0 q.ω₀) ω) ∧
        (q.g 0 : ℂ) * I1bar 0 =
          (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) +
            xbar * (endemicDirectForce q : ℂ) +
            (q.βe : ℂ) * (endemicS q : ℂ) * zbar +
            (q.βe : ℂ) * (endemicB q : ℂ) * xbar ∧
        lam * ybar = (q.g q.ω₀ : ℂ) * I1bar q.ω₀ - ((q.ρ + q.μ₃ : ℝ) : ℂ) * ybar ∧
        lam * zbar =
          (∫ ω in (0 : ℝ)..q.ω₀, ((q.ξ ω * q.P ω : ℝ) : ℂ) * I1bar ω) - (q.σ : ℂ) * zbar :=
  Iff.rfl

/-! ## 2. Exact Eigenfunction Solution and Characteristic Equation
-/

private lemma continuousOn_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
  hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'

private lemma hasDerivWithinAt_ofReal_comp {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {ω : ℝ}
    (hf : HasDerivWithinAt f f' s ω) :
    HasDerivWithinAt (fun y ↦ (f y : ℂ)) (f' : ℂ) s ω :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt ω hf

private lemma hasDerivWithinAt_exp_int_μ₂_g_complex {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun y ↦ ((Real.exp (∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ) : ℝ) : ℂ))
      (((q.μ₂ ω / q.g ω) * Real.exp (∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) : ℝ) : ℂ)
      (Icc 0 q.ω₀) ω := by
  have hint : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 ω :=
    ((continuousOn_div_μ₂_g hq).mono (uIcc_subset_Icc ⟨le_rfl, hq.ω₀_pos.le⟩ hω)).intervalIntegrable
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ q.μ₂ τ / q.g τ) (𝓝[Icc 0 q.ω₀] ω) :=
    (continuousOn_div_μ₂_g hq).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω
  have hprim : HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ)
      (q.μ₂ ω / q.g ω) (Icc 0 q.ω₀) ω :=
    integral_hasDerivWithinAt_right hint hmeas ((continuousOn_div_μ₂_g hq) ω hω)
  exact hasDerivWithinAt_ofReal_comp (hprim.exp.congr_deriv (by ring))

private lemma hasDerivWithinAt_cexp_lam_charAge {q : BetweenHostParams} (hq : q.IsAdmissible)
    (lam : ℂ) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun y ↦ Complex.exp (lam * (charAge q y : ℂ)))
      (Complex.exp (lam * (charAge q ω : ℂ)) * (lam * ((q.g ω)⁻¹ : ℂ))) (Icc 0 q.ω₀) ω := by
  have hG : HasDerivWithinAt (fun y ↦ lam * (charAge q y : ℂ))
      (lam * ((q.g ω)⁻¹ : ℂ)) (Icc 0 q.ω₀) ω := by
    rw [← Complex.ofReal_inv]
    exact (hasDerivWithinAt_ofReal_comp (hasDerivWithinAt_charAge hq hω)).const_mul lam
  exact (Complex.hasDerivAt_exp _).comp_hasDerivWithinAt ω hG

private lemma constant_of_hasDerivWithinAt_complex_zero (b : ℝ) {F : ℝ → ℂ}
    (hF_cont : ContinuousOn F (Icc 0 b))
    (hF_deriv : ∀ y ∈ Icc 0 b, HasDerivWithinAt F 0 (Icc 0 b) y)
    {ω : ℝ} (hω : ω ∈ Icc 0 b) :
    F ω = F 0 := by
  have hre_right : ∀ y ∈ Ico 0 b, HasDerivWithinAt (fun x ↦ (F x).re) 0 (Ici y) y := fun y hy ↦ by
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y
      (hF_deriv y (mem_Icc_of_Ico hy))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    simpa only [Function.comp_def, Complex.reCLM_apply, map_zero] using hd
  have him_right : ∀ y ∈ Ico 0 b, HasDerivWithinAt (fun x ↦ (F x).im) 0 (Ici y) y := fun y hy ↦ by
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt y
      (hF_deriv y (mem_Icc_of_Ico hy))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    simpa only [Function.comp_def, Complex.imCLM_apply, map_zero] using hd
  exact Complex.ext
    (constant_of_has_deriv_right_zero (Complex.continuous_re.comp_continuousOn hF_cont)
      hre_right ω hω)
    (constant_of_has_deriv_right_zero (Complex.continuous_im.comp_continuousOn hF_cont)
      him_right ω hω)

/-- Integrating-factor solution `\label{3.11}` of the linearized infected ODE in `\label{3.10}`:
under `q.IsAdmissible`, every eigenmode satisfies
`I1bar ω = I1bar 0 * (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) *`
`Complex.exp (-lam * (charAge q ω : ℂ))` for all `ω ∈ [0, q.ω₀]`. -/
theorem IsEndemicEigenmode.eq_inflow_mul_survivalKernel_cexp {q : BetweenHostParams}
    {lam xbar ybar zbar : ℂ} {I1bar : ℝ → ℂ}
    (heig : IsEndemicEigenmode q lam xbar ybar zbar I1bar)
    (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    I1bar ω =
      I1bar 0 * (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) *
        Complex.exp (-lam * (charAge q ω : ℂ)) := by
  let E₁ : ℝ → ℂ := fun y ↦ ((Real.exp (∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ) : ℝ) : ℂ)
  let E₂ : ℝ → ℂ := fun y ↦ Complex.exp (lam * (charAge q y : ℂ))
  let F : ℝ → ℂ := fun y ↦ ((q.g y : ℂ) * I1bar y) * (E₁ y * E₂ y)
  have hF_deriv : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt F 0 (Icc 0 q.ω₀) y := fun y hy ↦ by
    have hd := (heig.2.2.1 y hy).mul
      ((hasDerivWithinAt_exp_int_μ₂_g_complex hq hy).mul
        (hasDerivWithinAt_cexp_lam_charAge hq lam hy))
    refine hd.congr_deriv ?_
    have hgy : (q.g y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hy).ne'
    dsimp only [Pi.mul_apply]
    push_cast
    field_simp [hgy]
    ring
  have hconst := constant_of_hasDerivWithinAt_complex_zero q.ω₀
    (fun y hy ↦ (hF_deriv y hy).continuousWithinAt) hF_deriv hω
  have hF0 : F 0 = (q.g 0 : ℂ) * I1bar 0 := by simp [F, E₁, E₂]
  rw [hF0] at hconst
  have hgω : (q.g ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hω).ne'
  have hE₁_ne : E₁ ω ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hE₂_ne : E₂ ω ≠ 0 := Complex.exp_ne_zero _
  have hdiv : (q.g ω : ℂ) * I1bar ω =
      ((q.g 0 : ℂ) * I1bar 0) * ((Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) : ℝ) : ℂ) *
        Complex.exp (-lam * (charAge q ω : ℂ)) := by
    rw [eq_div_of_mul_eq (mul_ne_zero hE₁_ne hE₂_ne) hconst]
    dsimp only [E₁, E₂]
    rw [Real.exp_neg, Complex.ofReal_inv, show -lam * (charAge q ω : ℂ) =
      -(lam * (charAge q ω : ℂ)) by ring, Complex.exp_neg]
    field_simp [hE₁_ne, hE₂_ne]
  rw [survivalKernel_def, Complex.ofReal_mul, Complex.ofReal_inv]
  calc I1bar ω = ((q.g ω : ℂ) * I1bar ω) * ((q.g ω : ℂ))⁻¹ := by field_simp [hgω]
    _ = (((q.g 0 : ℂ) * I1bar 0) *
          ((Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q ω : ℂ))) * ((q.g ω : ℂ))⁻¹ := by rw [hdiv]
    _ = I1bar 0 * (q.g 0 : ℂ) *
          (((q.g ω : ℂ))⁻¹ * ((Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) : ℝ) : ℂ)) *
          Complex.exp (-lam * (charAge q ω : ℂ)) := by ring

private lemma integral_weight_mul_cexp_eq (q : BetweenHostParams) (lam c : ℂ) (w : ℝ → ℝ)
    {I1bar : ℝ → ℂ}
    (hI : ∀ ω ∈ Icc 0 q.ω₀,
      I1bar ω = c * (survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ)))
    (hω₀ : 0 ≤ q.ω₀) :
    (∫ ω in (0 : ℝ)..q.ω₀, (w ω : ℂ) * I1bar ω) =
      c * ∫ ω in (0 : ℝ)..q.ω₀,
        ((w ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ)) := by
  have hc : (∫ ω in (0 : ℝ)..q.ω₀, (w ω : ℂ) * I1bar ω) =
      ∫ ω in (0 : ℝ)..q.ω₀, c *
        (((w ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))) :=
    intervalIntegral.integral_congr fun ω hω ↦ by
      rw [uIcc_of_le hω₀] at hω
      rw [hI ω hω]
      push_cast
      ring
  rw [hc, intervalIntegral.integral_const_mul]

/-- Exact formula for the recovered perturbation `ybar` in terms of `I1bar 0`. -/
theorem IsEndemicEigenmode.ybar_eq {q : BetweenHostParams} {lam xbar ybar zbar : ℂ}
    {I1bar : ℝ → ℂ} (heig : IsEndemicEigenmode q lam xbar ybar zbar I1bar)
    (hq : q.IsAdmissible) (hρμ₃ : lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ)) :
    ybar =
      (I1bar 0 * (q.g 0 : ℂ)) *
        (((q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) / (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ))) := by
  have hden : lam + ((q.ρ + q.μ₃ : ℝ) : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hρμ₃
  have hIω₀ := heig.eq_inflow_mul_survivalKernel_cexp hq ⟨hq.ω₀_pos.le, le_rfl⟩
  have hy_eq := heig.2.2.2.2.1
  rw [hIω₀] at hy_eq
  push_cast at hden hy_eq ⊢
  rw [← mul_div_assoc, eq_div_iff hden]
  linear_combination hy_eq

/-- Exact formula for the susceptible perturbation `xbar` in terms of `I1bar 0`. -/
theorem IsEndemicEigenmode.xbar_eq {q : BetweenHostParams} {lam xbar ybar zbar : ℂ}
    {I1bar : ℝ → ℂ} (heig : IsEndemicEigenmode q lam xbar ybar zbar I1bar)
    (hq : q.IsAdmissible) (hμ₁ : lam ≠ -(q.μ₁ : ℂ)) (hρμ₃ : lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ)) :
    xbar =
      (I1bar 0 * (q.g 0 : ℂ)) *
        ((((q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
            Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) /
          (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) - 1) /
        (lam + (q.μ₁ : ℂ))) := by
  have hden : lam + (q.μ₁ : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hμ₁
  have hmul : (lam + (q.μ₁ : ℂ)) * xbar = (q.ρ : ℂ) * ybar - (q.g 0 : ℂ) * I1bar 0 := by
    linear_combination heig.2.1 + heig.2.2.2.1
  rw [heig.ybar_eq hq hρμ₃] at hmul
  push_cast at hmul ⊢
  rw [← mul_div_assoc, eq_div_iff hden]
  linear_combination hmul

/-- Exact formula for the environmental bacterial perturbation `zbar` in terms of `I1bar 0`. -/
theorem IsEndemicEigenmode.zbar_eq {q : BetweenHostParams} {lam xbar ybar zbar : ℂ}
    {I1bar : ℝ → ℂ} (heig : IsEndemicEigenmode q lam xbar ybar zbar I1bar)
    (hq : q.IsAdmissible) (hσ : lam ≠ -(q.σ : ℂ)) :
    zbar =
      (I1bar 0 * (q.g 0 : ℂ)) *
        ((∫ ω in (0 : ℝ)..q.ω₀,
          ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
            Complex.exp (-lam * (charAge q ω : ℂ))) /
        (lam + (q.σ : ℂ))) := by
  have hden : lam + (q.σ : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hσ
  have hint := integral_weight_mul_cexp_eq q lam (I1bar 0 * (q.g 0 : ℂ)) (fun ω ↦ q.ξ ω * q.P ω)
    (fun _ hω ↦ heig.eq_inflow_mul_survivalKernel_cexp hq hω) hq.ω₀_pos.le
  rw [← mul_div_assoc, eq_div_iff hden]
  have hz := heig.2.2.2.2.2
  rw [hint] at hz
  linear_combination hz

/-- General linearized endemic characteristic function (`\label{ex.2}`, right-hand side) around
the endemic steady state `(endemicS q, endemicI q, endemicV q, endemicB q)`. -/
def endemicCharFn (q : BetweenHostParams) (lam : ℂ) : ℂ :=
  let returnTerm : ℂ :=
    (((q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
        Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) /
      (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) - 1) /
    (lam + (q.μ₁ : ℂ))
  (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀,
      ((q.βh * q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))) +
    returnTerm * (endemicDirectForce q : ℂ) +
    (q.βe : ℂ) * (endemicS q : ℂ) *
      ((∫ ω in (0 : ℝ)..q.ω₀,
        ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q ω : ℂ))) /
        (lam + (q.σ : ℂ))) +
    (q.βe : ℂ) * (endemicB q : ℂ) * returnTerm

/-- Defining equality for `Cholera.endemicCharFn`. -/
theorem endemicCharFn_def (q : BetweenHostParams) (lam : ℂ) :
    endemicCharFn q lam =
      let returnTerm : ℂ :=
        (((q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
            Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) /
          (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) - 1) /
        (lam + (q.μ₁ : ℂ))
      (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀,
          ((q.βh * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
            Complex.exp (-lam * (charAge q ω : ℂ))) +
        returnTerm * (endemicDirectForce q : ℂ) +
        (q.βe : ℂ) * (endemicS q : ℂ) *
          ((∫ ω in (0 : ℝ)..q.ω₀,
            ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
              Complex.exp (-lam * (charAge q ω : ℂ))) /
            (lam + (q.σ : ℂ))) +
        (q.βe : ℂ) * (endemicB q : ℂ) * returnTerm := rfl

private lemma hasDerivWithinAt_g_mul_survivalKernel_cexp {q : BetweenHostParams}
    (hq : q.IsAdmissible) (lam : ℂ) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt
      (fun y ↦ (q.g y : ℂ) * ((survivalKernel q y : ℂ) * Complex.exp (-lam * (charAge q y : ℂ))))
      (-(((q.μ₂ ω : ℂ) + lam) *
        ((survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ)))))
      (Icc 0 q.ω₀) ω := by
  have h1 := hasDerivWithinAt_ofReal_comp (hasDerivWithinAt_g_mul_survivalKernel hq hω)
  have h2 := hasDerivWithinAt_cexp_lam_charAge hq (-lam) hω
  refine ((h1.mul h2).congr (fun y _ ↦ ?_) ?_).congr_deriv ?_
  · dsimp only [Pi.mul_apply]; push_cast; ring
  · dsimp only [Pi.mul_apply]; push_cast; ring
  · have hgω : (q.g ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos hω).ne'
    push_cast
    field_simp [hgω]
    ring

/-- Equivalence between nontrivial eigenmodes of the linearized endemic system `\label{3.10}`
and roots of the characteristic equation `endemicCharFn q lam = 1` away from
the compartment decay poles `{-μ₁, -(ρ + μ₃), -σ}`. -/
theorem exists_nontrivial_isEndemicEigenmode_iff {q : BetweenHostParams} (hq : q.IsAdmissible)
    {lam : ℂ} (hμ₁ : lam ≠ -(q.μ₁ : ℂ)) (hρμ₃ : lam ≠ -((q.ρ + q.μ₃ : ℝ) : ℂ))
    (hσ : lam ≠ -(q.σ : ℂ)) :
    (∃ xbar ybar zbar : ℂ, ∃ I1bar : ℝ → ℂ,
      IsEndemicEigenmode q lam xbar ybar zbar I1bar ∧
      (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0)) ↔
    endemicCharFn q lam = 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
  have hg0 : (q.g 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq.g_pos h0).ne'
  constructor
  · rintro ⟨xbar, ybar, zbar, I1bar, heig, hnt⟩
    have hI0_ne : I1bar 0 ≠ 0 := by
      intro hI0
      rcases hnt with hx | hy | hz | ⟨ω, hω, hIω⟩
      · exact hx (by rw [heig.xbar_eq hq hμ₁ hρμ₃, hI0]; simp)
      · exact hy (by rw [heig.ybar_eq hq hρμ₃, hI0]; simp)
      · exact hz (by rw [heig.zbar_eq hq hσ, hI0]; simp)
      · exact hIω (by rw [heig.eq_inflow_mul_survivalKernel_cexp hq hω, hI0]; simp)
    have hint_load := integral_weight_mul_cexp_eq q lam (I1bar 0 * (q.g 0 : ℂ))
      (fun ω ↦ q.βh * q.P ω)
      (fun _ hω ↦ heig.eq_inflow_mul_survivalKernel_cexp hq hω) hq.ω₀_pos.le
    have hbd := heig.2.2.2.1
    rw [hint_load, heig.xbar_eq hq hμ₁ hρμ₃, heig.zbar_eq hq hσ] at hbd
    have hfactor : (I1bar 0 * (q.g 0 : ℂ)) * 1 =
        (I1bar 0 * (q.g 0 : ℂ)) * endemicCharFn q lam := by
      rw [mul_one, endemicCharFn_def]; dsimp only; linear_combination hbd
    exact (mul_left_cancel₀ (mul_ne_zero hI0_ne hg0) hfactor).symm
  · intro hchar
    let I1bar : ℝ → ℂ := fun ω ↦
      (q.g 0 : ℂ) * (survivalKernel q ω : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))
    let returnTerm : ℂ :=
      (((q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) /
        (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) - 1) /
      (lam + (q.μ₁ : ℂ))
    let ybar : ℂ :=
      (q.g 0 : ℂ) * (((q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
        Complex.exp (-lam * (charAge q q.ω₀ : ℂ)) / (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)))
    let xbar : ℂ := (q.g 0 : ℂ) * returnTerm
    let zbar : ℂ :=
      (q.g 0 : ℂ) * ((∫ ω in (0 : ℝ)..q.ω₀,
        ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q ω : ℂ))) /
        (lam + (q.σ : ℂ)))
    have hI0 : I1bar 0 = 1 := by
      dsimp only [I1bar]
      rw [survivalKernel_zero, charAge_zero, Complex.ofReal_inv]
      simp [hg0]
    refine ⟨xbar, ybar, zbar, I1bar, ?_, Or.inr (Or.inr (Or.inr ⟨0, h0, by simp [hI0]⟩))⟩
    have hden₁ : lam + (q.μ₁ : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hμ₁
    have hden₃ : lam + ((q.ρ + q.μ₃ : ℝ) : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hρμ₃
    have hdenσ : lam + (q.σ : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hσ
    have hint_load := integral_weight_mul_cexp_eq q lam (q.g 0 : ℂ)
      (fun ω ↦ q.βh * q.P ω) (fun _ _ ↦ rfl) hq.ω₀_pos.le
    have hint_shed := integral_weight_mul_cexp_eq q lam (q.g 0 : ℂ)
      (fun ω ↦ q.ξ ω * q.P ω) (fun _ _ ↦ rfl) hq.ω₀_pos.le
    have hbd_hold : (q.g 0 : ℂ) * I1bar 0 =
        (endemicS q : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀, ((q.βh * q.P ω : ℝ) : ℂ) * I1bar ω) +
          xbar * (endemicDirectForce q : ℂ) +
          (q.βe : ℂ) * (endemicS q : ℂ) * zbar +
          (q.βe : ℂ) * (endemicB q : ℂ) * xbar := by
      rw [hI0, mul_one, hint_load]
      calc (q.g 0 : ℂ) = (q.g 0 : ℂ) * endemicCharFn q lam := by rw [hchar, mul_one]
        _ = _ := by rw [endemicCharFn_def]; dsimp only [xbar, zbar, returnTerm]; ring
    have hxy_rel : (lam + (q.μ₁ : ℂ)) * xbar = (q.ρ : ℂ) * ybar - (q.g 0 : ℂ) * I1bar 0 := by
      dsimp only [xbar, ybar, returnTerm]
      rw [hI0, mul_one, mul_left_comm, mul_div_cancel₀ _ hden₁]
      push_cast; ring
    rw [isEndemicEigenmode_iff]
    refine ⟨?_, ?_, ?_, hbd_hold, ?_, ?_⟩
    · exact (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_survivalKernel hq))).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_charAge hq))))
    · linear_combination hxy_rel - hbd_hold
    · intro ω hω
      have hd := (hasDerivWithinAt_g_mul_survivalKernel_cexp hq lam hω).const_mul (q.g 0 : ℂ)
      refine (hd.congr (fun y _ ↦ ?_) ?_).congr_deriv ?_ <;> (dsimp only [I1bar]; ring)
    · have hmul : ybar * (lam + ((q.ρ + q.μ₃ : ℝ) : ℂ)) =
          (q.g 0 : ℂ) * (((q.g q.ω₀ * survivalKernel q q.ω₀ : ℝ) : ℂ) *
            Complex.exp (-lam * (charAge q q.ω₀ : ℂ))) := by
        dsimp only [ybar]; rw [mul_assoc, div_mul_cancel₀ _ hden₃]
      dsimp only [I1bar]; push_cast at hmul ⊢; linear_combination hmul
    · rw [hint_shed]
      have hmul : zbar * (lam + (q.σ : ℂ)) =
          (q.g 0 : ℂ) * ∫ ω in (0 : ℝ)..q.ω₀,
            ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
              Complex.exp (-lam * (charAge q ω : ℂ)) := by
        dsimp only [zbar]; rw [mul_assoc, div_mul_cancel₀ _ hdenσ]
      linear_combination hmul

/-! ## 3. Permanent-Immunity Direct-Transmission Reduction and Theorem 3 -/

/-- Unit-growth infected survival factor $\hat{\pi}_1(\omega) = \exp(-\int_0^\omega \mu_2(\tau)\,
\mathrm{d}\tau)$ from Theorem 3 (`template.tex:515`). -/
def hatPi₁ (q : BetweenHostParams) (ω : ℝ) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ)

/-- Defining equality for `Cholera.hatPi₁`. -/
theorem hatPi₁_def (q : BetweenHostParams) (ω : ℝ) :
    hatPi₁ q ω = Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ) := rfl

/-- When `g ≡ 1` on `[0, q.ω₀]`, the characteristic transit age equals `ω` on `[0, q.ω₀]`. -/
theorem charAge_eq_self_of_g_eq_one {q : BetweenHostParams}
    (hg : ∀ ω ∈ Icc 0 q.ω₀, q.g ω = 1) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    charAge q ω = ω := by
  rw [charAge_def]
  have hcongr : (∫ τ in (0 : ℝ)..ω, (q.g τ)⁻¹) = ∫ _ in (0 : ℝ)..ω, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hω.1] at hτ
    rw [hg τ ⟨hτ.1, hτ.2.trans hω.2⟩, inv_one]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- When `g ≡ 1` on `[0, q.ω₀]`, `survivalKernel q ω` coincides with `hatPi₁ q ω` on `[0, q.ω₀]`. -/
theorem survivalKernel_eq_hatPi₁_of_g_eq_one {q : BetweenHostParams}
    (hg : ∀ ω ∈ Icc 0 q.ω₀, q.g ω = 1) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    survivalKernel q ω = hatPi₁ q ω := by
  rw [survivalKernel_def, hatPi₁_def, hg ω hω, inv_one, one_mul]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hω.1] at hτ
  rw [hg τ ⟨hτ.1, hτ.2.trans hω.2⟩, div_one]

/-- Reduction of the general endemic characteristic equation `endemicCharFn q lam = 1` to
`\label{ex.1}` under permanent immunity (`q.IsNoWaning`), zero environmental
transmission (`q.βe = 0`), and unit immune-status growth (`g ≡ 1` on `[0, q.ω₀]`). -/
theorem endemicCharFn_eq_one_iff_reduced {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hnw : q.IsNoWaning) (hβe : q.βe = 0) (hg : ∀ ω ∈ Icc 0 q.ω₀, q.g ω = 1)
    {lam : ℂ} (hμ₁ : lam ≠ -(q.μ₁ : ℂ)) :
    endemicCharFn q lam = 1 ↔
      (lam + ((q.μ₁ + endemicDirectForce q : ℝ) : ℂ)) / (lam + (q.μ₁ : ℂ)) =
        (endemicS q : ℂ) * ∫ ω in (0 : ℝ)..q.ω₀,
          ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ)) := by
  have hden : lam + (q.μ₁ : ℂ) ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hμ₁
  have hρ : q.ρ = 0 := hnw
  have hint : (∫ ω in (0 : ℝ)..q.ω₀,
        ((q.βh * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
          Complex.exp (-lam * (charAge q ω : ℂ))) =
      ∫ ω in (0 : ℝ)..q.ω₀,
        ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ)) :=
    intervalIntegral.integral_congr fun ω hω ↦ by
      rw [uIcc_of_le hq.ω₀_pos.le] at hω
      rw [survivalKernel_eq_hatPi₁_of_g_eq_one hg hω, charAge_eq_self_of_g_eq_one hg hω]
  have hchar : endemicCharFn q lam =
      ((endemicS q : ℂ) * ∫ ω in (0 : ℝ)..q.ω₀,
        ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ))) -
      (endemicDirectForce q : ℂ) / (lam + (q.μ₁ : ℂ)) := by
    rw [endemicCharFn_def, hint, hρ, hβe]
    simp only [zero_mul, Complex.ofReal_zero, zero_div, zero_sub, add_zero]
    ring
  rw [hchar, sub_eq_iff_eq_add, one_add_div hden]
  push_cast
  rw [add_assoc]
  exact eq_comm

private lemma ne_neg_ofReal_of_re_nonneg_of_pos {lam : ℂ} {c : ℝ}
    (hre : 0 ≤ lam.re) (hc : 0 < c) : lam ≠ -(c : ℂ) := by
  intro h0
  have hre0 : lam.re = -c := by rw [h0, Complex.neg_re, Complex.ofReal_re]
  linarith

/-- Lower bound `1 < ‖(lam + (μ₁ + K)) / (lam + μ₁)‖` for `0 ≤ lam.re` whenever `0 < μ₁` and
`0 < K`. -/
theorem one_lt_norm_add_directForce_div {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hR : 1 < reproductionNumber q) (hβe : q.βe = 0) {lam : ℂ} (hre : 0 ≤ lam.re) :
    1 < ‖(lam + ((q.μ₁ + endemicDirectForce q : ℝ) : ℂ)) / (lam + (q.μ₁ : ℂ))‖ := by
  have hK : 0 < endemicDirectForce q := endemicDirectForce_pos hq hR hβe
  have hμ₁ : 0 < q.μ₁ := hq.μ₁_pos
  have hden_pos : 0 < ‖lam + (q.μ₁ : ℂ)‖ :=
    norm_pos_iff.mpr (add_eq_zero_iff_eq_neg.not.mpr
      (ne_neg_ofReal_of_re_nonneg_of_pos hre hμ₁))
  have hsq : ‖lam + (q.μ₁ : ℂ)‖ ^ 2 < ‖lam + ((q.μ₁ + endemicDirectForce q : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith
  rw [norm_div, one_lt_div hden_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Upper bound `‖S* ∫₀^{ω₀} βh P(ω) \hat{π}_1(ω) e^{-λω} dω‖ ≤ 1` for `0 ≤ lam.re` under
`q.IsAdmissible`, `1 < reproductionNumber q`, `q.βe = 0`, and `g ≡ 1`. -/
theorem norm_endemicS_mul_integral_hatPi₁_le_one {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hR : 1 < reproductionNumber q) (hβe : q.βe = 0) (hg : ∀ ω ∈ Icc 0 q.ω₀, q.g ω = 1)
    {lam : ℂ} (hre : 0 ≤ lam.re) :
    ‖(endemicS q : ℂ) * ∫ ω in (0 : ℝ)..q.ω₀,
      ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ))‖ ≤ 1 := by
  let f : ℝ → ℂ := fun ω ↦ ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ))
  let g₀ : ℝ → ℝ := fun ω ↦ q.βh * q.P ω * hatPi₁ q ω
  have hg₀_nn : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ g₀ ω := fun ω hω ↦
    mul_nonneg (mul_nonneg hq.βh_nonneg (hq.P_nonneg hω)) (Real.exp_pos _).le
  have hg₀_cont : ContinuousOn g₀ (Icc 0 q.ω₀) :=
    ((continuousOn_const.mul hq.P_cont).mul (continuousOn_survivalKernel hq)).congr fun ω hω ↦ by
      dsimp only [g₀, Pi.mul_apply]; rw [survivalKernel_eq_hatPi₁_of_g_eq_one hg hω]
  have hf_cont : ContinuousOn f (Icc 0 q.ω₀) :=
    (Complex.continuous_ofReal.comp_continuousOn hg₀_cont).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))
  have hnorm_le : ∀ ω ∈ Icc 0 q.ω₀, ‖f ω‖ ≤ g₀ ω := fun ω hω ↦ by
    dsimp only [f, g₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg₀_nn ω hω), Complex.norm_exp]
    have hre_le : (-lam * (ω : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [hω.1]
    exact mul_le_of_le_one_right (hg₀_nn ω hω) (Real.exp_le_one_iff.mpr hre_le)
  have hint_norm : ‖∫ ω in (0 : ℝ)..q.ω₀, f ω‖ ≤ ∫ ω in (0 : ℝ)..q.ω₀, g₀ ω := by
    calc ‖∫ ω in (0 : ℝ)..q.ω₀, f ω‖ ≤ ∫ ω in (0 : ℝ)..q.ω₀, ‖f ω‖ :=
          intervalIntegral.norm_integral_le_integral_norm hq.ω₀_pos.le
      _ ≤ ∫ ω in (0 : ℝ)..q.ω₀, g₀ ω := by
          refine intervalIntegral.integral_mono_on hq.ω₀_pos.le ?_ ?_ hnorm_le
          · rw [← uIcc_of_le hq.ω₀_pos.le] at hf_cont
            exact (continuous_norm.comp_continuousOn hf_cont).intervalIntegrable
          · rw [← uIcc_of_le hq.ω₀_pos.le] at hg₀_cont
            exact hg₀_cont.intervalIntegrable
  have hS_pos : 0 < endemicS q := endemicS_pos hq hR
  have hR_pos : 0 < reproductionNumber q := lt_trans zero_lt_one hR
  have hint_eq : (∫ ω in (0 : ℝ)..q.ω₀, g₀ ω) = endemicForceDenom q := by
    have hc : (∫ ω in (0 : ℝ)..q.ω₀, g₀ ω) =
        ∫ ω in (0 : ℝ)..q.ω₀, q.βh * (q.P ω * survivalKernel q ω) :=
      intervalIntegral.integral_congr fun ω hω ↦ by
        rw [uIcc_of_le hq.ω₀_pos.le] at hω
        dsimp only [g₀]
        rw [survivalKernel_eq_hatPi₁_of_g_eq_one hg hω]
        ring
    rw [hc, intervalIntegral.integral_const_mul, endemicForceDenom_def, hβe]
    simp only [zero_div, zero_mul, add_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
  calc endemicS q * ‖∫ ω in (0 : ℝ)..q.ω₀, f ω‖
      ≤ endemicS q * ∫ ω in (0 : ℝ)..q.ω₀, g₀ ω := mul_le_mul_of_nonneg_left hint_norm hS_pos.le
    _ = endemicS q * endemicForceDenom q := by rw [hint_eq]
    _ = 1 := by
        rw [endemicS_eq_inv_endemicForceDenom hR_pos]
        exact inv_mul_cancel₀ (endemicForceDenom_pos hq hR_pos).ne'

/-- Theorem 3 (`arXiv:2105.12675v1`, Section 3.4): under `q.IsAdmissible`,
`1 < reproductionNumber q`, permanent immunity (`q.IsNoWaning`), zero environmental transmission
(`q.βe = 0`), and unit immune-status growth (`g ≡ 1` on `[0, q.ω₀]`):
1. For every `lam : ℂ` with `0 ≤ lam.re`, the left-hand side of `\label{ex.1}` satisfies
   `1 < ‖(lam + (μ₁ + K)) / (lam + μ₁)‖` while the right-hand side has norm `≤ 1`;
2. `endemicCharFn q lam ≠ 1` for every `lam : ℂ` with `0 ≤ lam.re`;
3. Every nontrivial eigenmode of the linearized endemic system `\label{3.10}` satisfies
   `lam.re < 0`. -/
theorem endemic_spectral_stability_of_noWaning_direct {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR : 1 < reproductionNumber q) (hnw : q.IsNoWaning)
    (hβe : q.βe = 0) (hg : ∀ ω ∈ Icc 0 q.ω₀, q.g ω = 1) :
    (∀ lam : ℂ, 0 ≤ lam.re →
      1 < ‖(lam + ((q.μ₁ + endemicDirectForce q : ℝ) : ℂ)) / (lam + (q.μ₁ : ℂ))‖ ∧
      ‖(endemicS q : ℂ) * ∫ ω in (0 : ℝ)..q.ω₀,
        ((q.βh * q.P ω * hatPi₁ q ω : ℝ) : ℂ) * Complex.exp (-lam * (ω : ℂ))‖ ≤ 1 ∧
      endemicCharFn q lam ≠ 1) ∧
    (∀ lam xbar ybar zbar I1bar,
      IsEndemicEigenmode q lam xbar ybar zbar I1bar →
      (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨ ∃ ω ∈ Icc 0 q.ω₀, I1bar ω ≠ 0) →
      lam.re < 0) := by
  have hchar_ne : ∀ lam : ℂ, 0 ≤ lam.re → endemicCharFn q lam ≠ 1 := by
    intro lam hre hchar
    have heq := (endemicCharFn_eq_one_iff_reduced hq hnw hβe hg
      (ne_neg_ofReal_of_re_nonneg_of_pos hre hq.μ₁_pos)).mp hchar
    have hlt := one_lt_norm_add_directForce_div hq hR hβe hre
    have hle := norm_endemicS_mul_integral_hatPi₁_le_one hq hR hβe hg hre
    rw [heq] at hlt
    linarith
  refine ⟨fun lam hre ↦ ⟨one_lt_norm_add_directForce_div hq hR hβe hre,
    norm_endemicS_mul_integral_hatPi₁_le_one hq hR hβe hg hre, hchar_ne lam hre⟩, ?_⟩
  intro lam xbar ybar zbar I1bar heig hnt
  by_contra hlt
  have hge : 0 ≤ lam.re := not_lt.mp hlt
  exact hchar_ne lam hge ((exists_nontrivial_isEndemicEigenmode_iff hq
    (ne_neg_ofReal_of_re_nonneg_of_pos hge hq.μ₁_pos)
    (ne_neg_ofReal_of_re_nonneg_of_pos hge (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos))
    (ne_neg_ofReal_of_re_nonneg_of_pos hge hq.σ_pos)).mp ⟨xbar, ybar, zbar, I1bar, heig, hnt⟩)

/-! ## 4. Concrete Supercritical Direct-Transmission Stability Benchmark -/

/-- Direct-transmission specialization `{ choleraSupercritParams with βe := 0 }` of the
supercritical cholera parameter benchmark. -/
def choleraSupercritDirectParams : BetweenHostParams :=
  { choleraSupercritParams with βe := 0 }

/-- Defining equality for `Cholera.choleraSupercritDirectParams`. -/
theorem choleraSupercritDirectParams_def :
    choleraSupercritDirectParams = { choleraSupercritParams with βe := 0 } := rfl

/-- `Cholera.choleraSupercritDirectParams` is admissible. -/
theorem choleraSupercritDirectParams_isAdmissible :
    choleraSupercritDirectParams.IsAdmissible := by
  rw [BetweenHostParams.isAdmissible_iff, choleraSupercritDirectParams_def,
    choleraSupercritParams_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ zero_le_one⟩

/-- `Cholera.choleraSupercritDirectParams` satisfies permanent immunity (`ρ = 0`). -/
theorem choleraSupercritDirectParams_isNoWaning :
    choleraSupercritDirectParams.IsNoWaning := rfl

/-- The direct-transmission supercritical benchmark satisfies `1 < reproductionNumber`. -/
theorem one_lt_reproductionNumber_choleraSupercritDirectParams :
    1 < reproductionNumber choleraSupercritDirectParams := by
  have hker : ∀ ω : ℝ, survivalKernel choleraSupercritDirectParams ω = Real.exp (-ω) := fun ω ↦ by
    rw [survivalKernel_def]; simp [choleraSupercritDirectParams_def, choleraSupercritParams_def]
  have hint_exp : (∫ ω in (0 : ℝ)..1, Real.exp (-ω)) = 1 - Real.exp (-1) := by
    have hprim : ∀ ω ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-ω)) ω :=
      fun ω _ ↦ ((hasDerivAt_neg ω).exp.neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num; ring
  have hR_val : reproductionNumber choleraSupercritDirectParams = 8 * (1 - Real.exp (-1)) := by
    rw [reproductionNumber_def]
    have hmul : choleraSupercritDirectParams.r * choleraSupercritDirectParams.βh /
        choleraSupercritDirectParams.μ₁ = 8 := by
      norm_num [choleraSupercritDirectParams_def, choleraSupercritParams_def]
    have hmul2 : choleraSupercritDirectParams.r * choleraSupercritDirectParams.βe /
        (choleraSupercritDirectParams.μ₁ * choleraSupercritDirectParams.σ) = 0 := by
      norm_num [choleraSupercritDirectParams_def, choleraSupercritParams_def]
    change (choleraSupercritDirectParams.r * choleraSupercritDirectParams.βh /
        choleraSupercritDirectParams.μ₁) * (∫ ω in (0 : ℝ)..1, 1 * survivalKernel _ ω) +
      (choleraSupercritDirectParams.r * choleraSupercritDirectParams.βe /
        (choleraSupercritDirectParams.μ₁ * choleraSupercritDirectParams.σ)) *
        (∫ ω in (0 : ℝ)..1, 1 * 1 * survivalKernel _ ω) = _
    simp_rw [hker, one_mul, hmul, hmul2, hint_exp]; ring
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero; linarith
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  rw [hR_val]; linarith

/-- Concrete endemic spectral stability benchmark on `{ choleraSupercritParams with βe := 0 }`:
verifies `1 < reproductionNumber`, `0 < endemicDirectForce`, `endemicCharFn q lam ≠ 1` for
`0 ≤ lam.re`, and `lam.re < 0` for every nontrivial eigenmode of `\label{3.10}`. -/
theorem choleraSupercritDirectParams_endemic_stability_benchmark :
    1 < reproductionNumber { choleraSupercritParams with βe := 0 } ∧
      0 < endemicDirectForce { choleraSupercritParams with βe := 0 } ∧
      (∀ lam : ℂ, 0 ≤ lam.re →
        endemicCharFn { choleraSupercritParams with βe := 0 } lam ≠ 1) ∧
      (∀ lam xbar ybar zbar I1bar,
        IsEndemicEigenmode { choleraSupercritParams with βe := 0 } lam xbar ybar zbar I1bar →
        (xbar ≠ 0 ∨ ybar ≠ 0 ∨ zbar ≠ 0 ∨
          ∃ ω ∈ Icc 0 ({ choleraSupercritParams with βe := 0 } : BetweenHostParams).ω₀,
            I1bar ω ≠ 0) →
        lam.re < 0) := by
  have hadm := choleraSupercritDirectParams_isAdmissible
  have hR := one_lt_reproductionNumber_choleraSupercritDirectParams
  have hstab := endemic_spectral_stability_of_noWaning_direct hadm hR
    choleraSupercritDirectParams_isNoWaning rfl (fun _ _ ↦ rfl)
  exact ⟨hR, endemicDirectForce_pos hadm hR rfl, fun lam hre ↦ (hstab.1 lam hre).2.2, hstab.2⟩

end

end Papers.arxiv_2105_12675.Cholera

end
