module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric W. Hester, Geoffrey M. Vasil, Martin
   Wechselberger, "On the stability of isothermal shocks in black hole accretion disks",
   arXiv:2112.01665 (v1), https://arxiv.org/abs/2112.01665, DOI:
   https://doi.org/10.1093/mnras/stac731. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01665.Equations
public import Papers.arxiv_2112_01665.SonicRegimes
public import Papers.arxiv_2112_01665.SteadyInner
public import Papers.arxiv_2112_01665.FirstOrderInner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Linear Stability of Isothermal Shocks (`arXiv:2112.01665v1`)

This module formalizes Section 3.2.3, Section 4, and Appendix C of Hester, Vasil, and
Wechselberger (`arXiv:2112.01665v1`)
under standard Lean axioms:

1. **Zeroth-order inner shock perturbation equations and translation mode**
   (`black-hole-paper.tex` Section 3.2.3, Eqs. (619)–(621); Appendix C, Eqs. (1048)–(1058),
   (1091)–(1096)): proof that the shock-translation mode $\tilde u_0(t, x) = e^{\lambda_0 t}
   u_0'(x)$, $\tilde\delta_0(t, x) = -e^{\lambda_0 t} u_0'(x) / u_0(x)$, $\tilde\ell_0(t, x) = 0$
   satisfies all three leading-order inner perturbation equations identically.
2. **First-order inner shock perturbation system and Sturm–Liouville reduction**
   (Appendix C, Eqs. (1064)–(1082), (1101)–(1140)): exact elimination of $\tilde\delta_1'$
   between the first-order inner continuity and radial momentum equations to obtain
   $L[\tilde u_1 + \lambda_0] = (u_0' / (2 u_0^2))(\cosh a (1 - u_0^2) u_1 + (3 u_0^2 - 1) u_1')$
   and its self-adjoint form $L^\dag[\tilde u_1 + \lambda_0]$, together with the corrected
   first-order inner angular momentum perturbation equation (Eq. (1082)).
3. **Exact integration-by-parts solvability theorem and asymptotic growth rate $\lambda_0$**
   (Eqs. (626), (698), (1145)–(1156)): exact pointwise antiderivative identities and FTC
   solvability proof yielding $\lambda_0 = -g(r_s) \mathrm{sech} a =
   -(1/r_s - 2/(r_s - r_h)^2 + \ell^2/r_s^3) / (u_0^+(r_s) + u_0^-(r_s))$ (fixing the sign error
   in Eqs. (626), (698), and (1156)).
4. **Inner-unstable / outer-stable dichotomy, boundary limits, and corrected Nakayama bounds**
   (Section 3.2.3, L628–L632; Section 4, Eqs. (687)–(690)): proof that $\lambda_0 > 0$ for all
   inner shocks $r_s \in (r_1, r_c)$, $\lambda_0 < 0$ for all outer shocks $r_s \in (r_c, r_2)$,
   $\lambda_0 \to 0$ at sonic and centre boundaries, and strict corrected Nakayama bounds.
5. **Genuine-carrier counterexamples for all compiled source discrepancies** (for
   `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2112_01665.shock_translation_mode_satisfies_zeroth_inner`: verification of
  Eqs. (1048)–(1058) for the translation mode (Eqs. (619)–(621), (1091)–(1095)).
* `Papers.arxiv_2112_01665.inner_first_order_elimination_eq`,
  `Papers.arxiv_2112_01665.innerAdjointOp_shift_eq_of_first_order_system`: reduction to
  $L[\tilde u_1 + \lambda_0]$ and $L^\dag[\tilde u_1 + \lambda_0]$ (Eqs. (1123)–(1140)).
* `Papers.arxiv_2112_01665.shockGrowthRate`, `Papers.arxiv_2112_01665.shockGrowthRate_eq_div`,
  `Papers.arxiv_2112_01665.shockGrowthRate_unique_of_solvability`: solvability derivation of
  $\lambda_0 = -g(r_s) \mathrm{sech} a$.
* `Papers.arxiv_2112_01665.shockGrowthRate_signs_on_three_sonic_regime`,
  `Papers.arxiv_2112_01665.nakayama_shockGrowthRate_bounds_inner`,
  `Papers.arxiv_2112_01665.nakayama_shockGrowthRate_bounds_outer`: stability dichotomy and
  corrected Nakayama bounds.

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  Section 3.2.3 (L615–L643), Section 4 (L680–L701),
  `\label{sec:stability-asymptotics}` Appendix C (L1037–L1158).

## Formalization Notes

- In L626, L698, and L1156, $\lambda_0 = -g(r_s) \mathrm{sech} a$ is equated to
  $(1/r_s - 2/(r_s - r_h)^2 + \ell^2/r_s^3) / (u_0^+(r_s) + u_0^-(r_s))$ without the overall
  minus sign needed to cancel $u_0^+(r_s) + u_0^-(r_s) = -2\cosh a < 0$.
- In L687–L689, the Nakayama bounds use negative denominators $u_0^-(r_s) + u_0^+(r_s) < 0$ and
  $u_0^-(r_s) - 1 < 0$, reversing the inequalities relative to $\lambda_0$.
- In L1082, the first-order inner angular momentum perturbation equation writes $2\ell / r_h$
  instead of $2\ell / r_s$ and $(u_0 - u_0'/u_0)' \ell_1'$ instead of $(u_0 + u_0'/u_0)' \ell_1'$.
-/

public section

namespace Papers.arxiv_2112_01665

open Real Filter MeasureTheory

/-! ### Private Helpers -/

private lemma cosh_ne_zero (x : ℝ) : Real.cosh x ≠ 0 :=
  (Real.cosh_pos x).ne'

private lemma shockProfileU0_ne_zero (a x₀ x : ℝ) : shockProfileU0 a x₀ x ≠ 0 :=
  (shockProfileU0_neg a x₀ x).ne

private lemma shockProfileU0Deriv_ne_zero {a : ℝ} (ha : a ≠ 0) (x₀ x : ℝ) :
    shockProfileU0Deriv a x₀ x ≠ 0 := by
  have hs : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  rw [shockProfileU0Deriv_def]
  exact div_ne_zero (neg_ne_zero.mpr (half_pos (sq_pos_of_ne_zero hs)).ne')
    (pow_ne_zero 2 (cosh_ne_zero _))

private lemma hasDerivAt_shockProfileU0SecondDeriv (a x₀ x : ℝ) :
    HasDerivAt (shockProfileU0SecondDeriv a x₀)
      (shockProfileU0Deriv a x₀ x ^ 2 +
        (shockProfileU0 a x₀ x + Real.cosh a) * shockProfileU0SecondDeriv a x₀ x) x := by
  have hd : HasDerivAt (fun ξ : ℝ ↦ (shockProfileU0 a x₀ ξ + Real.cosh a) *
      shockProfileU0Deriv a x₀ ξ)
      (shockProfileU0Deriv a x₀ x * shockProfileU0Deriv a x₀ x +
        (shockProfileU0 a x₀ x + Real.cosh a) * shockProfileU0SecondDeriv a x₀ x) x := by
    have h1 := ((hasDerivAt_shockProfileU0 a x₀ x).congr_deriv
      (shockProfileU0Deriv_def a x₀ x).symm).add_const (Real.cosh a)
    exact h1.mul (hasDerivAt_shockProfileU0Deriv a x₀ x)
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  exact shockProfileU0_second_deriv_eq a x₀ ξ

private lemma tendsto_linear_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
  tendsto_id.const_mul_atTop hc

private lemma tendsto_linear_zero_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) atBot atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ -(c * x)) atBot atTop := by
    have h2 : Tendsto (fun x : ℝ ↦ c * (-x)) atBot atTop :=
      tendsto_neg_atBot_atTop.const_mul_atTop hc
    exact h2.congr fun x ↦ by ring
  exact (tendsto_neg_atTop_atBot.comp h1).congr fun x ↦ neg_neg _

private lemma tendsto_inv_cosh_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 1 / Real.cosh (c * x) ^ 2) atTop (nhds 0) := by
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh (c * x)) atTop atTop :=
    Real.tendsto_cosh_atTop.comp (tendsto_linear_zero_atTop hc)
  have hsq : Tendsto (fun x : ℝ ↦ Real.cosh (c * x) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcosh
  exact tendsto_const_nhds.div_atTop hsq

private lemma tendsto_inv_cosh_sq_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 1 / Real.cosh (c * x) ^ 2) atBot (nhds 0) := by
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh (c * x)) atBot atTop :=
    Real.tendsto_cosh_atBot.comp (tendsto_linear_zero_atBot hc)
  have hsq : Tendsto (fun x : ℝ ↦ Real.cosh (c * x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcosh
  exact tendsto_const_nhds.div_atTop hsq

private lemma tendsto_shockProfileU0Deriv_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (shockProfileU0Deriv a 0) atTop (nhds 0) := by
  have hc : 0 < |Real.sinh a| / 2 := half_pos (abs_pos.mpr (Real.sinh_ne_zero.mpr ha))
  have hlim : Tendsto (fun x : ℝ ↦ -(Real.sinh a ^ 2 / 2) *
      (1 / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_inv_cosh_sq_atTop hc).const_mul (-(Real.sinh a ^ 2 / 2))
  refine hlim.congr fun x ↦ ?_
  rw [shockProfileU0Deriv_def, sub_zero]
  have hsq : Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 =
      Real.cosh ((Real.sinh a / 2) * x) ^ 2 := by
    rcases le_or_gt 0 (Real.sinh a) with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg hs, show -Real.sinh a / 2 * x = -((Real.sinh a / 2) * x) by ring,
        Real.cosh_neg]
  rw [hsq, div_eq_mul_inv, one_div]
  ring

private lemma tendsto_shockProfileU0Deriv_atBot {a : ℝ} (ha : a ≠ 0) :
    Tendsto (shockProfileU0Deriv a 0) atBot (nhds 0) := by
  have hc : 0 < |Real.sinh a| / 2 := half_pos (abs_pos.mpr (Real.sinh_ne_zero.mpr ha))
  have hlim : Tendsto (fun x : ℝ ↦ -(Real.sinh a ^ 2 / 2) *
      (1 / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2)) atBot (nhds 0) := by
    simpa only [mul_zero] using (tendsto_inv_cosh_sq_atBot hc).const_mul (-(Real.sinh a ^ 2 / 2))
  refine hlim.congr fun x ↦ ?_
  rw [shockProfileU0Deriv_def, sub_zero]
  have hsq : Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 =
      Real.cosh ((Real.sinh a / 2) * x) ^ 2 := by
    rcases le_or_gt 0 (Real.sinh a) with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg hs, show -Real.sinh a / 2 * x = -((Real.sinh a / 2) * x) by ring,
        Real.cosh_neg]
  rw [hsq, div_eq_mul_inv, one_div]
  ring

private lemma tendsto_abs_add_one_div_cosh_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (|x| + 1) / Real.cosh (c * x) ^ 2) atTop (nhds 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ (8 / c ^ 2) * x⁻¹) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (8 / c ^ 2) * x⁻¹) atTop (nhds ((8 / c ^ 2) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simpa only [mul_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards with x
    exact div_nonneg (by positivity) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hcx_nonneg : 0 ≤ c * x := mul_nonneg hc.le hx_pos.le
    have hexp1 : c * x + 1 ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
    have hexp2 : (c * x) ^ 2 ≤ Real.exp (c * x) ^ 2 := by nlinarith
    have hcosh_ge : Real.exp (c * x) / 2 ≤ Real.cosh (c * x) := by
      rw [Real.cosh_eq]
      have : 0 < Real.exp (-(c * x)) := Real.exp_pos _
      linarith
    have hcosh_sq : c ^ 2 * x ^ 2 / 4 ≤ Real.cosh (c * x) ^ 2 := by
      have hsq : (Real.exp (c * x) / 2) ^ 2 ≤ Real.cosh (c * x) ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < c ^ 2 * x ^ 2 / 4 := by positivity
    rw [abs_of_pos hx_pos, div_le_iff₀ (lt_of_lt_of_le hden_pos hcosh_sq)]
    have h1 : x + 1 ≤ 2 * x := by linarith
    have h2 : (8 / c ^ 2) * x⁻¹ * (c ^ 2 * x ^ 2 / 4) = 2 * x := by
      have hc0 : c ≠ 0 := hc.ne'
      have hx0 : x ≠ 0 := hx_pos.ne'
      field_simp [hc0, hx0]
      ring
    nlinarith

/-! ### 1. Zeroth-Order Inner Shock Perturbation Equations & Translation Mode
(Eqs. (619)–(621), (1048)–(1058), (1091)–(1096)) -/

/-- Zeroth-order inner continuity perturbation residual (Eqs. (1048)–(1050)):
`u₀ ∂_x δ̃₀ - ũ₀ u₀' / u₀ + ∂_x ũ₀`. -/
noncomputable def innerZerothMassResidual (u0 du0 tu0 dtu0 dtδ0 : ℝ) : ℝ :=
  u0 * dtδ0 - tu0 * du0 / u0 + dtu0

theorem innerZerothMassResidual_def (u0 du0 tu0 dtu0 dtδ0 : ℝ) :
    innerZerothMassResidual u0 du0 tu0 dtu0 dtδ0 =
      u0 * dtδ0 - tu0 * du0 / u0 + dtu0 := by rfl

@[simp]
theorem innerZerothMassResidual_apply (u0 du0 tu0 dtu0 dtδ0 : ℝ) :
    innerZerothMassResidual u0 du0 tu0 dtu0 dtδ0 =
      u0 * dtδ0 - tu0 * du0 / u0 + dtu0 := by rfl

/-- Zeroth-order inner radial momentum perturbation residual (Eqs. (1051)–(1056)):
`u₀ ∂_x ũ₀ + u₀' ũ₀ + ∂_x δ̃₀ + 2 u₀' ∂_x ũ₀ / u₀ - 2 u₀' ∂_x δ̃₀ - 2 ∂_x^2 ũ₀`. -/
noncomputable def innerZerothRadMomResidual (u0 du0 tu0 dtu0 ddtu0 dtδ0 : ℝ) : ℝ :=
  u0 * dtu0 + du0 * tu0 + dtδ0 + 2 * du0 * dtu0 / u0 - 2 * du0 * dtδ0 - 2 * ddtu0

theorem innerZerothRadMomResidual_def (u0 du0 tu0 dtu0 ddtu0 dtδ0 : ℝ) :
    innerZerothRadMomResidual u0 du0 tu0 dtu0 ddtu0 dtδ0 =
      u0 * dtu0 + du0 * tu0 + dtδ0 + 2 * du0 * dtu0 / u0 - 2 * du0 * dtδ0 - 2 * ddtu0 := by rfl

@[simp]
theorem innerZerothRadMomResidual_apply (u0 du0 tu0 dtu0 ddtu0 dtδ0 : ℝ) :
    innerZerothRadMomResidual u0 du0 tu0 dtu0 ddtu0 dtδ0 =
      u0 * dtu0 + du0 * tu0 + dtδ0 + 2 * du0 * dtu0 / u0 - 2 * du0 * dtδ0 - 2 * ddtu0 := by rfl

/-- Zeroth-order inner angular momentum perturbation residual (Eqs. (1057)–(1058)):
`(u₀ + u₀'/u₀) ∂_x ℓ̃₀ - ∂_x^2 ℓ̃₀`. -/
noncomputable def innerZerothAngMomResidual (u0 du0 dtℓ0 ddtℓ0 : ℝ) : ℝ :=
  (u0 + du0 / u0) * dtℓ0 - ddtℓ0

theorem innerZerothAngMomResidual_def (u0 du0 dtℓ0 ddtℓ0 : ℝ) :
    innerZerothAngMomResidual u0 du0 dtℓ0 ddtℓ0 = (u0 + du0 / u0) * dtℓ0 - ddtℓ0 := by rfl

@[simp]
theorem innerZerothAngMomResidual_apply (u0 du0 dtℓ0 ddtℓ0 : ℝ) :
    innerZerothAngMomResidual u0 du0 dtℓ0 ddtℓ0 = (u0 + du0 / u0) * dtℓ0 - ddtℓ0 := by rfl

/-- Zeroth-order shock-translation radial velocity perturbation
`ũ₀(t, x) = exp(λ₀ t) u₀'(x)` (Eqs. (619), (1091)). -/
noncomputable def shockTransVelPert (a x₀ lambda0 t x : ℝ) : ℝ :=
  Real.exp (lambda0 * t) * shockProfileU0Deriv a x₀ x

theorem shockTransVelPert_def (a x₀ lambda0 t x : ℝ) :
    shockTransVelPert a x₀ lambda0 t x =
      Real.exp (lambda0 * t) * shockProfileU0Deriv a x₀ x := by rfl

@[simp]
theorem shockTransVelPert_apply (a x₀ lambda0 t x : ℝ) :
    shockTransVelPert a x₀ lambda0 t x =
      Real.exp (lambda0 * t) * shockProfileU0Deriv a x₀ x := by rfl

/-- Zeroth-order shock-translation logarithmic density perturbation
`δ̃₀(t, x) = exp(λ₀ t) δ₀'(x) = -exp(λ₀ t) u₀'(x) / u₀(x)` (Eqs. (620), (1092)). -/
noncomputable def shockTransLogDensPert (a x₀ lambda0 t x : ℝ) : ℝ :=
  -Real.exp (lambda0 * t) * (shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x)

theorem shockTransLogDensPert_def (a x₀ lambda0 t x : ℝ) :
    shockTransLogDensPert a x₀ lambda0 t x =
      -Real.exp (lambda0 * t) * (shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x) := by rfl

@[simp]
theorem shockTransLogDensPert_apply (a x₀ lambda0 t x : ℝ) :
    shockTransLogDensPert a x₀ lambda0 t x =
      -Real.exp (lambda0 * t) * (shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x) := by rfl

/-- Zeroth-order shock-translation angular momentum perturbation `ℓ̃₀(t, x) = 0`
(Eqs. (621), (1093)). -/
def shockTransAngMomPert (_a _x₀ _lambda0 _t _x : ℝ) : ℝ :=
  0

theorem shockTransAngMomPert_def (a x₀ lambda0 t x : ℝ) :
    shockTransAngMomPert a x₀ lambda0 t x = 0 := by rfl

@[simp]
theorem shockTransAngMomPert_apply (a x₀ lambda0 t x : ℝ) :
    shockTransAngMomPert a x₀ lambda0 t x = 0 := by rfl

/-- Time derivatives of the shock-translation mode: `∂_t ũ₀ = λ₀ ũ₀` and `∂_t δ̃₀ = λ₀ δ̃₀`. -/
theorem hasDerivAt_shockTransMode_t (a x₀ lambda0 t x : ℝ) :
    HasDerivAt (fun τ ↦ shockTransVelPert a x₀ lambda0 τ x)
      (lambda0 * shockTransVelPert a x₀ lambda0 t x) t ∧
    HasDerivAt (fun τ ↦ shockTransLogDensPert a x₀ lambda0 τ x)
      (lambda0 * shockTransLogDensPert a x₀ lambda0 t x) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (lambda0 * τ))
      (lambda0 * Real.exp (lambda0 * t)) t := by
    have hl : HasDerivAt (fun τ : ℝ ↦ lambda0 * τ) lambda0 t := by
      simpa using (hasDerivAt_id t).const_mul lambda0
    exact ((Real.hasDerivAt_exp (lambda0 * t)).comp t hl).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · exact (hexp.mul_const (shockProfileU0Deriv a x₀ x)).congr_deriv (by
      rw [shockTransVelPert_def]; ring)
  · have hmul := (hexp.neg).mul_const (shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x)
    have h1 : HasDerivAt (fun τ ↦ shockTransLogDensPert a x₀ lambda0 τ x)
        (-(lambda0 * Real.exp (lambda0 * t)) *
          (shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x)) t :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [Pi.neg_apply]; rw [shockTransLogDensPert_def])
    exact h1.congr_deriv (by rw [shockTransLogDensPert_def]; ring)

/-- The shock-translation mode `(ũ₀, δ̃₀, ℓ̃₀)` (Eqs. (619)–(621), (1091)–(1095)) satisfies all
three zeroth-order inner perturbation equations (Eqs. (1048)–(1058)) identically for all
`(a, x₀, λ₀, t, x) ∈ ℝ^5`. -/
theorem shock_translation_mode_satisfies_zeroth_inner (a x₀ lambda0 t x : ℝ) :
    let u0 := shockProfileU0 a x₀ x
    let du0 := shockProfileU0Deriv a x₀ x
    let ddu0 := shockProfileU0SecondDeriv a x₀ x
    let dddU0 := du0 ^ 2 + (u0 + Real.cosh a) * ddu0
    let dtu0 := Real.exp (lambda0 * t) * ddu0
    let ddtu0 := Real.exp (lambda0 * t) * dddU0
    let dtδ0 := -Real.exp (lambda0 * t) * ((ddu0 * u0 - du0 ^ 2) / u0 ^ 2)
    HasDerivAt (fun ξ ↦ shockTransVelPert a x₀ lambda0 t ξ) dtu0 x ∧
      HasDerivAt (fun ξ ↦ Real.exp (lambda0 * t) * shockProfileU0SecondDeriv a x₀ ξ) ddtu0 x ∧
      HasDerivAt (fun ξ ↦ shockTransLogDensPert a x₀ lambda0 t ξ) dtδ0 x ∧
      innerZerothMassResidual u0 du0 (shockTransVelPert a x₀ lambda0 t x) dtu0 dtδ0 = 0 ∧
      innerZerothRadMomResidual u0 du0 (shockTransVelPert a x₀ lambda0 t x) dtu0 ddtu0 dtδ0 = 0 ∧
      innerZerothAngMomResidual u0 du0 0 0 = 0 := by
  intro u0 du0 ddu0 dddU0 dtu0 ddtu0 dtδ0
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a x₀ x
  have hdu0_d : HasDerivAt (shockProfileU0 a x₀) du0 x :=
    (hasDerivAt_shockProfileU0 a x₀ x).congr_deriv (shockProfileU0Deriv_def a x₀ x).symm
  have hd1 : HasDerivAt (fun ξ ↦ shockTransVelPert a x₀ lambda0 t ξ) dtu0 x :=
    (hasDerivAt_shockProfileU0Deriv a x₀ x).const_mul (Real.exp (lambda0 * t))
  have hd2 : HasDerivAt (fun ξ ↦ Real.exp (lambda0 * t) * shockProfileU0SecondDeriv a x₀ ξ)
      ddtu0 x :=
    (hasDerivAt_shockProfileU0SecondDeriv a x₀ x).const_mul (Real.exp (lambda0 * t))
  have hdδ : HasDerivAt (fun ξ ↦ shockTransLogDensPert a x₀ lambda0 t ξ) dtδ0 x := by
    have hq := (hasDerivAt_shockProfileU0Deriv a x₀ x).div hdu0_d hu0
    have hm := hq.const_mul (-Real.exp (lambda0 * t))
    have hm1 : HasDerivAt (fun ξ ↦ shockTransLogDensPert a x₀ lambda0 t ξ)
        (-Real.exp (lambda0 * t) *
          ((shockProfileU0SecondDeriv a x₀ x * shockProfileU0 a x₀ x -
              shockProfileU0Deriv a x₀ x * du0) /
            shockProfileU0 a x₀ x ^ 2)) x :=
      hm.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by
        simp only [Pi.div_apply, div_eq_mul_inv]; rw [shockTransLogDensPert_def]; ring)
    exact hm1.congr_deriv (by dsimp only [dtδ0, u0, du0, ddu0]; ring)
  refine ⟨hd1, hd2, hdδ, ?_, ?_, ?_⟩
  · rw [innerZerothMassResidual_def, shockTransVelPert_def]
    dsimp only [dtu0, dtδ0, u0, du0, ddu0] at hu0 ⊢
    field_simp [hu0]
    ring
  · rw [innerZerothRadMomResidual_def, shockTransVelPert_def]
    have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
      have h := shockProfileU0_riccati a x₀ x
      dsimp only [u0, du0]; linarith
    have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a x₀ x
    dsimp only [dtu0, ddtu0, dtδ0, dddU0, u0, du0, ddu0] at hu0 hric hddu0 ⊢
    field_simp [hu0]
    rw [hddu0]
    linear_combination Real.exp (lambda0 * t) * shockProfileU0Deriv a x₀ x *
      (shockProfileU0 a x₀ x ^ 2 + Real.cosh a * shockProfileU0 a x₀ x -
        shockProfileU0Deriv a x₀ x) * hric
  · rw [innerZerothAngMomResidual_def]
    ring

/-! ### 2. First-Order Inner Shock Perturbation System & Sturm–Liouville Reduction
(Eqs. (1064)–(1082), (1101)–(1140)) -/

/-- First-order inner continuity perturbation residual after substituting the translation mode
(Eqs. (1101)–(1105)):
`u₀ δ̃₁' - (u₀'/u₀) ũ₁ + ũ₁' - (λ₀ (u₀'/u₀) + u₀ ((u₀'/u₀)(u₁/u₀))')`. -/
noncomputable def innerFirstMassResidual (a lambda0 tu1 dtu1 dtδ1 u1 du1 x : ℝ) : ℝ :=
  let u0 := shockProfileU0 a 0 x
  let du0 := shockProfileU0Deriv a 0 x
  let ddu0 := shockProfileU0SecondDeriv a 0 x
  u0 * dtδ1 - (du0 / u0) * tu1 + dtu1 -
    (lambda0 * (du0 / u0) + (ddu0 * u1 + du0 * du1) / u0 - 2 * du0 ^ 2 * u1 / u0 ^ 2)

theorem innerFirstMassResidual_def (a lambda0 tu1 dtu1 dtδ1 u1 du1 x : ℝ) :
    innerFirstMassResidual a lambda0 tu1 dtu1 dtδ1 u1 du1 x =
      let u0 := shockProfileU0 a 0 x
      let du0 := shockProfileU0Deriv a 0 x
      let ddu0 := shockProfileU0SecondDeriv a 0 x
      u0 * dtδ1 - (du0 / u0) * tu1 + dtu1 -
        (lambda0 * (du0 / u0) + (ddu0 * u1 + du0 * du1) / u0 - 2 * du0 ^ 2 * u1 / u0 ^ 2) := by
  rfl

/-- First-order inner radial momentum perturbation residual after substituting the translation mode
(Eqs. (1106)–(1116)):
`u₀ ũ₁' + ũ₁ u₀' + δ̃₁' + 2 (u₀' ũ₁' / u₀ - u₀' δ̃₁' - ũ₁'') -
 (-λ₀ u₀' - (u₀' u₁)' - 2 ((u₀'/u₀)' u₁' + (u₁/u₀)' u₀''))`. -/
noncomputable def innerFirstRadMomResidual (a lambda0 tu1 dtu1 ddtu1 dtδ1 u1 du1 x : ℝ) : ℝ :=
  let u0 := shockProfileU0 a 0 x
  let du0 := shockProfileU0Deriv a 0 x
  let ddu0 := shockProfileU0SecondDeriv a 0 x
  u0 * dtu1 + tu1 * du0 + dtδ1 + 2 * (du0 * dtu1 / u0 - du0 * dtδ1 - ddtu1) -
    (-lambda0 * du0 - (ddu0 * u1 + du0 * du1) -
      2 * (((ddu0 * u0 - du0 ^ 2) / u0 ^ 2) * du1 + ((du1 * u0 - u1 * du0) / u0 ^ 2) * ddu0))

theorem innerFirstRadMomResidual_def (a lambda0 tu1 dtu1 ddtu1 dtδ1 u1 du1 x : ℝ) :
    innerFirstRadMomResidual a lambda0 tu1 dtu1 ddtu1 dtδ1 u1 du1 x =
      let u0 := shockProfileU0 a 0 x
      let du0 := shockProfileU0Deriv a 0 x
      let ddu0 := shockProfileU0SecondDeriv a 0 x
      u0 * dtu1 + tu1 * du0 + dtδ1 + 2 * (du0 * dtu1 / u0 - du0 * dtδ1 - ddtu1) -
        (-lambda0 * du0 - (ddu0 * u1 + du0 * du1) -
          2 * (((ddu0 * u0 - du0 ^ 2) / u0 ^ 2) * du1 +
            ((du1 * u0 - u1 * du0) / u0 ^ 2) * ddu0)) := by
  rfl

/-- Exact algebraic specialization of Eqs. (1064)–(1080) to Eqs. (1101)–(1116) upon inserting
`ũ₀ = exp(λ₀ t) u₀'` and `δ̃₀ = -exp(λ₀ t) u₀' / u₀`. -/
theorem inner_first_order_rhs_from_general_system (a lambda0 t u1 du1 x : ℝ) :
    let u0 := shockProfileU0 a 0 x
    let du0 := shockProfileU0Deriv a 0 x
    let ddu0 := shockProfileU0SecondDeriv a 0 x
    let E := Real.exp (lambda0 * t)
    let tu0 := E * du0
    let dtu0 := E * ddu0
    let dtδ0 := -E * ((ddu0 * u0 - du0 ^ 2) / u0 ^ 2)
    let tδ0_t := lambda0 * (-E * (du0 / u0))
    let tu0_t := lambda0 * (E * du0);
    -(tδ0_t + u1 * dtδ0 - ((du1 * u0 - u1 * du0) / u0 ^ 2) * tu0) =
      E * (lambda0 * (du0 / u0) + (ddu0 * u1 + du0 * du1) / u0 - 2 * du0 ^ 2 * u1 / u0 ^ 2) ∧
    -(tu0_t + du1 * tu0 + u1 * dtu0 - 2 * du1 * dtδ0 +
        2 * ((du1 * u0 - u1 * du0) / u0 ^ 2) * dtu0) =
      E * (-lambda0 * du0 - (ddu0 * u1 + du0 * du1) -
        2 * (((ddu0 * u0 - du0 ^ 2) / u0 ^ 2) * du1 +
          ((du1 * u0 - u1 * du0) / u0 ^ 2) * ddu0)) := by
  intro u0 du0 ddu0 E tu0 dtu0 dtδ0 tδ0_t tu0_t
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  dsimp only [tu0, dtu0, dtδ0, tδ0_t, tu0_t]
  constructor
  · field_simp [hu0]; ring
  · field_simp [hu0]; ring

/-- Exact elimination of `δ̃₁'` between the first-order inner continuity equation (1101)–(1105)
and radial momentum equation (1106)–(1116), deriving Eq. (1123)–(1131) for `ũ₁ + λ₀`. -/
theorem inner_first_order_elimination_eq (a lambda0 tu1 dtu1 ddtu1 dtδ1 u1 du1 x : ℝ) :
    let u0 := shockProfileU0 a 0 x
    let du0 := shockProfileU0Deriv a 0 x
    (u0 * innerFirstRadMomResidual a lambda0 tu1 dtu1 ddtu1 dtδ1 u1 du1 x -
        (1 - 2 * du0) * innerFirstMassResidual a lambda0 tu1 dtu1 dtδ1 u1 du1 x) / (-2 * u0) =
      innerOp a (tu1 + lambda0) dtu1 ddtu1 x -
        (du0 / (2 * u0 ^ 2)) * (Real.cosh a * (1 - u0 ^ 2) * u1 + (3 * u0 ^ 2 - 1) * du1) := by
  intro u0 du0
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    dsimp only [u0, du0]; linarith
  have hddu0 : shockProfileU0SecondDeriv a 0 x = (u0 + Real.cosh a) * du0 :=
    shockProfileU0_second_deriv_eq a 0 x
  rw [innerFirstRadMomResidual_def, innerFirstMassResidual_def, innerOp_def]
  dsimp only [u0, du0] at hu0 hric hddu0 ⊢
  field_simp [hu0]
  rw [hddu0]
  linear_combination
    (shockProfileU0 a 0 x * (tu1 + lambda0) * shockProfileU0Deriv a 0 x +
      2 * shockProfileU0 a 0 x * shockProfileU0Deriv a 0 x * du1 -
      shockProfileU0Deriv a 0 x * u1 *
        (2 * shockProfileU0Deriv a 0 x - shockProfileU0 a 0 x ^ 2)) * hric

/-- Consequence of `inner_first_order_elimination_eq`: whenever `(ũ₁, δ̃₁)` satisfies both
first-order inner perturbation equations (1101)–(1116), `v = ũ₁ + λ₀` satisfies Eq. (1123)–(1131)
and the self-adjoint Sturm–Liouville equation (1136)–(1140). -/
theorem innerAdjointOp_shift_eq_of_first_order_system {a lambda0 x : ℝ} (ha : a ≠ 0)
    {tu1 tu1' tu1'' : ℝ → ℝ} {dtδ1 u1 du1 : ℝ}
    (htu1 : HasDerivAt tu1 (tu1' x) x)
    (htu1' : HasDerivAt tu1' (tu1'' x) x)
    (hMass1 : innerFirstMassResidual a lambda0 (tu1 x) (tu1' x) dtδ1 u1 du1 x = 0)
    (hRad1 : innerFirstRadMomResidual a lambda0 (tu1 x) (tu1' x) (tu1'' x) dtδ1 u1 du1 x = 0) :
    let v := fun ξ : ℝ ↦ tu1 ξ + lambda0
    let w' := (tu1'' x - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
      4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * tu1' x) /
      (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)
    innerOp a (v x) (tu1' x) (tu1'' x) x =
      (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 2)) *
        (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 +
          (3 * shockProfileU0 a 0 x ^ 2 - 1) * du1) ∧
    HasDerivAt (fun ξ ↦ tu1' ξ / (shockProfileU0Deriv a 0 ξ * shockProfileU0 a 0 ξ)) w' x ∧
    innerAdjointOp a w' (v x) x =
      (1 / (2 * shockProfileU0 a 0 x ^ 3)) *
        (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 +
          (3 * shockProfileU0 a 0 x ^ 2 - 1) * du1) := by
  intro v w'
  have helim := inner_first_order_elimination_eq a lambda0 (tu1 x) (tu1' x) (tu1'' x) dtδ1 u1 du1 x
  rw [hRad1, hMass1] at helim
  simp only [mul_zero, sub_self, zero_div] at helim
  have hop : innerOp a (v x) (tu1' x) (tu1'' x) x =
      (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 2)) *
        (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 +
          (3 * shockProfileU0 a 0 x ^ 2 - 1) * du1) := by
    dsimp only [v]; linarith
  have _ := htu1
  obtain ⟨hw_deriv, hadj⟩ := innerAdjointOp_eq_div (a := a) (x := x) ha htu1'
  refine ⟨hop, hw_deriv, ?_⟩
  rw [hadj, hop]
  have hu0 : shockProfileU0 a 0 x ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0 : shockProfileU0Deriv a 0 x ≠ 0 := shockProfileU0Deriv_ne_zero ha 0 x
  field_simp [hu0, hdu0]

/-- Corrected first-order inner angular momentum perturbation equation (Eq. (1082) with `2 ℓ / r_s`
and `(u₀ + u₀'/u₀)'`): substituting `ũ₀ = exp(λ₀ t) u₀'`, `δ̃₀ = -exp(λ₀ t) u₀'/u₀`, `ℓ̃₀ = 0`,
and `ℓ₀ = ℓ` into the linearized angular momentum equation at order `ε^0` yields
`(u₀ + u₀'/u₀) ℓ̃₁' - ℓ̃₁'' = (2 ℓ / r_s) (u₀'/u₀)' - (u₀ + u₀'/u₀)' ℓ₁'`. -/
theorem inner_first_order_angMom_perturbation_eq (ℓ rS a lambda0 t dtℓ1 ddtℓ1 dℓ1 x : ℝ) :
    let u0 := shockProfileU0 a 0 x
    let du0 := shockProfileU0Deriv a 0 x
    let ddu0 := shockProfileU0SecondDeriv a 0 x
    let E := Real.exp (lambda0 * t)
    let tu0 := E * du0
    let dtδ0 := -E * ((ddu0 * u0 - du0 ^ 2) / u0 ^ 2)
    let dδ0 := -du0 / u0
    let du0_ratio := (ddu0 * u0 - du0 ^ 2) / u0 ^ 2
    (tu0 * dℓ1 + E * u0 * dtℓ1 -
        E * (ddtℓ1 + dδ0 * dtℓ1 + dℓ1 * dtδ0 / E - (2 * ℓ * (dtδ0 / E)) / rS) = 0) ↔
      ((u0 + du0 / u0) * dtℓ1 - ddtℓ1 =
        (2 * ℓ / rS) * du0_ratio - (du0 + du0_ratio) * dℓ1) := by
  intro u0 du0 ddu0 E tu0 dtδ0 dδ0 du0_ratio
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hE : E ≠ 0 := Real.exp_ne_zero _
  dsimp only [tu0, dtδ0, dδ0, du0_ratio]
  field_simp [hu0, hE]
  constructor
  · intro h
    apply mul_left_cancel₀ hE
    linear_combination h
  · intro h
    linear_combination E * h

/-! ### 3. Exact Solvability Identity & Asymptotic Growth Rate `λ₀`
(Eqs. (626), (698), (1145)–(1156)) -/

/-- Asymptotic linear shock growth/decay rate `λ₀ = -g(r_s) sech a`
(Eqs. (626), (698), (1156)). -/
noncomputable def shockGrowthRate (rH ℓ rS a : ℝ) : ℝ :=
  -shockForceCoeff rH ℓ rS / Real.cosh a

theorem shockGrowthRate_def (rH ℓ rS a : ℝ) :
    shockGrowthRate rH ℓ rS a = -shockForceCoeff rH ℓ rS / Real.cosh a := by rfl

@[simp]
theorem shockGrowthRate_apply (rH ℓ rS a : ℝ) :
    shockGrowthRate rH ℓ rS a = -shockForceCoeff rH ℓ rS / Real.cosh a := by rfl

/-- Exact algebraic equivalence with the jump-velocity formula (fixing the missing minus sign in
Eqs. (626), (698), and (1156)):
`λ₀ = -(1/r_s - 2/(r_s - r_h)^2 + ℓ^2/r_s^3) / (u₀^+(r_s) + u₀^-(r_s))`
where `u₀^+(r_s) = -exp a` and `u₀^-(r_s) = -exp(-a)`. -/
theorem shockGrowthRate_eq_div (rH ℓ rS a : ℝ) :
    shockGrowthRate rH ℓ rS a =
      -(1 / rS - 2 / (rS - rH) ^ 2 + ℓ ^ 2 / rS ^ 3) / (-Real.exp a + -Real.exp (-a)) := by
  rw [shockGrowthRate_def, shockForceCoeff_def, Real.cosh_eq]
  have hca : -Real.exp a + -Real.exp (-a) ≠ 0 := by
    have h1 : 0 < Real.exp a := Real.exp_pos a
    have h2 : 0 < Real.exp (-a) := Real.exp_pos (-a)
    linarith
  field_simp [hca]
  ring

/-- Pointwise antiderivative identity for the solvability numerator (Eqs. (1145)–(1152)):
for any `C^2` function `v : ℝ → ℝ`,
`d/dx ((u₀'/u₀^2)(v' - cosh a * v)) = (u₀'/(2 u₀^3))(cosh a (1 - u₀^2) v + (3 u₀^2 - 1) v') +
 L[v] * (u₀'/u₀^2)`. -/
theorem hasDerivAt_solvability_antideriv (a x : ℝ) {v v' v'' : ℝ → ℝ}
    (hv : HasDerivAt v (v' x) x) (hv' : HasDerivAt v' (v'' x) x) :
    HasDerivAt
      (fun ξ ↦ (shockProfileU0Deriv a 0 ξ / shockProfileU0 a 0 ξ ^ 2) *
        (v' ξ - Real.cosh a * v ξ))
      ((shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
        (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * v x +
          (3 * shockProfileU0 a 0 x ^ 2 - 1) * v' x) +
        innerOp a (v x) (v' x) (v'' x) x *
          (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) x := by
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0_d : HasDerivAt (shockProfileU0 a 0) du0 x :=
    (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
  have hu0_sq : HasDerivAt (fun ξ ↦ shockProfileU0 a 0 ξ ^ 2) (2 * u0 * du0) x := by
    have h0 := hdu0_d.pow 2
    refine h0.congr_deriv ?_
    dsimp only [u0, du0]
    simp [pow_one]
  have hweight : HasDerivAt (fun ξ ↦ shockProfileU0Deriv a 0 ξ / shockProfileU0 a 0 ξ ^ 2)
      ((ddu0 * u0 ^ 2 - du0 * (2 * u0 * du0)) / (u0 ^ 2) ^ 2) x :=
    (hasDerivAt_shockProfileU0Deriv a 0 x).div hu0_sq (pow_ne_zero 2 hu0)
  have hcomb : HasDerivAt (fun ξ ↦ v' ξ - Real.cosh a * v ξ)
      (v'' x - Real.cosh a * v' x) x :=
    hv'.sub (hv.const_mul (Real.cosh a))
  refine (hweight.mul hcomb).congr_deriv ?_
  rw [innerOp_def]
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    dsimp only [u0, du0]; linarith
  have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
  dsimp only [u0, du0, ddu0] at hu0 hric hddu0 ⊢
  field_simp [hu0]
  rw [hddu0]
  linear_combination Real.cosh a * v x * du0 * hric

/-- Pointwise antiderivative identity for `L[w] / u₀ = u₀' L†[w]` (Eqs. (1145)–(1152)):
for any `C^2` function `w : ℝ → ℝ`,
`d/dx ((w' - cosh a * w) / u₀ - w) = L[w] / u₀`. -/
theorem hasDerivAt_adjoint_weighted_antideriv (a x : ℝ) {w w' w'' : ℝ → ℝ}
    (hw : HasDerivAt w (w' x) x) (hw' : HasDerivAt w' (w'' x) x) :
    HasDerivAt
      (fun ξ ↦ (w' ξ - Real.cosh a * w ξ) / shockProfileU0 a 0 ξ - w ξ)
      (innerOp a (w x) (w' x) (w'' x) x / shockProfileU0 a 0 x) x := by
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0_d : HasDerivAt (shockProfileU0 a 0) du0 x :=
    (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
  have hcomb : HasDerivAt (fun ξ ↦ w' ξ - Real.cosh a * w ξ)
      (w'' x - Real.cosh a * w' x) x :=
    hw'.sub (hw.const_mul (Real.cosh a))
  refine ((hcomb.div hdu0_d hu0).sub hw).congr_deriv ?_
  rw [innerOp_def]
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    dsimp only [u0, du0]; linarith
  dsimp only [u0, du0] at hu0 hric ⊢
  field_simp [hu0]
  linear_combination w' x * hric

/-- Exact integral of `u₀'(x) / u₀(x)^2` over `ℝ` (Eq. (1152) denominator, `a > 0`):
`∫_{-R}^R u₀'(x) / u₀(x)^2 dx → -2 sinh a` as `R → +∞`. -/
theorem tendsto_integral_du0_div_u0_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦
      ∫ x in (-R)..R, shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)
      atTop (nhds (-2 * Real.sinh a)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun ξ ↦ -(shockProfileU0 a 0 ξ)⁻¹)
      (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) x := by
    intro x
    have hu0 : shockProfileU0 a 0 x ≠ 0 := shockProfileU0_ne_zero a 0 x
    have hdu0 : HasDerivAt (shockProfileU0 a 0) (shockProfileU0Deriv a 0 x) x :=
      (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
    refine (hdu0.inv hu0).neg.congr_deriv ?_
    field_simp [hu0]
  have hcont : Continuous (fun x : ℝ ↦ shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) := by
    have hc1 : Continuous (shockProfileU0Deriv a 0) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_shockProfileU0Deriv a 0 x).continuousAt
    have hc2 : Continuous (shockProfileU0 a 0) := continuous_shockProfileU0 a 0
    exact hc1.div (hc2.pow 2) fun x ↦ pow_ne_zero 2 (shockProfileU0_ne_zero a 0 x)
  have hftc : ∀ R : ℝ,
      ∫ x in (-R)..R, shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2 =
        -(shockProfileU0 a 0 R)⁻¹ - -(shockProfileU0 a 0 (-R))⁻¹ := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hcont.intervalIntegrable _ _)
  have htop_inv : Tendsto (fun R : ℝ ↦ -(shockProfileU0 a 0 R)⁻¹) atTop
      (nhds (Real.exp (-a))) := by
    convert ((tendsto_shockProfileU0_atTop ha 0).inv₀
      (by linarith [Real.exp_pos a])).neg using 2
    rw [inv_neg, neg_neg, Real.exp_neg]
  have hbot_inv : Tendsto (fun R : ℝ ↦ -(shockProfileU0 a 0 (-R))⁻¹) atTop
      (nhds (Real.exp a)) := by
    have h1 : Tendsto (fun x : ℝ ↦ shockProfileU0 a 0 (-x)) atTop (nhds (-Real.exp (-a))) :=
      (tendsto_shockProfileU0_atBot ha 0).comp tendsto_neg_atTop_atBot
    convert (h1.inv₀ (by linarith [Real.exp_pos (-a)])).neg using 2
    rw [inv_neg, neg_neg, ← Real.exp_neg, neg_neg]
  have hsub := htop_inv.sub hbot_inv
  have heq : Real.exp (-a) - Real.exp a = -2 * Real.sinh a := by
    rw [Real.sinh_eq]; ring
  rw [← heq]
  exact hsub.congr fun R ↦ (hftc R).symm

/-- Vanishing of the integration-by-parts boundary term
`(u₀'(x) / u₀(x)^2)(u₁'(x) - cosh a * u₁(x)) → 0` as `x → ±∞` whenever `u₁(x) = O(|x| + 1)`
and `u₁'(x) = O(1)` (`a ≠ 0`). -/
theorem tendsto_solvability_boundary_of_linear_growth {a C1 C2 : ℝ} (ha : a ≠ 0)
    {u1 u1' : ℝ → ℝ} (hu1 : ∀ x : ℝ, |u1 x| ≤ C1 * (|x| + 1)) (hu1' : ∀ x : ℝ, |u1' x| ≤ C2) :
    Tendsto (fun x : ℝ ↦ (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) *
      (u1' x - Real.cosh a * u1 x)) atTop (nhds 0) ∧
    Tendsto (fun x : ℝ ↦ (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) *
      (u1' x - Real.cosh a * u1 x)) atBot (nhds 0) := by
  have hc : 0 < |Real.sinh a| / 2 := half_pos (abs_pos.mpr (Real.sinh_ne_zero.mpr ha))
  have hpos_a : 0 < |a| := abs_pos.mpr ha
  have hu0_lower : ∀ x : ℝ, Real.exp (-|a|) ≤ |shockProfileU0 a 0 x| := by
    intro x
    have hlt := shockProfileU0_lt_neg_exp_neg hpos_a 0 x
    rw [abs_of_neg (shockProfileU0_neg a 0 x)]
    rcases le_or_gt 0 a with ha_nn | ha_neg
    · rw [abs_of_nonneg ha_nn] at hlt ⊢; linarith
    · rw [abs_of_neg ha_neg, shockProfileU0_def, Real.cosh_neg, Real.sinh_neg,
        show -Real.sinh a / 2 * (x - 0) = -(Real.sinh a / 2 * (x - 0)) by ring,
        Real.tanh_neg] at hlt
      rw [abs_of_neg ha_neg, shockProfileU0_def]
      linarith
  set B := (Real.sinh a ^ 2 / 2) / Real.exp (-|a|) ^ 2 * (|C2| + Real.cosh a * |C1|)
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hbound : ∀ x : ℝ,
      |(shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) *
        (u1' x - Real.cosh a * u1 x)| ≤
      B * ((|x| + 1) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2) := by
    intro x
    have hu0_sq : Real.exp (-|a|) ^ 2 ≤ |shockProfileU0 a 0 x| ^ 2 := by
      have h1 := hu0_lower x
      nlinarith [Real.exp_pos (-|a|)]
    have hdu0_abs : |shockProfileU0Deriv a 0 x| =
        (Real.sinh a ^ 2 / 2) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 := by
      rw [shockProfileU0Deriv_def, sub_zero, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ Real.sinh a ^ 2 / 2),
        abs_of_nonneg (sq_nonneg _)]
      congr 1
      rcases le_or_gt 0 (Real.sinh a) with hs | hs
      · rw [abs_of_nonneg hs]
      · rw [abs_of_neg hs, show -Real.sinh a / 2 * x = -((Real.sinh a / 2) * x) by ring,
          Real.cosh_neg]
    have hlin_abs : |u1' x - Real.cosh a * u1 x| ≤ (|C2| + Real.cosh a * |C1|) * (|x| + 1) := by
      have h1 : |u1' x| ≤ |C2| * (|x| + 1) := by
        have hC2 : C2 ≤ |C2| := le_abs_self C2
        have hx1 : 1 ≤ |x| + 1 := by linarith [abs_nonneg x]
        nlinarith [hu1' x, abs_nonneg C2]
      have h2 : |Real.cosh a * u1 x| ≤ Real.cosh a * |C1| * (|x| + 1) := by
        rw [abs_mul, abs_of_pos (Real.cosh_pos a)]
        have hC1 : C1 * (|x| + 1) ≤ |C1| * (|x| + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
        have h1' : |u1 x| ≤ |C1| * (|x| + 1) := le_trans (hu1 x) hC1
        calc Real.cosh a * |u1 x| ≤ Real.cosh a * (|C1| * (|x| + 1)) :=
              mul_le_mul_of_nonneg_left h1' (Real.cosh_pos a).le
          _ = Real.cosh a * |C1| * (|x| + 1) := by ring
      calc |u1' x - Real.cosh a * u1 x|
          ≤ |u1' x| + |Real.cosh a * u1 x| := abs_sub _ _
        _ ≤ |C2| * (|x| + 1) + Real.cosh a * |C1| * (|x| + 1) := add_le_add h1 h2
        _ = (|C2| + Real.cosh a * |C1|) * (|x| + 1) := by ring
    rw [abs_mul, abs_div, abs_pow, hdu0_abs]
    have hden1 : 0 < Real.exp (-|a|) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    have hden2 : 0 < Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    have hquot : (Real.sinh a ^ 2 / 2) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 /
        |shockProfileU0 a 0 x| ^ 2 ≤
        (Real.sinh a ^ 2 / 2) / Real.exp (-|a|) ^ 2 /
          Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 := by
      have h1 : (Real.sinh a ^ 2 / 2) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 /
          |shockProfileU0 a 0 x| ^ 2 =
          (Real.sinh a ^ 2 / 2) / (|shockProfileU0 a 0 x| ^ 2 *
            Real.cosh ((|Real.sinh a| / 2) * x) ^ 2) := by ring
      have h2 : (Real.sinh a ^ 2 / 2) / Real.exp (-|a|) ^ 2 /
          Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 =
          (Real.sinh a ^ 2 / 2) / (Real.exp (-|a|) ^ 2 *
            Real.cosh ((|Real.sinh a| / 2) * x) ^ 2) := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sinh a ^ 2 / 2)
        (mul_pos hden1 hden2) (mul_le_mul_of_nonneg_right hu0_sq hden2.le)
    calc (Real.sinh a ^ 2 / 2) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2 /
          |shockProfileU0 a 0 x| ^ 2 * |u1' x - Real.cosh a * u1 x|
        ≤ ((Real.sinh a ^ 2 / 2) / Real.exp (-|a|) ^ 2 /
            Real.cosh ((|Real.sinh a| / 2) * x) ^ 2) *
          ((|C2| + Real.cosh a * |C1|) * (|x| + 1)) :=
          mul_le_mul hquot hlin_abs (abs_nonneg _) (by positivity)
      _ = B * ((|x| + 1) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2) := by
          dsimp only [B]; ring
  have htop_dom : Tendsto (fun x : ℝ ↦
      B * ((|x| + 1) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦
        B * ((|x| + 1) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2)) atTop (nhds (B * 0)) :=
      (tendsto_abs_add_one_div_cosh_sq_atTop hc).const_mul B
    simpa only [mul_zero] using h0
  have hbot_dom : Tendsto (fun x : ℝ ↦
      B * ((|x| + 1) / Real.cosh ((|Real.sinh a| / 2) * x) ^ 2)) atBot (nhds 0) := by
    have hcomp := htop_dom.comp tendsto_neg_atBot_atTop
    refine hcomp.congr fun x ↦ ?_
    simp only [Function.comp_apply, abs_neg, mul_neg, Real.cosh_neg]
  refine ⟨?_, ?_⟩
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_dom
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound))
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbot_dom
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound))

private lemma shockGrowthRate_unique_of_solvability_pos {rH ℓ rS a lambda0 C1 C2 : ℝ} (ha : 0 < a)
    {u1 u1' u1'' tu1 tu1' tu1'' : ℝ → ℝ}
    (hu1_d1 : ∀ x : ℝ, HasDerivAt u1 (u1' x) x)
    (hu1_d2 : ∀ x : ℝ, HasDerivAt u1' (u1'' x) x)
    (hu1_eq : ∀ x : ℝ, innerOp a (u1 x) (u1' x) (u1'' x) x = shockForceCoeff rH ℓ rS)
    (hu1_growth : ∀ x : ℝ, |u1 x| ≤ C1 * (|x| + 1))
    (hu1'_bound : ∀ x : ℝ, |u1' x| ≤ C2)
    (htu1_d1 : ∀ x : ℝ, HasDerivAt tu1 (tu1' x) x)
    (htu1_d2 : ∀ x : ℝ, HasDerivAt tu1' (tu1'' x) x)
    (htu1''_cont : Continuous tu1'')
    (htu1_adj : ∀ x : ℝ,
      let w' := (tu1'' x - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
        4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * tu1' x) /
        (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)
      innerAdjointOp a w' (tu1 x + lambda0) x =
        (1 / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x))
    (htu1_top : Tendsto tu1 atTop (nhds 0))
    (htu1_bot : Tendsto tu1 atBot (nhds 0))
    (htu1'_top : Tendsto tu1' atTop (nhds 0))
    (htu1'_bot : Tendsto tu1' atBot (nhds 0)) :
    lambda0 = shockGrowthRate rH ℓ rS a := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hu0_ne : ∀ x : ℝ, shockProfileU0 a 0 x ≠ 0 := fun x ↦ shockProfileU0_ne_zero a 0 x
  have hdu0_ne : ∀ x : ℝ, shockProfileU0Deriv a 0 x ≠ 0 :=
    fun x ↦ shockProfileU0Deriv_ne_zero ha_ne 0 x
  have hu0_cont : Continuous (shockProfileU0 a 0) := continuous_shockProfileU0 a 0
  have hdu0_cont : Continuous (shockProfileU0Deriv a 0) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_shockProfileU0Deriv a 0 x).continuousAt
  have hu1_cont : Continuous u1 :=
    continuous_iff_continuousAt.mpr fun x ↦ (hu1_d1 x).continuousAt
  have hu1'_cont : Continuous u1' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hu1_d2 x).continuousAt
  have htu1_cont : Continuous tu1 :=
    continuous_iff_continuousAt.mpr fun x ↦ (htu1_d1 x).continuousAt
  have htu1'_cont : Continuous tu1' :=
    continuous_iff_continuousAt.mpr fun x ↦ (htu1_d2 x).continuousAt
  let w := fun x : ℝ ↦ tu1 x + lambda0
  have hw_d1 : ∀ x : ℝ, HasDerivAt w (tu1' x) x := fun x ↦ (htu1_d1 x).add_const lambda0
  have hpt_eq : ∀ x : ℝ,
      innerOp a (w x) (tu1' x) (tu1'' x) x / shockProfileU0 a 0 x =
        (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) := by
    intro x
    obtain ⟨_, hadj⟩ := innerAdjointOp_eq_div (a := a) (v := w) (x := x) ha_ne (htu1_d2 x)
    have h1 := htu1_adj x
    dsimp only at h1
    dsimp only [w] at hadj
    rw [hadj] at h1
    have hmul := congr_arg (fun z : ℝ ↦ shockProfileU0Deriv a 0 x * z) h1
    dsimp only [w]
    have hu := hu0_ne x
    have hdu := hdu0_ne x
    field_simp [hu, hdu] at hmul ⊢
    linarith
  have hcont_lhs : Continuous (fun x : ℝ ↦
      innerOp a (w x) (tu1' x) (tu1'' x) x / shockProfileU0 a 0 x) := by
    have hop_cont : Continuous (fun x : ℝ ↦ innerOp a (w x) (tu1' x) (tu1'' x) x) := by
      simp only [innerOp_def, w]
      fun_prop (disch := intro x; exact hu0_ne x)
    exact hop_cont.div hu0_cont hu0_ne
  have hcont_rhs1 : Continuous (fun x : ℝ ↦
      (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
        (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
          (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x)) := by
    fun_prop (disch := intro x; exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (hu0_ne x)))
  have hcont_rhs2 : Continuous (fun x : ℝ ↦
      shockForceCoeff rH ℓ rS *
        (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) := by
    fun_prop (disch := intro x; exact pow_ne_zero 2 (hu0_ne x))
  let F_lhs := fun ξ : ℝ ↦ (tu1' ξ - Real.cosh a * w ξ) / shockProfileU0 a 0 ξ - w ξ
  let F_rhs := fun ξ : ℝ ↦ (shockProfileU0Deriv a 0 ξ / shockProfileU0 a 0 ξ ^ 2) *
    (u1' ξ - Real.cosh a * u1 ξ)
  have h_id_R : ∀ R : ℝ,
      F_lhs R - F_lhs (-R) =
        (F_rhs R - F_rhs (-R)) -
          shockForceCoeff rH ℓ rS *
            ∫ x in (-R)..R, shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2 := by
    intro R
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_adjoint_weighted_antideriv a x (hw_d1 x) (htu1_d2 x))
      (hcont_lhs.intervalIntegrable (-R) R)
    have hcont_2 : Continuous (fun x : ℝ ↦
        (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
        innerOp a (u1 x) (u1' x) (u1'' x) x *
          (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) := by
      have heq : (fun x : ℝ ↦
          (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
            (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
              (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
          innerOp a (u1 x) (u1' x) (u1'' x) x *
            (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) =
          fun x ↦
            (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
              (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
                (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
            shockForceCoeff rH ℓ rS *
              (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2) := by
        ext x; rw [hu1_eq x]
      rw [heq]
      exact hcont_rhs1.add hcont_rhs2
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_solvability_antideriv a x (hu1_d1 x) (hu1_d2 x))
      (hcont_2.intervalIntegrable (-R) R)
    have h2' : ∫ x in (-R)..R,
        ((shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
        shockForceCoeff rH ℓ rS *
          (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) =
        F_rhs R - F_rhs (-R) := by
      have hcongr_in : ∫ x in (-R)..R,
          ((shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
            (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
              (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
          shockForceCoeff rH ℓ rS *
            (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) =
          ∫ x in (-R)..R,
            ((shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
              (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
                (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) +
            innerOp a (u1 x) (u1' x) (u1'' x) x *
              (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hu1_eq x]
      rw [hcongr_in]
      exact h2
    have hcongr1 : ∫ x in (-R)..R,
        innerOp a (w x) (tu1' x) (tu1'' x) x / shockProfileU0 a 0 x =
        ∫ x in (-R)..R,
          (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
            (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
              (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x) :=
      intervalIntegral.integral_congr fun x _ ↦ hpt_eq x
    have h2'' : (∫ x in (-R)..R,
        (shockProfileU0Deriv a 0 x / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x)) +
        (∫ x in (-R)..R,
          shockForceCoeff rH ℓ rS *
            (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)) =
        F_rhs R - F_rhs (-R) := by
      rw [← intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable (-R) R)
        (hcont_rhs2.intervalIntegrable (-R) R)]
      exact h2'
    rw [intervalIntegral.integral_const_mul] at h2''
    dsimp only [F_lhs, F_rhs]
    linarith
  obtain ⟨hbnd_top, hbnd_bot⟩ :=
    tendsto_solvability_boundary_of_linear_growth (a := a) ha_ne hu1_growth hu1'_bound
  have hFrhs_lim : Tendsto (fun R : ℝ ↦ F_rhs R - F_rhs (-R)) atTop (nhds 0) := by
    have hbot' : Tendsto (fun R : ℝ ↦ F_rhs (-R)) atTop (nhds 0) :=
      hbnd_bot.comp tendsto_neg_atTop_atBot
    rw [show (0 : ℝ) = 0 - 0 by ring]
    exact hbnd_top.sub hbot'
  have hRHS_lim : Tendsto (fun R : ℝ ↦
      (F_rhs R - F_rhs (-R)) -
        shockForceCoeff rH ℓ rS *
          ∫ x in (-R)..R, shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x ^ 2)
      atTop (nhds (2 * shockForceCoeff rH ℓ rS * Real.sinh a)) := by
    rw [show 2 * shockForceCoeff rH ℓ rS * Real.sinh a =
      0 - shockForceCoeff rH ℓ rS * (-2 * Real.sinh a) by ring]
    exact hFrhs_lim.sub ((tendsto_integral_du0_div_u0_sq ha).const_mul (shockForceCoeff rH ℓ rS))
  have h_inv_top : Tendsto (fun R : ℝ ↦ (shockProfileU0 a 0 R)⁻¹) atTop
      (nhds (-Real.exp (-a))) := by
    convert (tendsto_shockProfileU0_atTop ha 0).inv₀ (by linarith [Real.exp_pos a]) using 2
    rw [inv_neg, Real.exp_neg]
  have h_inv_bot : Tendsto (fun R : ℝ ↦ (shockProfileU0 a 0 (-R))⁻¹) atTop
      (nhds (-Real.exp a)) := by
    have h1 : Tendsto (fun x : ℝ ↦ shockProfileU0 a 0 (-x)) atTop (nhds (-Real.exp (-a))) :=
      (tendsto_shockProfileU0_atBot ha 0).comp tendsto_neg_atTop_atBot
    convert h1.inv₀ (by linarith [Real.exp_pos (-a)]) using 2
    rw [inv_neg, ← Real.exp_neg, neg_neg]
  have hw_top : Tendsto w atTop (nhds lambda0) := by
    simpa [w] using htu1_top.add tendsto_const_nhds
  have hw_bot : Tendsto (fun R : ℝ ↦ w (-R)) atTop (nhds lambda0) := by
    simpa [w] using (htu1_bot.comp tendsto_neg_atTop_atBot).add tendsto_const_nhds
  have hFlhs_top : Tendsto F_lhs atTop (nhds (-lambda0 * Real.exp (-a) * Real.sinh a)) := by
    have hnum := htu1'_top.sub (hw_top.const_mul (Real.cosh a))
    have hdiv : Tendsto (fun R : ℝ ↦ (tu1' R - Real.cosh a * w R) / shockProfileU0 a 0 R)
        atTop (nhds ((0 - Real.cosh a * lambda0) * (-Real.exp (-a)))) := by
      simpa [div_eq_mul_inv] using hnum.mul h_inv_top
    have hexp : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -lambda0 * Real.exp (-a) * Real.sinh a =
      (0 - Real.cosh a * lambda0) * (-Real.exp (-a)) - lambda0 by
        rw [Real.cosh_eq, Real.sinh_eq]
        linear_combination -lambda0 * hexp]
    exact hdiv.sub hw_top
  have hFlhs_bot : Tendsto (fun R : ℝ ↦ F_lhs (-R)) atTop
      (nhds (lambda0 * Real.exp a * Real.sinh a)) := by
    have hnum := (htu1'_bot.comp tendsto_neg_atTop_atBot).sub (hw_bot.const_mul (Real.cosh a))
    have hdiv : Tendsto (fun R : ℝ ↦
        (tu1' (-R) - Real.cosh a * w (-R)) / shockProfileU0 a 0 (-R))
        atTop (nhds ((0 - Real.cosh a * lambda0) * (-Real.exp a))) := by
      simpa [div_eq_mul_inv] using hnum.mul h_inv_bot
    have hexp : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show lambda0 * Real.exp a * Real.sinh a =
      (0 - Real.cosh a * lambda0) * (-Real.exp a) - lambda0 by
        rw [Real.cosh_eq, Real.sinh_eq]
        linear_combination -lambda0 * hexp]
    exact hdiv.sub hw_bot
  have hLHS_lim : Tendsto (fun R : ℝ ↦ F_lhs R - F_lhs (-R)) atTop
      (nhds (-2 * lambda0 * Real.cosh a * Real.sinh a)) := by
    rw [show -2 * lambda0 * Real.cosh a * Real.sinh a =
      -lambda0 * Real.exp (-a) * Real.sinh a - lambda0 * Real.exp a * Real.sinh a by
        rw [Real.cosh_eq]; ring]
    exact hFlhs_top.sub hFlhs_bot
  have hlim_eq : -2 * lambda0 * Real.cosh a * Real.sinh a =
      2 * shockForceCoeff rH ℓ rS * Real.sinh a :=
    tendsto_nhds_unique (hLHS_lim.congr fun R ↦ h_id_R R) hRHS_lim
  have hsinh : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha_ne
  have hcosh : Real.cosh a ≠ 0 := cosh_ne_zero a
  have hlim_eq' : -2 * lambda0 * Real.cosh a = 2 * shockForceCoeff rH ℓ rS := by
    apply mul_right_cancel₀ hsinh
    linear_combination hlim_eq
  rw [shockGrowthRate_def]
  field_simp [hcosh]
  linarith [hlim_eq']

/-- Exact integration-by-parts solvability theorem (Eqs. (626), (698), (1145)–(1156)):
for `a ≠ 0`, suppose `u₁` is a `C^2` solution on `ℝ` to the inhomogeneous steady inner equation
`L[u₁] = g(r_s)` with `u₁(x) = O(|x| + 1)` and `u₁'(x) = O(1)`, and `ũ₁` is a `C^2` solution on `ℝ`
to the first-order inner stability problem `L†[ũ₁ + λ₀] = (1 / (2 u₀^3))(cosh a (1 - u₀^2) u₁ +
(3 u₀^2 - 1) u₁')` with `ũ₁(x) → 0` and `ũ₁'(x) → 0` as `x → ±∞`. Then `λ₀` is uniquely
determined by `λ₀ = shockGrowthRate rH ℓ rS a = -g(r_s) sech a`. -/
theorem shockGrowthRate_unique_of_solvability {rH ℓ rS a lambda0 C1 C2 : ℝ} (ha : a ≠ 0)
    {u1 u1' u1'' tu1 tu1' tu1'' : ℝ → ℝ}
    (hu1_d1 : ∀ x : ℝ, HasDerivAt u1 (u1' x) x)
    (hu1_d2 : ∀ x : ℝ, HasDerivAt u1' (u1'' x) x)
    (hu1_eq : ∀ x : ℝ, innerOp a (u1 x) (u1' x) (u1'' x) x = shockForceCoeff rH ℓ rS)
    (hu1_growth : ∀ x : ℝ, |u1 x| ≤ C1 * (|x| + 1))
    (hu1'_bound : ∀ x : ℝ, |u1' x| ≤ C2)
    (htu1_d1 : ∀ x : ℝ, HasDerivAt tu1 (tu1' x) x)
    (htu1_d2 : ∀ x : ℝ, HasDerivAt tu1' (tu1'' x) x)
    (htu1''_cont : Continuous tu1'')
    (htu1_adj : ∀ x : ℝ,
      let w' := (tu1'' x - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
        4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * tu1' x) /
        (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)
      innerAdjointOp a w' (tu1 x + lambda0) x =
        (1 / (2 * shockProfileU0 a 0 x ^ 3)) *
          (Real.cosh a * (1 - shockProfileU0 a 0 x ^ 2) * u1 x +
            (3 * shockProfileU0 a 0 x ^ 2 - 1) * u1' x))
    (htu1_top : Tendsto tu1 atTop (nhds 0))
    (htu1_bot : Tendsto tu1 atBot (nhds 0))
    (htu1'_top : Tendsto tu1' atTop (nhds 0))
    (htu1'_bot : Tendsto tu1' atBot (nhds 0)) :
    lambda0 = shockGrowthRate rH ℓ rS a := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hsym_u0 : ∀ y : ℝ, shockProfileU0 (-a) 0 y = shockProfileU0 a 0 y := by
      intro y
      rw [shockProfileU0_def, shockProfileU0_def, Real.cosh_neg, Real.sinh_neg,
        show -Real.sinh a / 2 * (y - 0) = -(Real.sinh a / 2 * (y - 0)) by ring,
        Real.tanh_neg]
      ring
    have hsym_du0 : ∀ y : ℝ, shockProfileU0Deriv (-a) 0 y = shockProfileU0Deriv a 0 y := by
      intro y
      rw [shockProfileU0Deriv_def, shockProfileU0Deriv_def, Real.sinh_neg,
        show -Real.sinh a / 2 * (y - 0) = -(Real.sinh a / 2 * (y - 0)) by ring,
        Real.cosh_neg]
      ring
    have hsym_op : ∀ v dv ddv x, innerOp (-a) v dv ddv x = innerOp a v dv ddv x := by
      intro v dv ddv x
      rw [innerOp_def, innerOp_def, hsym_u0, hsym_du0, Real.cosh_neg]
    have hsym_adj : ∀ w' v x, innerAdjointOp (-a) w' v x = innerAdjointOp a w' v x := by
      intro w' v x
      rw [innerAdjointOp_def, innerAdjointOp_def, hsym_u0, Real.cosh_neg]
    have hres := shockGrowthRate_unique_of_solvability_pos (rH := rH) (ℓ := ℓ) (rS := rS)
      (neg_pos.mpr hneg) hu1_d1 hu1_d2 (fun x ↦ by rw [hsym_op]; exact hu1_eq x)
      hu1_growth hu1'_bound htu1_d1 htu1_d2 htu1''_cont
      (fun x ↦ by
        dsimp only
        rw [hsym_u0, hsym_du0, hsym_adj, Real.cosh_neg]
        exact htu1_adj x)
      htu1_top htu1_bot htu1'_top htu1'_bot
    rw [shockGrowthRate_def] at hres ⊢
    rw [Real.cosh_neg] at hres
    exact hres
  · exact shockGrowthRate_unique_of_solvability_pos hpos hu1_d1 hu1_d2 hu1_eq
      hu1_growth hu1'_bound htu1_d1 htu1_d2 htu1''_cont htu1_adj
      htu1_top htu1_bot htu1'_top htu1'_bot

/-! ### 4. Inner-Unstable / Outer-Stable Dichotomy, Boundary Limits, & Corrected Nakayama Bounds
(Section 3.2.3 L628–632, Section 4 Eqs. (687)–(690)) -/

/-- Inner-unstable / outer-stable dichotomy (Section 3.2.3, L628–L632): in the three-sonic
regime `r₀ < r_h < r₁ < rc < r₂`,
- every inner shock `r_s ∈ (r₁, rc)` has `λ₀ > 0` (linearly unstable),
- every outer shock `r_s ∈ (rc, r₂)` has `λ₀ < 0` (linearly stable), and
- `λ₀ = 0` at the critical radii `r₁, rc, r₂`. -/
theorem shockGrowthRate_signs_on_three_sonic_regime {rH ℓ r₀ r₁ rc r₂ : ℝ} (hrH : 0 < rH)
    (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) (a : ℝ) :
    (∀ rS ∈ Set.Ioo r₁ rc, 0 < shockGrowthRate rH ℓ rS a) ∧
    (∀ rS ∈ Set.Ioo rc r₂, shockGrowthRate rH ℓ rS a < 0) ∧
    shockGrowthRate rH ℓ r₁ a = 0 ∧
    shockGrowthRate rH ℓ rc a = 0 ∧
    shockGrowthRate rH ℓ r₂ a = 0 := by
  have hsigns := shockForceCoeff_signs_on_three_sonic_regime hrH hr₀_lt hrH_lt_r₁ h1c hc2
    hr₀ hr₁ hrc hr₂
  have hcosh : 0 < Real.cosh a := Real.cosh_pos a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rS hrS
    rw [shockGrowthRate_def]
    exact div_pos (neg_pos.mpr (hsigns.2.1 rS hrS).2) hcosh
  · intro rS hrS
    rw [shockGrowthRate_def]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hsigns.2.2.1 rS hrS).2) hcosh
  · rw [shockGrowthRate_def, shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hrH_lt_r₁, hr₁]
    simp
  · rw [shockGrowthRate_def,
      shockForceCoeff_eq_neg_criticalQuarticVal_div hrH (lt_trans hrH_lt_r₁ h1c), hrc]
    simp
  · rw [shockGrowthRate_def,
      shockForceCoeff_eq_neg_criticalQuarticVal_div hrH
        (lt_trans hrH_lt_r₁ (lt_trans h1c hc2)), hr₂]
    simp

/-- Asymptotic growth rate vanishes at every sonic or centre boundary (`r_s → r_*` with
`P(r_*) = 0`, Section 3.2.3, L631). -/
theorem tendsto_shockGrowthRate_at_sonic_or_centre {rH ℓ rStar : ℝ} (hrH : 0 < rH)
    (hrStar : rH < rStar) (hroot : criticalQuarticVal rH ℓ rStar = 0) (a : ℝ) :
    Tendsto (fun rS : ℝ ↦ shockGrowthRate rH ℓ rS a) (nhds rStar) (nhds 0) := by
  have hcont : ContinuousAt (fun rS : ℝ ↦ shockGrowthRate rH ℓ rS a) rStar := by
    have hr0 : rStar ≠ 0 := (lt_trans hrH hrStar).ne'
    have hsub : rStar - rH ≠ 0 := sub_ne_zero.mpr hrStar.ne'
    simp only [shockGrowthRate_def, shockForceCoeff_def]
    fun_prop (disch := first | exact hr0 | exact pow_ne_zero 2 hsub |
      exact pow_ne_zero 3 hr0 | exact cosh_ne_zero a)
  have hval : shockGrowthRate rH ℓ rStar a = 0 := by
    rw [shockGrowthRate_def, shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hrStar, hroot]
    simp
  rw [← hval]
  exact hcont.tendsto

/-- Asymptotic growth rate vanishes as shock strength `a → +∞` (`sech a → 0`). -/
theorem tendsto_shockGrowthRate_atTop_strength (rH ℓ rS : ℝ) :
    Tendsto (fun a : ℝ ↦ shockGrowthRate rH ℓ rS a) atTop (nhds 0) := by
  simp only [shockGrowthRate_def]
  exact tendsto_const_nhds.div_atTop Real.tendsto_cosh_atTop

/-- Corrected Nakayama growth-rate bounds for an inner shock (`-2 g(r_s) > 0`, `a > 0`,
Section 4, Eqs. (687)–(690)):
`0 < λ₀ < (-2 g(r_s)) / (1 - u₀^-(r_s))` with `u₀^-(r_s) = -exp(-a)`. -/
theorem nakayama_shockGrowthRate_bounds_inner {rH ℓ rS a : ℝ} (ha : 0 < a)
    (hg : shockForceCoeff rH ℓ rS < 0) :
    0 < shockGrowthRate rH ℓ rS a ∧
      shockGrowthRate rH ℓ rS a <
        (-2 * shockForceCoeff rH ℓ rS) / (1 - (-Real.exp (-a))) := by
  have hnum : 0 < -2 * shockForceCoeff rH ℓ rS := by linarith
  have hden1 : 0 < 1 - (-Real.exp (-a)) := by
    have : 0 < Real.exp (-a) := Real.exp_pos (-a)
    linarith
  have hlt : 1 - (-Real.exp (-a)) < 2 * Real.cosh a := by
    have hexp : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    rw [Real.cosh_eq]
    linarith
  refine ⟨div_pos (neg_pos.mpr hg) (Real.cosh_pos a), ?_⟩
  have heq : shockGrowthRate rH ℓ rS a = (-2 * shockForceCoeff rH ℓ rS) / (2 * Real.cosh a) := by
    rw [shockGrowthRate_def]; ring
  rw [heq]
  exact div_lt_div_of_pos_left hnum hden1 hlt

/-- Corrected Nakayama decay-rate bounds for an outer shock (`-2 g(r_s) < 0`, `a > 0`,
Section 4, Eqs. (687)–(690)):
`(-2 g(r_s)) / (1 - u₀^-(r_s)) < λ₀ < 0` with `u₀^-(r_s) = -exp(-a)`. -/
theorem nakayama_shockGrowthRate_bounds_outer {rH ℓ rS a : ℝ} (ha : 0 < a)
    (hg : 0 < shockForceCoeff rH ℓ rS) :
    (-2 * shockForceCoeff rH ℓ rS) / (1 - (-Real.exp (-a))) <
      shockGrowthRate rH ℓ rS a ∧ shockGrowthRate rH ℓ rS a < 0 := by
  have hnum : 0 < 2 * shockForceCoeff rH ℓ rS := by linarith
  have hden1 : 0 < 1 - (-Real.exp (-a)) := by
    have : 0 < Real.exp (-a) := Real.exp_pos (-a)
    linarith
  have hlt : 1 - (-Real.exp (-a)) < 2 * Real.cosh a := by
    have hexp : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    rw [Real.cosh_eq]
    linarith
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos hg) (Real.cosh_pos a)⟩
  have heq : shockGrowthRate rH ℓ rS a = -((2 * shockForceCoeff rH ℓ rS) / (2 * Real.cosh a)) := by
    rw [shockGrowthRate_def]; ring
  have h1 : (-2 * shockForceCoeff rH ℓ rS) / (1 - (-Real.exp (-a))) =
      -((2 * shockForceCoeff rH ℓ rS) / (1 - (-Real.exp (-a)))) := by ring
  rw [heq, h1, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hnum hden1 hlt

/-! ### 5. Genuine-Carrier Counterexamples for Compiled Source Discrepancies -/

/-- Counterexample 1 (compiled L190): `d/dr (G M / (r - r_h)) = -1 ≠ +1 = 1 / (r - r_h)^2` at
`r = 2, r_h = 1, G M = 1`, showing the Paczyński–Wiita potential requires a minus sign. -/
theorem erratum_paczynski_wiita_potential_sign :
    HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (s - 1)) (-1) 2 ∧
      (-1 : ℝ) ≠ 1 / (2 - 1) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 2 := (hasDerivAt_id (2 : ℝ)).sub_const 1
  have hinv := hlin.inv (by norm_num : (2 : ℝ) - 1 ≠ 0)
  refine (hinv.congr_deriv (by norm_num)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp [one_div]

/-- Counterexample 2 (compiled L436, L983, L989): at `r_h = 1, r_s = 2, ℓ = 1, a = 1`, the
`r_h`-scaled formula `(2 ℓ / r_h)(e^{-a} - e^a)` differs from `2 ℓ (ρ₀^+(r_s) - ρ₀^-(r_s))`. -/
theorem erratum_inner_angMom_radius_rh_vs_rs :
    (2 * (1 : ℝ) / 1) * (Real.exp (-1) - Real.exp 1) ≠
      2 * (1 : ℝ) * (densitySteady 2 (-Real.exp 1) - densitySteady 2 (-Real.exp (-1))) := by
  rw [← innerAngMomFirstOrder_jump_eq_density_jump (by norm_num : (2 : ℝ) ≠ 0) 1 1 0]
  have hne : Real.exp (-1) ≠ Real.exp 1 := by
    exact (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)).ne
  intro h
  have : Real.exp (-1) = Real.exp 1 := by linarith
  exact hne this

/-- Counterexample 3 (compiled L509): unit-derivative witness (`ε = 1, ∂_r ũ = 1, ∂_r δ̃ = 1`)
showing `radialMomResidual_add_decomposition` fails if `2 ε ∂_r ũ ∂_r δ̃` is replaced by
`1 * ε ∂_r ũ ∂_r δ̃`. -/
theorem erratum_nonlinear_viscous_factor_two :
    radialMomResidual 1 1 (-1 + 0) (0 + 0) (0 + 0) (0 + 1) (0 + 0) (0 + 1) 2 ≠
      radialMomResidual 1 1 (-1) 0 0 0 0 0 2 +
        ((0 + 0 * 0 + (-1) * 1 + 1 - 2 * 0 * 0 / 2 ^ 3 -
            2 * 1 * (0 + 1 / 2 - 0 / 2 ^ 2 + 0 * 1 + 0 * 1)) -
          (-0 * 1 + 0 ^ 2 / 2 ^ 3 + 1 * 1 * 1 * 1)) := by
  simp only [radialMomResidual_def]
  norm_num

/-- Counterexample 4 (compiled L555): concrete sound-wave witness (`u = -1/2, u' = 1, ∂_t ũ = 1`)
where `∂_t ℰ - ∂_r ℱ = -3 - 1 = -4 ≠ -2 = -(u' / |u|) (∂_t ũ)^2`. -/
theorem erratum_energy_dissipation_factor_two :
    let h : ℝ → ℝ := fun u ↦ u - 1 / u
    let energyD : ℝ → ℝ → ℝ → ℝ := fun u u_t hx_r ↦ (1 / 2) * (h u * u_t ^ 2 - u * hx_r ^ 2)
    let energyF : ℝ → ℝ → ℝ → ℝ := fun u u_t hx_r ↦ -u * h u * (hx_r + u_t) * u_t
    let u : ℝ → ℝ := fun r ↦ -1 / 2 + (r - 2)
    let u_t : ℝ → ℝ → ℝ := fun t _ ↦ 1 - 2 * t
    let hx_r : ℝ → ℝ → ℝ := fun t _ ↦ 5 * t
    HasDerivAt (fun τ ↦ energyD (u 2) (u_t τ 2) (hx_r τ 2)) (-3) 0 ∧
      HasDerivAt (fun s ↦ energyF (u s) (u_t 0 s) (hx_r 0 s)) 1 2 ∧
      (-3 : ℝ) - 1 ≠ -(1 / |u 2|) * u_t 0 2 ^ 2 := by
  intro h energyD energyF u u_t hx_r
  have hu2 : u 2 = -1 / 2 := by dsimp [u]; norm_num
  have hh2 : h (u 2) = 3 / 2 := by dsimp [h]; rw [hu2]; norm_num
  have hu_t0 : u_t 0 2 = 1 := by dsimp [u_t]; norm_num
  have hhx0 : hx_r 0 2 = 0 := by dsimp [hx_r]; norm_num
  have hu_tt : HasDerivAt (fun τ ↦ u_t τ 2) (-2) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact h0.congr_deriv (by ring)
  have hhx_rt : HasDerivAt (fun τ ↦ hx_r τ 2) 5 0 := by
    simpa [hx_r] using (hasDerivAt_id (0 : ℝ)).const_mul 5
  have hdE : HasDerivAt (fun τ ↦ energyD (u 2) (u_t τ 2) (hx_r τ 2)) (-3) 0 := by
    have hsq1 : HasDerivAt (fun τ ↦ u_t τ 2 ^ 2) (-4) 0 := by
      have h0 := hu_tt.pow 2
      exact h0.congr_deriv (by simp [hu_t0]; ring)
    have hsq2 : HasDerivAt (fun τ ↦ hx_r τ 2 ^ 2) 0 0 := by
      have h0 := hhx_rt.pow 2
      exact h0.congr_deriv (by simp [hhx0])
    have htot := ((hsq1.const_mul (h (u 2))).sub (hsq2.const_mul (u 2))).const_mul (1 / 2 : ℝ)
    have htot' : HasDerivAt (fun τ ↦ 1 / 2 * (h (u 2) * u_t τ 2 ^ 2 - u 2 * hx_r τ 2 ^ 2)) (-3) 0 :=
      htot.congr_deriv (by rw [hh2, hu2]; norm_num)
    exact htot'.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by dsimp [energyD])
  have hdF : HasDerivAt (fun s ↦ energyF (u s) (u_t 0 s) (hx_r 0 s)) 1 2 := by
    have hconst : (fun s ↦ energyF (u s) (u_t 0 s) (hx_r 0 s)) = fun s ↦
        -u s * h (u s) * (0 + 1) * 1 := by
      ext s; dsimp [energyF, u_t, hx_r]; norm_num
    have hdu : HasDerivAt u 1 2 := by
      have h0 := (hasDerivAt_const (2 : ℝ) (-1 / 2 : ℝ)).add ((hasDerivAt_id (2 : ℝ)).sub_const 2)
      exact h0.congr_deriv (by ring)
    have hinv : HasDerivAt (fun s ↦ 1 / u s) (-4) 2 := by
      have hi := hdu.inv (by rw [hu2]; norm_num)
      refine (hi.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      · rw [hu2]; norm_num
      · simp [one_div]
    have hdh : HasDerivAt (fun s ↦ h (u s)) 5 2 := by
      exact (hdu.sub hinv).congr_deriv (by ring)
    have hmul := (hdu.neg.mul hdh).mul_const ((0 + 1 : ℝ) * 1)
    have hmul' : HasDerivAt (fun s ↦ (-u s * h (u s)) * ((0 + 1 : ℝ) * 1)) 1 2 :=
      hmul.congr_deriv (by simp only [Pi.neg_apply]; dsimp [h]; norm_num)
    exact hmul'.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [energyF, u_t, hx_r]; ring)
  refine ⟨hdE, hdF, ?_⟩
  rw [hu2, hu_t0]
  norm_num

/-- Counterexample 5 (compiled L626, L687–L689, L698, L1156): at `r_h = 1, r_s = 2, a = 1`,
for `ℓ = 2` we have `shockGrowthRate 1 2 2 1 < 0` while the un-negated source quotient is `> 0`,
and for `ℓ = 4` we have `0 < shockGrowthRate 1 4 2 1` while the un-negated source quotient is `< 0`,
falsifying Eq. (626)/(698)/(1156) and the lower bound in Eq. (687). -/
theorem erratum_shock_growth_rate_sign_and_nakayama :
    (shockGrowthRate 1 2 2 1 < 0 ∧
      0 < (1 / (2 : ℝ) - 2 / (2 - 1) ^ 2 + 2 ^ 2 / 2 ^ 3) / (-Real.exp 1 + -Real.exp (-1))) ∧
    (0 < shockGrowthRate 1 4 2 1 ∧
      (1 / (2 : ℝ) - 2 / (2 - 1) ^ 2 + 4 ^ 2 / 2 ^ 3) / (-Real.exp 1 + -Real.exp (-1)) < 0) := by
  have hden_neg : -Real.exp 1 + -Real.exp (-1) < 0 := by
    have h1 : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have hnum2 : (1 / (2 : ℝ) - 2 / (2 - 1) ^ 2 + 2 ^ 2 / 2 ^ 3) = -1 := by norm_num
  have hnum4 : (1 / (2 : ℝ) - 2 / (2 - 1) ^ 2 + 4 ^ 2 / 2 ^ 3) = 1 / 2 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [shockGrowthRate_eq_div, hnum2]
    exact div_neg_of_pos_of_neg (by norm_num) hden_neg
  · rw [hnum2]
    exact div_pos_of_neg_of_neg (by norm_num) hden_neg
  · rw [shockGrowthRate_eq_div, hnum4]
    exact div_pos_of_neg_of_neg (by norm_num) hden_neg
  · rw [hnum4]
    exact div_neg_of_pos_of_neg (by norm_num) hden_neg

/-- Counterexample 6 (compiled L1031–L1032): at `λ = 1, u'_* = 1`, the leading WKB velocity
amplitude is `λ^2 / (2 (λ + u'_*)) = 1/4 ≠ 1/2 = λ^2 / (λ + u'_*)`. -/
theorem erratum_wkb_velocity_factor_two :
    (1 : ℝ) ^ 2 / (2 * (1 + 1)) = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 1 ^ 2 / (1 + 1) := by
  norm_num

end Papers.arxiv_2112_01665
