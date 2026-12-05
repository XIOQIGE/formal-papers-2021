module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2102_01019.IcosahedralInvariants

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Solution of the Icosahedral Equation via Hypergeometric Functions

This module formalizes Section 2 of Leonardo Solanilla, Erick S. Barreto, and Viviana Morales,
*"A Brief Account of Klein's Icosahedral Extensions"*, `arXiv:2102.01019v1`
(`https://arxiv.org/abs/2102.01019`), covering Klein's differential resolvents, the Gaussian
hypergeometric function `ordinaryHypergeometric` (`₂F₁`), Kummer's fundamental system at
$J = \infty$, the Schwarz ratio $s(J)$ and Möbius solution $Y(J)$, and Vidunas's rational pullback
identities.

## Main declarations & source correspondence

* Differential resolvents (`\label{dif_equ1}`, `\label{dif_equ2}`, `\label{dif_equ3}`,
  lines 101–143, using `icosahedralF`, `icosahedralH`, `icosahedralT` from
  `IcosahedralInvariants`): `implicit_deriv_z_w`, `differential_resolvent_first`,
  `differential_resolvent_second`, `implicit_deriv_z_w_nonvacuous_and_sign_counterexample`,
  `chain_rule_H_to_J`, `differential_resolvent_hypergeometric`.
* Gaussian hypergeometric function (`\label{ghser}`, lines 145–155, using Mathlib's
  `ordinaryHypergeometric` / `₂F₁` and
  `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`):
  `hasDerivAt_ordinaryHypergeometric`, `differentiableOn_ordinaryHypergeometric`,
  `hasDerivAt_deriv_ordinaryHypergeometric`, `ordinaryHypergeometric_ode`.
* Kummer system at $J = \infty$, Schwarz ratio $s(J)$, and Möbius solution $Y(J)$
  (Table `\label{threeps}`, `\label{s}`, lines 150–210): `icosahedralKummerZ`,
  `icosahedralKummerW`, `icosahedralKummerZ_ode`, `icosahedralKummerW_ode`, `schwarzRatio`,
  `icosahedralHypergeomY`, `tendsto_schwarzRatio_cobounded`,
  `tendsto_icosahedralHypergeomY_cobounded`.
* Vidunas's rational pullback (`\label{iden7}`, `\label{iden8}`, `\label{fi}`, `\label{iden10}`,
  lines 183–202): `vidunasQ`, `vidunasR`, `vidunasU`, `vidunasPhi1`, `vidunas_poly_identity`,
  `vidunasPhi1_I`, `vidunas_value_at_I`, `eqOn_ball_of_regular_singular_ode`,
  `vidunas_identity_seven`, `vidunas_identity_eight`, `vidunas_schwarz_quotient`.

## Formalization notes

* In `main.tex` (`arXiv:2102.01019v1`, lines 107 and 113), the Jacobian determinant
  $\partial_z f \cdot \partial_w H - \partial_w f \cdot \partial_z H$ is written as $-20 T$ instead
  of $+20 T$, and the leading sign in the inverse Jacobian formula is written as $-1/(20 T)$
  instead of $+1/(20 T)$, yielding $dz/du = -\partial_w f / (20 T)$ and
  $dw/du = +\partial_z f / (20 T)$ (while the resulting second-order ODE `\label{dif_equ1}` on
  line 126 is unaffected). `implicit_deriv_z_w_nonvacuous_and_sign_counterexample` exhibits an
  explicit local solution branch $(z(v), w(v)) = ((-v)^{1/20}, 0)$ near $u = -1$ ($k = 0$),
  establishing joint non-vacuity of `implicit_deriv_z_w`, `differential_resolvent_first`, and
  `differential_resolvent_second`, while refuting the printed sign in `main.tex` lines 108–122.
* In `main.tex` (`arXiv:2102.01019v1`, lines 199–201), `\label{iden10}` is evaluated directly at
  $x = i$ where $\varphi_1(i) = 1$, whereas the hypergeometric series defining
  $F(\cdot, \cdot, \cdot; z)$ converges for $|z| < 1$; we prove `\label{iden7}`, `\label{iden8}`,
  and `\label{iden10}` on an open disk around $x = 0$ where $|\varphi_1(x)| < 1$, and prove the
  exact algebraic values $\varphi_1(i) = 1$ and $Q(i)^3 / R(i)^5 = -1728 i$.
* Hypergeometric series differentiation and Gauss's differential equation on `‖z‖ < 1` are recalled
  directly from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`.
-/

@[expose] public section

namespace Papers.arxiv_2102_01019

open Complex Filter Topology

/-! ### 1. Differential Resolvents on Klein's Icosahedral Invariant Forms -/

section DifferentialResolvents

private def icosahedralT_dz (z w : ℂ) : ℂ :=
  30 * z ^ 29 + 13050 * z ^ 24 * w ^ 5 - 2610 * z ^ 4 * w ^ 25 -
    200100 * z ^ 19 * w ^ 10 - 100050 * z ^ 9 * w ^ 20

private def icosahedralT_dw (z w : ℂ) : ℂ :=
  30 * w ^ 29 + 2610 * z ^ 25 * w ^ 4 - 13050 * z ^ 5 * w ^ 24 -
    100050 * z ^ 20 * w ^ 9 - 200100 * z ^ 10 * w ^ 19

private lemma klein_second_order_z (z w : ℂ) :
    icosahedralF_dzw z w * icosahedralF_dw z w - icosahedralF_dww z w * icosahedralF_dz z w =
      -11 * icosahedralH z w * z := by
  rw [icosahedralF_dzw_def, icosahedralF_dw_def, icosahedralF_dww_def, icosahedralF_dz_def,
    icosahedralH_def]; ring

private lemma klein_second_order_w (z w : ℂ) :
    icosahedralF_dzw z w * icosahedralF_dz z w - icosahedralF_dzz z w * icosahedralF_dw z w =
      -11 * icosahedralH z w * w := by
  rw [icosahedralF_dzw_def, icosahedralF_dz_def, icosahedralF_dzz_def, icosahedralF_dw_def,
    icosahedralH_def]; ring

private lemma hasDerivAt_monom {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) (c : ℂ) (m k : ℕ) :
    HasDerivAt (fun v ↦ c * z v ^ m * w v ^ k)
      (c * ((m : ℂ) * z u ^ (m - 1) * z' * w u ^ k + z u ^ m * ((k : ℂ) * w u ^ (k - 1) * w')))
      u :=
  (((hz.pow m).const_mul c).mul (hw.pow k)).congr_of_eventuallyEq
    (.of_eq (funext fun _ ↦ by simp [mul_assoc])) |>.congr_deriv (by simp; ring)

private lemma hasDerivAt_icosahedralF {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) :
    HasDerivAt (fun v ↦ icosahedralF (z v) (w v))
      (icosahedralF_dz (z u) (w u) * z' + icosahedralF_dw (z u) (w u) * w') u :=
  (((hasDerivAt_monom hz hw 1 11 1).add (hasDerivAt_monom hz hw 11 6 6)).sub
    (hasDerivAt_monom hz hw 1 1 11)).congr_of_eventuallyEq
    (.of_eq (funext fun _ ↦ by simp [icosahedralF_def]; ring))
    |>.congr_deriv (by rw [icosahedralF_dz_def, icosahedralF_dw_def]; ring)

private lemma hasDerivAt_icosahedralH {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) :
    HasDerivAt (fun v ↦ icosahedralH (z v) (w v))
      (icosahedralH_dz (z u) (w u) * z' + icosahedralH_dw (z u) (w u) * w') u :=
  (((((hasDerivAt_monom hz hw (-1) 20 0).sub (hasDerivAt_monom hz hw 1 0 20)).add
    (hasDerivAt_monom hz hw 228 15 5)).sub (hasDerivAt_monom hz hw 228 5 15)).sub
    (hasDerivAt_monom hz hw 494 10 10)).congr_of_eventuallyEq
    (.of_eq (funext fun _ ↦ by simp [icosahedralH_def]; ring))
    |>.congr_deriv (by rw [icosahedralH_dz_def, icosahedralH_dw_def]; ring)

private lemma hasDerivAt_icosahedralT {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) :
    HasDerivAt (fun v ↦ icosahedralT (z v) (w v))
      (icosahedralT_dz (z u) (w u) * z' + icosahedralT_dw (z u) (w u) * w') u :=
  ((((((hasDerivAt_monom hz hw 1 30 0).add (hasDerivAt_monom hz hw 1 0 30)).add
    (hasDerivAt_monom hz hw 522 25 5)).sub (hasDerivAt_monom hz hw 522 5 25)).sub
    (hasDerivAt_monom hz hw 10005 20 10)).sub (hasDerivAt_monom hz hw 10005 10 20))
    |>.congr_of_eventuallyEq (.of_eq (funext fun _ ↦ by simp [icosahedralT_def]; ring))
    |>.congr_deriv (by dsimp only [icosahedralT_dz, icosahedralT_dw]; ring)

private lemma hasDerivAt_icosahedralF_dz {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) :
    HasDerivAt (fun v ↦ icosahedralF_dz (z v) (w v))
      (icosahedralF_dzz (z u) (w u) * z' + icosahedralF_dzw (z u) (w u) * w') u :=
  (((hasDerivAt_monom hz hw 11 10 1).add (hasDerivAt_monom hz hw 66 5 6)).sub
    (hasDerivAt_monom hz hw 1 0 11)).congr_of_eventuallyEq
    (.of_eq (funext fun _ ↦ by simp [icosahedralF_dz_def]))
    |>.congr_deriv (by rw [icosahedralF_dzz_def, icosahedralF_dzw_def]; ring)

private lemma hasDerivAt_icosahedralF_dw {z w : ℂ → ℂ} {u z' w' : ℂ}
    (hz : HasDerivAt z z' u) (hw : HasDerivAt w w' u) :
    HasDerivAt (fun v ↦ icosahedralF_dw (z v) (w v))
      (icosahedralF_dzw (z u) (w u) * z' + icosahedralF_dww (z u) (w u) * w') u :=
  (((hasDerivAt_monom hz hw 1 11 0).add (hasDerivAt_monom hz hw 66 6 5)).sub
    (hasDerivAt_monom hz hw 11 1 10)).congr_of_eventuallyEq
    (.of_eq (funext fun _ ↦ by simp [icosahedralF_dw_def]))
    |>.congr_deriv (by rw [icosahedralF_dzw_def, icosahedralF_dww_def]; ring)

/-- Implicit first derivatives of $(z(u), w(u))$ satisfying $f(z(u), w(u)) = k$ and
$H(z(u), w(u)) = u$ near $u$ where $T(z(u), w(u)) \neq 0$. -/
theorem implicit_deriv_z_w {z w : ℂ → ℂ} {u k : ℂ}
    (hz : DifferentiableAt ℂ z u) (hw : DifferentiableAt ℂ w u)
    (hf : ∀ᶠ v in 𝓝 u, icosahedralF (z v) (w v) = k)
    (hH : ∀ᶠ v in 𝓝 u, icosahedralH (z v) (w v) = v)
    (hT : icosahedralT (z u) (w u) ≠ 0) :
    deriv z u = -icosahedralF_dw (z u) (w u) / (20 * icosahedralT (z u) (w u)) ∧
      deriv w u = icosahedralF_dz (z u) (w u) / (20 * icosahedralT (z u) (w u)) := by
  have hdf := hasDerivAt_icosahedralF hz.hasDerivAt hw.hasDerivAt
  have hdH := hasDerivAt_icosahedralH hz.hasDerivAt hw.hasDerivAt
  have eq1 : icosahedralF_dz (z u) (w u) * deriv z u +
      icosahedralF_dw (z u) (w u) * deriv w u = 0 :=
    (hdf.congr_of_eventuallyEq (hf.mono fun _ h ↦ h.symm)).unique (hasDerivAt_const u k)
  have eq2 : icosahedralH_dz (z u) (w u) * deriv z u +
      icosahedralH_dw (z u) (w u) * deriv w u = 1 :=
    (hdH.congr_of_eventuallyEq (hH.mono fun _ h ↦ h.symm)).unique (hasDerivAt_id u)
  have hjac := jacobian_icosahedralF_icosahedralH (z u) (w u)
  have h20T : 20 * icosahedralT (z u) (w u) ≠ 0 := mul_ne_zero (by norm_num) hT
  constructor
  · rw [eq_div_iff h20T, ← hjac]
    linear_combination icosahedralH_dw (z u) (w u) * eq1 - icosahedralF_dw (z u) (w u) * eq2
  · rw [eq_div_iff h20T, ← hjac]
    linear_combination icosahedralF_dz (z u) (w u) * eq2 - icosahedralH_dz (z u) (w u) * eq1

/-- First differential resolvent (`\label{dif_equ1}`): along $f(z(u), w(u)) = k$,
$H(z(u), w(u)) = u$ where $T(z(u), w(u)) \neq 0$, both $z$ and $w$ satisfy
$T^2 \frac{d^2 y}{du^2} + T \frac{dT}{du} \frac{dy}{du} + \frac{11}{400} H y = 0$. -/
theorem differential_resolvent_first {z w : ℂ → ℂ} {u k : ℂ}
    (hz : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ z v)
    (hw : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ w v)
    (hz' : DifferentiableAt ℂ (deriv z) u)
    (hw' : DifferentiableAt ℂ (deriv w) u)
    (hf : ∀ᶠ v in 𝓝 u, icosahedralF (z v) (w v) = k)
    (hH : ∀ᶠ v in 𝓝 u, icosahedralH (z v) (w v) = v)
    (hT : icosahedralT (z u) (w u) ≠ 0) :
    (icosahedralT (z u) (w u) ^ 2 * deriv (deriv z) u +
      icosahedralT (z u) (w u) * deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv z u +
      (11 / 400 : ℂ) * icosahedralH (z u) (w u) * z u = 0) ∧
    (icosahedralT (z u) (w u) ^ 2 * deriv (deriv w) u +
      icosahedralT (z u) (w u) * deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv w u +
      (11 / 400 : ℂ) * icosahedralH (z u) (w u) * w u = 0) := by
  have hT_cont : ContinuousAt (fun v ↦ icosahedralT (z v) (w v)) u := by
    have := hz.self_of_nhds.continuousAt
    have := hw.self_of_nhds.continuousAt
    simp only [icosahedralT_def]; fun_prop
  have hT_nhds : ∀ᶠ v in 𝓝 u, icosahedralT (z v) (w v) ≠ 0 := hT_cont.eventually_ne hT
  have himp_nhds : ∀ᶠ v in 𝓝 u,
      deriv z v = -icosahedralF_dw (z v) (w v) / (20 * icosahedralT (z v) (w v)) ∧
        deriv w v = icosahedralF_dz (z v) (w v) / (20 * icosahedralT (z v) (w v)) := by
    filter_upwards [hz, hw, eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hH,
      hT_nhds] with v hzv hwv hfv hHv hTv
    exact implicit_deriv_z_w hzv hwv hfv hHv hTv
  obtain ⟨hdz0, hdw0⟩ := himp_nhds.self_of_nhds
  have hdTu := hasDerivAt_icosahedralT hz.self_of_nhds.hasDerivAt hw.self_of_nhds.hasDerivAt
  have hdT : deriv (fun v ↦ icosahedralT (z v) (w v)) u =
      icosahedralT_dz (z u) (w u) * deriv z u +
        icosahedralT_dw (z u) (w u) * deriv w u := hdTu.deriv
  constructor
  · have h_lhs : HasDerivAt (fun v ↦ icosahedralT (z v) (w v) * deriv z v)
        (deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv z u +
          icosahedralT (z u) (w u) * deriv (deriv z) u) u := by
      rw [hdT]; exact hdTu.mul hz'.hasDerivAt
    have h_rhs := (hasDerivAt_icosahedralF_dw hz.self_of_nhds.hasDerivAt
      hw.self_of_nhds.hasDerivAt).const_mul (-1 / 20 : ℂ)
    have heq_fn : (fun v ↦ (-1 / 20 : ℂ) * icosahedralF_dw (z v) (w v)) =ᶠ[𝓝 u]
        (fun v ↦ icosahedralT (z v) (w v) * deriv z v) := by
      filter_upwards [himp_nhds, hT_nhds] with v ⟨hdzv, _⟩ hTv; rw [hdzv]; field_simp [hTv]
    have h_eq := (h_lhs.congr_of_eventuallyEq heq_fn).unique h_rhs
    have h_alg : (-1 / 20 : ℂ) *
        (icosahedralF_dzw (z u) (w u) * deriv z u + icosahedralF_dww (z u) (w u) * deriv w u) =
        (1 / 400 : ℂ) * (icosahedralF_dzw (z u) (w u) * icosahedralF_dw (z u) (w u) -
          icosahedralF_dww (z u) (w u) * icosahedralF_dz (z u) (w u)) /
            icosahedralT (z u) (w u) := by
      rw [hdz0, hdw0]; field_simp [hT]; ring
    rw [h_alg, klein_second_order_z] at h_eq
    have h_eq' : icosahedralT (z u) (w u) *
        (deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv z u +
          icosahedralT (z u) (w u) * deriv (deriv z) u) =
        -(11 / 400 : ℂ) * icosahedralH (z u) (w u) * z u := by
      rw [h_eq]; field_simp [hT]
    linear_combination h_eq'
  · have h_lhs : HasDerivAt (fun v ↦ icosahedralT (z v) (w v) * deriv w v)
        (deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv w u +
          icosahedralT (z u) (w u) * deriv (deriv w) u) u := by
      rw [hdT]; exact hdTu.mul hw'.hasDerivAt
    have h_rhs := (hasDerivAt_icosahedralF_dz hz.self_of_nhds.hasDerivAt
      hw.self_of_nhds.hasDerivAt).const_mul (1 / 20 : ℂ)
    have heq_fn : (fun v ↦ (1 / 20 : ℂ) * icosahedralF_dz (z v) (w v)) =ᶠ[𝓝 u]
        (fun v ↦ icosahedralT (z v) (w v) * deriv w v) := by
      filter_upwards [himp_nhds, hT_nhds] with v ⟨_, hdwv⟩ hTv; rw [hdwv]; field_simp [hTv]
    have h_eq := (h_lhs.congr_of_eventuallyEq heq_fn).unique h_rhs
    have h_alg : (1 / 20 : ℂ) *
        (icosahedralF_dzz (z u) (w u) * deriv z u + icosahedralF_dzw (z u) (w u) * deriv w u) =
        (1 / 400 : ℂ) * (icosahedralF_dzw (z u) (w u) * icosahedralF_dz (z u) (w u) -
          icosahedralF_dzz (z u) (w u) * icosahedralF_dw (z u) (w u)) /
            icosahedralT (z u) (w u) := by
      rw [hdz0, hdw0]; field_simp [hT]; ring
    rw [h_alg, klein_second_order_w] at h_eq
    have h_eq' : icosahedralT (z u) (w u) *
        (deriv (fun v ↦ icosahedralT (z v) (w v)) u * deriv w u +
          icosahedralT (z u) (w u) * deriv (deriv w) u) =
        -(11 / 400 : ℂ) * icosahedralH (z u) (w u) * w u := by
      rw [h_eq]; field_simp [hT]
    linear_combination h_eq'

/-- Second differential resolvent (`\label{dif_equ2}`): substituting $T^2 = 1728 k^5 - u^3$ and
$u = H$ eliminates $T$ and yields
$(1728 k^5 - u^3) \frac{d^2 y}{du^2} - \frac{3}{2} u^2 \frac{dy}{du} + \frac{11}{400} u y = 0$. -/
theorem differential_resolvent_second {z w : ℂ → ℂ} {u k : ℂ}
    (hz : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ z v)
    (hw : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ w v)
    (hz' : DifferentiableAt ℂ (deriv z) u)
    (hw' : DifferentiableAt ℂ (deriv w) u)
    (hf : ∀ᶠ v in 𝓝 u, icosahedralF (z v) (w v) = k)
    (hH : ∀ᶠ v in 𝓝 u, icosahedralH (z v) (w v) = v)
    (hT : icosahedralT (z u) (w u) ≠ 0) :
    ((1728 * k ^ 5 - u ^ 3) * deriv (deriv z) u - (3 / 2 : ℂ) * u ^ 2 * deriv z u +
      (11 / 400 : ℂ) * u * z u = 0) ∧
    ((1728 * k ^ 5 - u ^ 3) * deriv (deriv w) u - (3 / 2 : ℂ) * u ^ 2 * deriv w u +
      (11 / 400 : ℂ) * u * w u = 0) := by
  obtain ⟨heq_z, heq_w⟩ := differential_resolvent_first hz hw hz' hw' hf hH hT
  have hdTu := hasDerivAt_icosahedralT hz.self_of_nhds.hasDerivAt hw.self_of_nhds.hasDerivAt
  have h_sq_nhds : (fun v ↦ 1728 * k ^ 5 - v ^ 3) =ᶠ[𝓝 u]
      (fun v ↦ icosahedralT (z v) (w v) ^ 2) := by
    filter_upwards [hf, hH] with v hfv hHv; rw [icosahedralT_sq, hfv, hHv]
  have hd_sq : (2 * icosahedralT (z u) (w u) *
      deriv (fun v ↦ icosahedralT (z v) (w v)) u) = -3 * u ^ 2 := by
    have h1 : HasDerivAt (fun v ↦ icosahedralT (z v) (w v) ^ 2)
        (2 * icosahedralT (z u) (w u) * deriv (fun v ↦ icosahedralT (z v) (w v)) u) u := by
      rw [hdTu.deriv]; exact (hdTu.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℂ ↦ 1728 * k ^ 5 - v ^ 3) (-3 * u ^ 2) u :=
      ((hasDerivAt_const u (1728 * k ^ 5)).sub (hasDerivAt_pow 3 u)).congr_deriv (by ring)
    exact (h1.congr_of_eventuallyEq h_sq_nhds).unique h2
  have hT2 : icosahedralT (z u) (w u) ^ 2 = 1728 * k ^ 5 - u ^ 3 := by
    rw [icosahedralT_sq, hf.self_of_nhds, hH.self_of_nhds]
  have hTT' : icosahedralT (z u) (w u) *
      deriv (fun v ↦ icosahedralT (z v) (w v)) u = -(3 / 2 : ℂ) * u ^ 2 := by
    linear_combination (1 / 2 : ℂ) * hd_sq
  have hHu : icosahedralH (z u) (w u) = u := hH.self_of_nhds
  rw [hT2, hTT', hHu] at heq_z heq_w
  exact ⟨by linear_combination heq_z, by linear_combination heq_w⟩

/-- Joint non-vacuity of `implicit_deriv_z_w`, `differential_resolvent_first`, and
`differential_resolvent_second`, together with a concrete counterexample refuting the printed sign
in `main.tex` (lines 108–122): along $(z(v), w(v)) = ((-v)^{1/20}, 0)$ near $u = -1$ ($k = 0$),
every hypothesis of all three theorems holds, and $dz/du = -\partial_w f / (20 T) = -1/20 \neq
+1/20 = +\partial_w f / (20 T)$. -/
theorem implicit_deriv_z_w_nonvacuous_and_sign_counterexample :
    ∃ (z w : ℂ → ℂ) (u k : ℂ),
      (∀ᶠ v in 𝓝 u, DifferentiableAt ℂ z v) ∧
      (∀ᶠ v in 𝓝 u, DifferentiableAt ℂ w v) ∧
      DifferentiableAt ℂ (deriv z) u ∧
      DifferentiableAt ℂ (deriv w) u ∧
      (∀ᶠ v in 𝓝 u, icosahedralF (z v) (w v) = k) ∧
      (∀ᶠ v in 𝓝 u, icosahedralH (z v) (w v) = v) ∧
      icosahedralT (z u) (w u) ≠ 0 ∧
      deriv z u = -icosahedralF_dw (z u) (w u) / (20 * icosahedralT (z u) (w u)) ∧
      deriv z u ≠ icosahedralF_dw (z u) (w u) / (20 * icosahedralT (z u) (w u)) := by
  let z : ℂ → ℂ := fun v ↦ (-v) ^ ((1 : ℂ) / 20)
  let w : ℂ → ℂ := fun _ ↦ 0
  let u : ℂ := -1
  let k : ℂ := 0
  have hU_nhds : {v : ℂ | -v ∈ Complex.slitPlane} ∈ 𝓝 u :=
    (Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds
      (by left; simp [u])
  have hz_deriv_on : ∀ v : ℂ, -v ∈ Complex.slitPlane →
      HasDerivAt z (-(1 / 20 : ℂ) * (-v) ^ ((1 : ℂ) / 20 - 1)) v := by
    intro v hv
    have hneg : HasDerivAt (fun t : ℂ ↦ -t) (-1) v := (hasDerivAt_id v).neg
    refine (hneg.cpow_const (c := (1 : ℂ) / 20) hv).congr_deriv ?_
    ring
  have hz_nhds : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ z v := by
    filter_upwards [hU_nhds] with v hv
    exact (hz_deriv_on v hv).differentiableAt
  have hw_nhds : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ w v :=
    Filter.Eventually.of_forall fun v ↦ differentiableAt_const (0 : ℂ)
  have hz'_diff : DifferentiableAt ℂ (deriv z) u := by
    have heq : deriv z =ᶠ[𝓝 u] fun v ↦ -(1 / 20 : ℂ) * (-v) ^ ((1 : ℂ) / 20 - 1) := by
      filter_upwards [hU_nhds] with v hv
      exact (hz_deriv_on v hv).deriv
    have hneg : HasDerivAt (fun t : ℂ ↦ -t) (-1) u := (hasDerivAt_id u).neg
    have hderiv2 := (hneg.cpow_const (c := (1 : ℂ) / 20 - 1)
      (by left; simp [u])).const_mul (-(1 / 20 : ℂ))
    exact (hderiv2.congr_of_eventuallyEq heq).differentiableAt
  have hw'_diff : DifferentiableAt ℂ (deriv w) u := by
    have heq : deriv w =ᶠ[𝓝 u] fun _ : ℂ ↦ (0 : ℂ) :=
      Filter.Eventually.of_forall fun v ↦ by simp [w]
    exact (hasDerivAt_const u (0 : ℂ) |>.congr_of_eventuallyEq heq).differentiableAt
  have hf_nhds : ∀ᶠ v in 𝓝 u, icosahedralF (z v) (w v) = k :=
    Filter.Eventually.of_forall fun v ↦ by simp [w, k]
  have hH_nhds : ∀ᶠ v in 𝓝 u, icosahedralH (z v) (w v) = v := by
    filter_upwards [hU_nhds] with v hv
    have hne : -v ≠ 0 := Complex.slitPlane_ne_zero hv
    have hpow20 : z v ^ 20 = -v := by
      dsimp only [z]
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul]
      have harg : (20 : ℕ) * (Complex.log (-v) * ((1 : ℂ) / 20)) = Complex.log (-v) := by
        push_cast; ring
      rw [harg, Complex.exp_log hne]
    rw [show w v = 0 from rfl, icosahedralH_zero_right, hpow20, neg_neg]
  have hzu : z u = 1 := by simp [z, u]
  have hwu : w u = 0 := rfl
  have hT_ne : icosahedralT (z u) (w u) ≠ 0 := by
    rw [hzu, hwu, icosahedralT_zero_right, one_pow]
    exact one_ne_zero
  obtain ⟨hdz_eq, _⟩ := implicit_deriv_z_w hz_nhds.self_of_nhds hw_nhds.self_of_nhds
    hf_nhds hH_nhds hT_ne
  refine ⟨z, w, u, k, hz_nhds, hw_nhds, hz'_diff, hw'_diff, hf_nhds, hH_nhds, hT_ne, hdz_eq, ?_⟩
  rw [hdz_eq, hzu, hwu, icosahedralF_dw_def, icosahedralT_zero_right]
  norm_num

/-- Chain-rule identities for the change of variable $J(u) = u^3 / (1728 k^5)$. -/
theorem chain_rule_H_to_J {y : ℂ → ℂ} {u k : ℂ} (hk : k ≠ 0) (hu : u ≠ 0)
    (hy1 : ∀ᶠ J0 in 𝓝 (u ^ 3 / (1728 * k ^ 5)), DifferentiableAt ℂ y J0)
    (hy2 : DifferentiableAt ℂ (deriv y) (u ^ 3 / (1728 * k ^ 5))) :
    let J : ℂ → ℂ := fun v ↦ v ^ 3 / (1728 * k ^ 5)
    deriv (y ∘ J) u = (3 * J u / u) * deriv y (J u) ∧
      deriv (deriv (y ∘ J)) u =
        (9 * J u ^ 2 / u ^ 2) * deriv (deriv y) (J u) + (2 / u) * deriv (y ∘ J) u := by
  intro J
  have hc : (1728 * k ^ 5 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hk)
  have hJ_cont : ContinuousAt J u := by dsimp only [J]; fun_prop
  have hJ_deriv : ∀ v, HasDerivAt J (3 * v ^ 2 / (1728 * k ^ 5)) v := fun v ↦
    ((hasDerivAt_pow 3 v).div_const (1728 * k ^ 5)).congr_deriv (by ring)
  have hd1_nhds : ∀ᶠ v in 𝓝 u,
      deriv (y ∘ J) v = (3 * v ^ 2 / (1728 * k ^ 5)) * deriv y (J v) := by
    filter_upwards [hJ_cont.eventually hy1] with v hyv
    rw [(hyv.hasDerivAt.comp v (hJ_deriv v)).deriv, mul_comm]
  have hd1_u : deriv (y ∘ J) u = (3 * J u / u) * deriv y (J u) := by
    rw [hd1_nhds.self_of_nhds]; simp only [J]; field_simp [hc, hu]
  have hpre : HasDerivAt (fun v ↦ 3 * v ^ 2 / (1728 * k ^ 5)) (6 * u / (1728 * k ^ 5)) u :=
    (((hasDerivAt_pow 2 u).const_mul 3).div_const (1728 * k ^ 5)).congr_deriv (by ring)
  have hdy : HasDerivAt (deriv y ∘ J) (deriv (deriv y) (J u) * (3 * u ^ 2 / (1728 * k ^ 5))) u :=
    hy2.hasDerivAt.comp u (hJ_deriv u)
  have hd2_u : deriv (deriv (y ∘ J)) u =
      (9 * J u ^ 2 / u ^ 2) * deriv (deriv y) (J u) + (2 / u) * deriv (y ∘ J) u := by
    rw [((hpre.mul hdy).congr_of_eventuallyEq hd1_nhds).deriv, hd1_u]
    simp only [J, Function.comp_apply]; field_simp [hc, hu]; ring
  exact ⟨hd1_u, hd2_u⟩

/-- Third differential resolvent (`\label{dif_equ3}`): under $J(u) = u^3 / (1728 k^5)$, the
second differential resolvent transforms into Gauss's hypergeometric differential equation
$J(1 - J) \frac{d^2 y}{dJ^2} + \left[\frac{2}{3} - \left(\frac{11}{60} - \frac{1}{60} + 1\right)
J\right] \frac{dy}{dJ} - \left(\frac{11}{60}\right)\left(-\frac{1}{60}\right) y = 0$. -/
theorem differential_resolvent_hypergeometric {y : ℂ → ℂ} {u k : ℂ} (hk : k ≠ 0) (hu : u ≠ 0)
    (hy1 : ∀ᶠ J0 in 𝓝 (u ^ 3 / (1728 * k ^ 5)), DifferentiableAt ℂ y J0)
    (hy2 : DifferentiableAt ℂ (deriv y) (u ^ 3 / (1728 * k ^ 5)))
    (hode : (1728 * k ^ 5 - u ^ 3) * deriv (deriv (fun v ↦ y (v ^ 3 / (1728 * k ^ 5)))) u -
      (3 / 2 : ℂ) * u ^ 2 * deriv (fun v ↦ y (v ^ 3 / (1728 * k ^ 5))) u +
      (11 / 400 : ℂ) * u * y (u ^ 3 / (1728 * k ^ 5)) = 0) :
    let J0 : ℂ := u ^ 3 / (1728 * k ^ 5)
    J0 * (1 - J0) * deriv (deriv y) J0 +
      ((2 / 3 : ℂ) - ((11 / 60 : ℂ) - 1 / 60 + 1) * J0) * deriv y J0 -
      (11 / 60 : ℂ) * (-1 / 60 : ℂ) * y J0 = 0 := by
  intro J0
  obtain ⟨hd1, hd2⟩ := chain_rule_H_to_J hk hu hy1 hy2
  have hc : (1728 * k ^ 5 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hk)
  have hJ0 : J0 ≠ 0 := div_ne_zero (pow_ne_zero 3 hu) hc
  have h_scaled : (u ^ 2 / (9 * 1728 * k ^ 5 * J0)) *
      ((1728 * k ^ 5 - u ^ 3) * deriv (deriv (y ∘ fun v ↦ v ^ 3 / (1728 * k ^ 5))) u -
        (3 / 2 : ℂ) * u ^ 2 * deriv (y ∘ fun v ↦ v ^ 3 / (1728 * k ^ 5)) u +
        (11 / 400 : ℂ) * u * y J0) = 0 := mul_eq_zero_of_right _ hode
  rw [hd2, hd1] at h_scaled
  refine Eq.trans ?_ h_scaled
  simp only [J0]; field_simp [hc, hu, hJ0]; ring

end DifferentialResolvents

/-! ### 2. Gaussian Hypergeometric Function (`ordinaryHypergeometric`) -/

section GaussianHypergeometric

/-- Term-by-term complex derivative of Mathlib's `ordinaryHypergeometric` (`₂F₁`) on the open
unit disk: $\frac{d}{dz} F(a, b, c; z) = \frac{a b}{c} F(a + 1, b + 1, c + 1; z)$. -/
theorem hasDerivAt_ordinaryHypergeometric {a b c z : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      ((a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z :=
  _root_.hasDerivAt_ordinaryHypergeometric a b hc hz

/-- Holomorphicity of `ordinaryHypergeometric a b c` on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_ordinaryHypergeometric {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    DifferentiableOn ℂ (ordinaryHypergeometric a b c) (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_ordinaryHypergeometric hc (mem_ball_zero_iff.mp hz)).differentiableAt
    |>.differentiableWithinAt

/-- Second complex derivative of `ordinaryHypergeometric a b c` on the open unit disk. -/
theorem hasDerivAt_deriv_ordinaryHypergeometric {a b c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric a b c))
      ((a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
        ordinaryHypergeometric (a + 2) (b + 2) (c + 2) z) z := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by convert hc (n + 1) using 1; push_cast; ring
  have heq : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
      fun w ↦ (a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact (hasDerivAt_ordinaryHypergeometric hc (mem_ball_zero_iff.mp hw)).deriv
  refine ((hasDerivAt_ordinaryHypergeometric hc1 hz).const_mul (a * b / c) |>.congr_of_eventuallyEq
    heq).congr_deriv (by ring_nf)

/-- Gauss's hypergeometric differential equation for Mathlib's `ordinaryHypergeometric` (`₂F₁`):
for `‖z‖ < 1` and `∀ n : ℕ, c + n ≠ 0`,
$z (1 - z) \frac{d^2 F}{dz^2} + (c - (a + b + 1) z) \frac{dF}{dz} - a b F = 0$. -/
theorem ordinaryHypergeometric_ode {a b c z : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric a b c)) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
      a * b * ordinaryHypergeometric a b c z = 0 :=
  _root_.ordinaryHypergeometric_ode a b hc hz

end GaussianHypergeometric

/-! ### 3. Kummer Solutions at $J = \infty$, Schwarz Ratio $s(J)$, and Möbius Solution $Y(J)$ -/

section KummerAndSchwarz

/-- First Kummer solution at $J = \infty$:
$z(J) = J^{-11/60} F\left(\frac{11}{60}, \frac{31}{60}, \frac{6}{5}; \frac{1}{J}\right)$. -/
noncomputable def icosahedralKummerZ (J : ℂ) : ℂ :=
  J ^ (-(11 : ℂ) / 60) *
    ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹

/-- Second Kummer solution at $J = \infty$:
$w(J) = J^{1/60} F\left(-\frac{1}{60}, \frac{19}{60}, \frac{4}{5}; \frac{1}{J}\right)$. -/
noncomputable def icosahedralKummerW (J : ℂ) : ℂ :=
  J ^ ((1 : ℂ) / 60) *
    ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹

/-- Schwarz's hypergeometric quotient (`\label{s}`):
$s(J) = \frac{F(11/60, 31/60, 6/5; J^{-1})}{J^{1/5} F(-1/60, 19/60, 4/5; J^{-1})}$. -/
noncomputable def schwarzRatio (J : ℂ) : ℂ :=
  ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹ /
    (J ^ ((1 : ℂ) / 5) *
      ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹)

/-- The Möbius-normalized icosahedral solution $Y(J) = \mathfrak{M}(s(J)) = 1728^{-1/5} s(J)$
solving $H^3 / (1728 f^5) = J$. -/
noncomputable def icosahedralHypergeomY (J : ℂ) : ℂ :=
  (1728 : ℂ) ^ (-(1 : ℂ) / 5) * schwarzRatio J

/-- On $J \neq 0$, `icosahedralKummerZ J / icosahedralKummerW J` equals `schwarzRatio J`. -/
theorem icosahedralKummerZ_div_icosahedralKummerW {J : ℂ} (hJ : J ≠ 0) :
    icosahedralKummerZ J / icosahedralKummerW J = schwarzRatio J := by
  dsimp only [icosahedralKummerZ, icosahedralKummerW, schwarzRatio]
  have hpow : J ^ (-(11 : ℂ) / 60) / J ^ ((1 : ℂ) / 60) = (J ^ ((1 : ℂ) / 5))⁻¹ := by
    rw [← Complex.cpow_sub _ _ hJ, ← Complex.cpow_neg]; congr 1; norm_num
  have h1 :
      (J ^ (-(11 : ℂ) / 60) *
        ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹) /
      (J ^ ((1 : ℂ) / 60) *
        ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹) =
      (J ^ (-(11 : ℂ) / 60) / J ^ ((1 : ℂ) / 60)) *
        (ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹ /
          ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹) := by ring
  rw [h1, hpow]; ring

private lemma kummer_infinity_ode {α aTilde bTilde cTilde a b c J : ℂ}
    (hJ1 : 1 < ‖J‖) (hJ_slit : J ∈ Complex.slitPlane) (hcTilde : ∀ n : ℕ, cTilde + n ≠ 0)
    (h_ind1 : α * (α - 1) + (a + b + 1) * α + a * b = 0)
    (h_ind2 : α * (α - 1) + c * α - aTilde * bTilde = 0)
    (h_ind3 : (a + b + 1) + cTilde + 2 * α - 2 = 0)
    (h_ind4 : 2 - 2 * α - c - (aTilde + bTilde + 1) = 0) :
    let y : ℂ → ℂ := fun z ↦ z ^ α * ordinaryHypergeometric aTilde bTilde cTilde z⁻¹
    J * (1 - J) * deriv (deriv y) J + (c - (a + b + 1) * J) * deriv y J - a * b * y J = 0 := by
  intro y
  let F : ℂ → ℂ := ordinaryHypergeometric aTilde bTilde cTilde
  let U : Set ℂ := Complex.slitPlane ∩ {z : ℂ | 1 < ‖z‖}
  have hU_open : IsOpen U :=
    Complex.isOpen_slitPlane.inter (isOpen_lt continuous_const continuous_norm)
  have hJU : J ∈ U := ⟨hJ_slit, hJ1⟩
  have hJ_ne : J ≠ 0 := Complex.slitPlane_ne_zero hJ_slit
  have hJ_inv_lt : ‖J⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hJ1
  have h2c : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  have h_cpow_inv2 : ∀ {z : ℂ} (hz : z ≠ 0) (β : ℂ), z ^ β * -(z ^ 2)⁻¹ = -z ^ (β - 2) :=
    fun hz β ↦ by rw [Complex.cpow_sub _ _ hz, h2c, Complex.cpow_natCast, div_eq_mul_inv]; ring
  have hd1_on : ∀ z ∈ U, deriv y z = α * z ^ (α - 1) * F z⁻¹ - z ^ (α - 2) * deriv F z⁻¹ := by
    intro z hz
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz.1
    have hz_inv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz.2
    have hmul := ((Complex.hasStrictDerivAt_cpow_const (c := α) hz.1).hasDerivAt).mul
      ((hasDerivAt_ordinaryHypergeometric (a := aTilde) (b := bTilde) hcTilde
        hz_inv).differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz_ne))
    have hdy : deriv y z =
        α * z ^ (α - 1) * (ordinaryHypergeometric aTilde bTilde cTilde ∘ Inv.inv) z +
        z ^ α * (deriv (ordinaryHypergeometric aTilde bTilde cTilde) z⁻¹ * -(z ^ 2)⁻¹) := hmul.deriv
    rw [hdy]
    calc α * z ^ (α - 1) * F z⁻¹ + z ^ α * (deriv F z⁻¹ * -(z ^ 2)⁻¹)
        = α * z ^ (α - 1) * F z⁻¹ + (z ^ α * -(z ^ 2)⁻¹) * deriv F z⁻¹ := by ring
      _ = α * z ^ (α - 1) * F z⁻¹ - z ^ (α - 2) * deriv F z⁻¹ := by rw [h_cpow_inv2 hz_ne]; ring
  have hd2_J : deriv (deriv y) J = α * (α - 1) * J ^ (α - 2) * F J⁻¹ +
      (2 - 2 * α) * J ^ (α - 3) * deriv F J⁻¹ + J ^ (α - 4) * deriv (deriv F) J⁻¹ := by
    have h_t1 :=
      (((Complex.hasStrictDerivAt_cpow_const (c := α - 1) hJ_slit).hasDerivAt).const_mul α).mul
        ((hasDerivAt_ordinaryHypergeometric (a := aTilde) (b := bTilde) hcTilde
          hJ_inv_lt).differentiableAt.hasDerivAt.comp J (hasDerivAt_inv hJ_ne))
    have h_t2 := ((Complex.hasStrictDerivAt_cpow_const (c := α - 2) hJ_slit).hasDerivAt).mul
      ((hasDerivAt_deriv_ordinaryHypergeometric (a := aTilde) (b := bTilde) hcTilde
        hJ_inv_lt).differentiableAt.hasDerivAt.comp J (hasDerivAt_inv hJ_ne))
    have heq_nhds : deriv y =ᶠ[𝓝 J]
        ((fun w ↦ α * w ^ (α - 1)) * ordinaryHypergeometric aTilde bTilde cTilde ∘ Inv.inv -
          (fun w ↦ w ^ (α - 2)) *
            deriv (ordinaryHypergeometric aTilde bTilde cTilde) ∘ Inv.inv) := by
      filter_upwards [hU_open.mem_nhds hJU] with z hz; exact hd1_on z hz
    rw [((h_t1.sub h_t2).congr_of_eventuallyEq heq_nhds).deriv]
    have h_e1 : α - 1 - 1 = α - 2 := by ring
    have h_e2 : α - 2 - 1 = α - 3 := by ring
    have h_e3 : α - 1 - 2 = α - 3 := by ring
    have h_e4 : α - 2 - 2 = α - 4 := by ring
    rw [h_e1, h_e2]
    calc α * ((α - 1) * J ^ (α - 2)) * F J⁻¹ +
          α * J ^ (α - 1) * (deriv F J⁻¹ * -(J ^ 2)⁻¹) -
          ((α - 2) * J ^ (α - 3) * deriv F J⁻¹ +
            J ^ (α - 2) * (deriv (deriv F) J⁻¹ * -(J ^ 2)⁻¹))
        = α * (α - 1) * J ^ (α - 2) * F J⁻¹ +
            (α * (J ^ (α - 1) * -(J ^ 2)⁻¹) - (α - 2) * J ^ (α - 3)) * deriv F J⁻¹ -
            (J ^ (α - 2) * -(J ^ 2)⁻¹) * deriv (deriv F) J⁻¹ := by ring
      _ = α * (α - 1) * J ^ (α - 2) * F J⁻¹ +
            (2 - 2 * α) * J ^ (α - 3) * deriv F J⁻¹ +
            J ^ (α - 4) * deriv (deriv F) J⁻¹ := by
          rw [h_cpow_inv2 hJ_ne (α - 1), h_cpow_inv2 hJ_ne (α - 2), h_e3, h_e4]; ring
  have h1_sub_Jinv : 1 - J⁻¹ ≠ 0 := by
    intro h0; have : J⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hJ_inv_lt; exact lt_irrefl 1 hJ_inv_lt
  have hF2 : deriv (deriv F) J⁻¹ =
      (-(cTilde - (aTilde + bTilde + 1) * J⁻¹) * deriv F J⁻¹ + aTilde * bTilde * F J⁻¹) /
        (J⁻¹ * (1 - J⁻¹)) := by
    rw [eq_div_iff (mul_ne_zero (inv_ne_zero hJ_ne) h1_sub_Jinv)]
    linear_combination ordinaryHypergeometric_ode hcTilde hJ_inv_lt
  have hpow2 : J ^ (2 : ℂ) = J ^ 2 := by rw [h2c, Complex.cpow_natCast]
  have h_pow0 : J ^ α = J ^ (α - 2) * J ^ 2 := by
    conv_lhs => rw [show α = (α - 2) + 2 by ring, Complex.cpow_add _ _ hJ_ne, hpow2]
  have h_pow1 : J ^ (α - 1) = J ^ (α - 2) * J := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Complex.cpow_add _ _ hJ_ne, Complex.cpow_one]
  have h_pow3 : J ^ (α - 3) = J ^ (α - 2) * J⁻¹ := by
    conv_lhs => rw [show α - 3 = (α - 2) - 1 by ring, Complex.cpow_sub _ _ hJ_ne, Complex.cpow_one,
      div_eq_mul_inv]
  have h_pow4 : J ^ (α - 4) = J ^ (α - 2) * (J⁻¹) ^ 2 := by
    conv_lhs => rw [show α - 4 = (α - 2) - 2 by ring, Complex.cpow_sub _ _ hJ_ne, hpow2,
      div_eq_mul_inv, ← inv_pow]
  rw [hd2_J, hd1_on J hJU]; dsimp only [y]
  rw [hF2, h_pow0, h_pow1, h_pow3, h_pow4]
  set P := J ^ (α - 2); set F0 := F J⁻¹; set F1 := deriv F J⁻¹
  have h1_sub_J : 1 - J ≠ 0 := by
    intro h0; have : J = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hJ1; exact lt_irrefl 1 hJ1
  have h1_sub_J' : -1 + J ≠ 0 := fun h0 ↦ h1_sub_J (by linear_combination -h0)
  have hJinv_eq : 1 - J⁻¹ = (-1 + J) * J⁻¹ := by field_simp [hJ_ne]; ring
  rw [hJinv_eq]
  have h_alg : J * (1 - J) * (α * (α - 1) * P * F0 + (2 - 2 * α) * (P * J⁻¹) * F1 +
        P * J⁻¹ ^ 2 * ((-(cTilde - (aTilde + bTilde + 1) * J⁻¹) * F1 + aTilde * bTilde * F0) /
          (J⁻¹ * ((-1 + J) * J⁻¹)))) +
      (c - (a + b + 1) * J) * (α * (P * J) * F0 - P * F1) - a * b * (P * J ^ 2 * F0) =
      P * J * F0 * ((α * (α - 1) + c * α - aTilde * bTilde) -
        J * (α * (α - 1) + (a + b + 1) * α + a * b)) +
      P * F1 * ((2 - 2 * α - c - (aTilde + bTilde + 1)) +
        J * ((a + b + 1) + cTilde + 2 * α - 2)) := by
    field_simp [hJ_ne, h1_sub_J, h1_sub_J']; ring
  rw [h_alg, h_ind1, h_ind2, h_ind3, h_ind4]; ring

/-- The first Kummer function `icosahedralKummerZ` solves Gauss's hypergeometric equation
`\label{dif_equ3}` with $(a, b, c) = (11/60, -1/60, 2/3)$ for $1 < \|J\|$ and
$J \in \mathrm{slitPlane}$. -/
theorem icosahedralKummerZ_ode {J : ℂ} (hJ1 : 1 < ‖J‖) (hJ_slit : J ∈ Complex.slitPlane) :
    J * (1 - J) * deriv (deriv icosahedralKummerZ) J +
      ((2 / 3 : ℂ) - ((11 / 60 : ℂ) - 1 / 60 + 1) * J) * deriv icosahedralKummerZ J -
      (11 / 60 : ℂ) * (-1 / 60 : ℂ) * icosahedralKummerZ J = 0 := by
  have hc : ∀ n : ℕ, ((6 : ℂ) / 5) + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := kummer_infinity_ode (α := -(11 : ℂ) / 60) (aTilde := (11 : ℂ) / 60)
    (bTilde := (31 : ℂ) / 60) (cTilde := (6 : ℂ) / 5) (a := (11 : ℂ) / 60)
    (b := -(1 : ℂ) / 60) (c := (2 : ℂ) / 3) hJ1 hJ_slit hc
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change J * (1 - J) * deriv (deriv icosahedralKummerZ) J +
      ((2 / 3 : ℂ) - ((11 : ℂ) / 60 + -(1 : ℂ) / 60 + 1) * J) * deriv icosahedralKummerZ J -
      (11 / 60 : ℂ) * (-1 / 60 : ℂ) * icosahedralKummerZ J = 0 at h
  linear_combination h

/-- The second Kummer function `icosahedralKummerW` solves Gauss's hypergeometric equation
`\label{dif_equ3}` with $(a, b, c) = (11/60, -1/60, 2/3)$ for $1 < \|J\|$ and
$J \in \mathrm{slitPlane}$. -/
theorem icosahedralKummerW_ode {J : ℂ} (hJ1 : 1 < ‖J‖) (hJ_slit : J ∈ Complex.slitPlane) :
    J * (1 - J) * deriv (deriv icosahedralKummerW) J +
      ((2 / 3 : ℂ) - ((11 / 60 : ℂ) - 1 / 60 + 1) * J) * deriv icosahedralKummerW J -
      (11 / 60 : ℂ) * (-1 / 60 : ℂ) * icosahedralKummerW J = 0 := by
  have hc : ∀ n : ℕ, ((4 : ℂ) / 5) + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := kummer_infinity_ode (α := (1 : ℂ) / 60) (aTilde := -(1 : ℂ) / 60)
    (bTilde := (19 : ℂ) / 60) (cTilde := (4 : ℂ) / 5) (a := (11 : ℂ) / 60)
    (b := -(1 : ℂ) / 60) (c := (2 : ℂ) / 3) hJ1 hJ_slit hc
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change J * (1 - J) * deriv (deriv icosahedralKummerW) J +
      ((2 / 3 : ℂ) - ((11 : ℂ) / 60 + -(1 : ℂ) / 60 + 1) * J) * deriv icosahedralKummerW J -
      (11 / 60 : ℂ) * (-1 / 60 : ℂ) * icosahedralKummerW J = 0 at h
  linear_combination h

/-- Boundary behavior $s(\infty) = 0$ from Table `\label{threeps}`: as $\|J\| \to \infty$,
`schwarzRatio J → 0`. -/
theorem tendsto_schwarzRatio_cobounded :
    Tendsto schwarzRatio (Bornology.cobounded ℂ) (𝓝 0) := by
  have h_gt_norm : ∀ R : ℝ, {J : ℂ | R < ‖J‖} ∈ Bornology.cobounded ℂ :=
    fun R ↦ (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (Filter.eventually_gt_atTop R)
  have h_inv_zero : Tendsto (fun J : ℂ ↦ J⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h_gt_norm ε⁻¹] with J hJ
    rw [dist_zero_right, norm_inv]; exact inv_lt_of_inv_lt₀ hε hJ
  have hF_lim : ∀ {a b c : ℂ}, (0 < c.re) →
      Tendsto (fun J : ℂ ↦ ordinaryHypergeometric a b c J⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    intro a b c hcre
    have hc : ∀ n : ℕ, c + n ≠ 0 := fun n h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h :=
      ((hasDerivAt_ordinaryHypergeometric (a := a) (b := b) hc (by simp)).continuousAt.tendsto).comp
        h_inv_zero
    rwa [ordinaryHypergeometric_zero] at h
  have h_pow_inv : Tendsto (fun J : ℂ ↦ (J ^ ((1 : ℂ) / 5))⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Filter.inter_mem (h_gt_norm 1) (h_gt_norm (ε⁻¹ ^ (5 : ℝ)))] with J hJ
    simp only [dist_zero_right, norm_norm, norm_inv]
    have hJ0 : J ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hJ.1)
    rw [Complex.norm_cpow_of_ne_zero hJ0]
    have hre : ((1 : ℂ) / 5).re = (1 / 5 : ℝ) := by norm_num
    have him : ((1 : ℂ) / 5).im = 0 := by norm_num
    rw [hre, him]
    simp only [mul_zero, Real.exp_zero, div_one]
    have h_gt : ε⁻¹ < ‖J‖ ^ (1 / 5 : ℝ) := by
      calc ε⁻¹ = (ε⁻¹ ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_mul (inv_nonneg.mpr hε.le)]; norm_num
        _ < ‖J‖ ^ (1 / 5 : ℝ) := Real.rpow_lt_rpow (by positivity) hJ.2 (by norm_num)
    exact inv_lt_of_inv_lt₀ hε h_gt
  have h_comb : Tendsto (fun J : ℂ ↦
      (ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹ /
        ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹) *
        (J ^ ((1 : ℂ) / 5))⁻¹)
      (Bornology.cobounded ℂ) (𝓝 ((1 / 1) * 0)) :=
    ((hF_lim (by norm_num)).div (hF_lim (by norm_num)) one_ne_zero).mul h_pow_inv
  rw [div_one, one_mul] at h_comb
  refine h_comb.congr fun J ↦ ?_
  dsimp only [schwarzRatio]; ring

/-- Boundary behavior $Y(\infty) = 0$ from Table `\label{threeps}`: as $\|J\| \to \infty$,
`icosahedralHypergeomY J → 0`. -/
theorem tendsto_icosahedralHypergeomY_cobounded :
    Tendsto icosahedralHypergeomY (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := tendsto_schwarzRatio_cobounded.const_mul ((1728 : ℂ) ^ (-(1 : ℂ) / 5))
  rw [mul_zero] at h; exact h

end KummerAndSchwarz

/-! ### 4. Vidunas's Rational Pullback $\varphi_1(x)$ and Algebraic Hypergeometric Identities -/

section VidunasIdentities

/-- Denominator polynomial $Q(x) = 1 - 228 x + 494 x^2 + 228 x^3 + x^4$ in Vidunas's rational
transformation. -/
def vidunasQ (x : ℂ) : ℂ := 1 - 228 * x + 494 * x ^ 2 + 228 * x ^ 3 + x ^ 4

/-- Quadratic factor $R(x) = 1 + 11 x - x^2$ in Vidunas's algebraic hypergeometric identity
`\label{iden7}`. -/
def vidunasR (x : ℂ) : ℂ := 1 + 11 * x - x ^ 2

/-- Sextic polynomial $U(x) = 1 + 522 x - 10005 x^2 - 10005 x^4 - 522 x^5 + x^6$ satisfying
$Q(x)^3 - 1728 x (x^2 - 11 x - 1)^5 = U(x)^2$. -/
def vidunasU (x : ℂ) : ℂ := 1 + 522 * x - 10005 * x ^ 2 - 10005 * x ^ 4 - 522 * x ^ 5 + x ^ 6

/-- Vidunas's degree-12 rational pullback function (`\label{fi}`):
$\varphi_1(x) = \frac{1728 x (x^2 - 11 x - 1)^5}{(1 - 228 x + 494 x^2 + 228 x^3 + x^4)^3}$. -/
noncomputable def vidunasPhi1 (x : ℂ) : ℂ :=
  1728 * x * (x ^ 2 - 11 * x - 1) ^ 5 / vidunasQ x ^ 3

/-- At $x = 0$, $\varphi_1(0) = 0$. -/
@[simp]
theorem vidunasPhi1_zero : vidunasPhi1 0 = 0 := by simp [vidunasPhi1]

/-- Exact polynomial syzygy $Q(x)^3 - 1728 x (x^2 - 11 x - 1)^5 = U(x)^2$ underlying
$1 - \varphi_1(x) = U(x)^2 / Q(x)^3$. -/
theorem vidunas_poly_identity (x : ℂ) :
    vidunasQ x ^ 3 - 1728 * x * (x ^ 2 - 11 * x - 1) ^ 5 = vidunasU x ^ 2 := by
  dsimp only [vidunasQ, vidunasU]; ring

/-- Exact evaluation $\varphi_1(i) = 1$ (`main.tex`, line 198). -/
theorem vidunasPhi1_I : vidunasPhi1 Complex.I = 1 := by
  have hQ : vidunasQ Complex.I ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [vidunasQ] at hre; norm_num at hre
  rw [vidunasPhi1, div_eq_one_iff_eq (pow_ne_zero 3 hQ)]
  simp only [vidunasQ]; ring_nf; simp [Complex.I_sq]; ring

/-- Exact evaluation $Q(i)^3 / R(i)^5 = -1728 i$ (`main.tex`, lines 200–201). -/
theorem vidunas_value_at_I :
    vidunasQ Complex.I ^ 3 / vidunasR Complex.I ^ 5 = -1728 * Complex.I := by
  have hR : vidunasR Complex.I ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [vidunasR] at hre
  rw [div_eq_iff (pow_ne_zero 5 hR)]
  simp only [vidunasQ, vidunasR]; ring_nf; simp [Complex.I_sq]; ring

private def vidunasP2 (x : ℂ) : ℂ :=
  (x ^ 2 - 11 * x - 1) * vidunasU x ^ 3 * vidunasQ x ^ 2

private def vidunasP1 (a b c x : ℂ) : ℂ :=
  -vidunasQ x * (c * vidunasQ x ^ 3 - (a + b + 1) * (1728 * x * (x ^ 2 - 11 * x - 1) ^ 5)) *
      vidunasU x ^ 2 -
    x * vidunasQ x * vidunasU x ^ 2 *
      ((4 * (2 * x - 11) * vidunasU x +
        (x ^ 2 - 11 * x - 1) * (522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5)) *
        vidunasQ x -
        4 * (x ^ 2 - 11 * x - 1) * vidunasU x * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3))

private def vidunasP0 (a b x : ℂ) : ℂ :=
  -1728 * a * b * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x ^ 3

private lemma vidunas_first_deriv_poly (x : ℂ) :
    ((x ^ 2 - 11 * x - 1) ^ 5 + 5 * x * (x ^ 2 - 11 * x - 1) ^ 4 * (2 * x - 11)) * vidunasQ x -
      3 * (x * (x ^ 2 - 11 * x - 1) ^ 5) * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3) =
      -(x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x := by
  dsimp only [vidunasQ, vidunasU]; ring

private lemma hasDerivAt_poly6 {f : ℂ → ℂ} {d : ℂ} (c0 c1 c2 c3 c4 c5 c6 x : ℂ)
    (hf : ∀ v, f v = c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4 + c5 * v ^ 5 + c6 * v ^ 6)
    (hd : d = c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 + 6 * c6 * x ^ 5) :
    HasDerivAt f d x := by
  have h1 := ((((((hasDerivAt_const x c0).add ((hasDerivAt_id x).const_mul c1)).add
    ((hasDerivAt_pow 2 x).const_mul c2)).add ((hasDerivAt_pow 3 x).const_mul c3)).add
    ((hasDerivAt_pow 4 x).const_mul c4)).add ((hasDerivAt_pow 5 x).const_mul c5)).add
    ((hasDerivAt_pow 6 x).const_mul c6)
  have heq : (fun v : ℂ ↦ c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 +
      c4 * v ^ 4 + c5 * v ^ 5 + c6 * v ^ 6) =ᶠ[𝓝 x] f :=
    Filter.EventuallyEq.of_eq (funext fun v ↦ (hf v).symm)
  exact (h1.congr_of_eventuallyEq heq.symm).congr_deriv (by simp [hd]; ring)

private lemma hasDerivAt_vidunasQ (x : ℂ) :
    HasDerivAt vidunasQ (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3) x :=
  hasDerivAt_poly6 1 (-228) 494 228 1 0 0 x (fun v ↦ by simp [vidunasQ]; ring) (by ring)

private lemma hasDerivAt_vidunasQ' (x : ℂ) :
    HasDerivAt (fun v : ℂ ↦ -228 + 988 * v + 684 * v ^ 2 + 4 * v ^ 3)
      (988 + 1368 * x + 12 * x ^ 2) x :=
  hasDerivAt_poly6 (-228) 988 684 4 0 0 0 x (fun _ ↦ by ring) (by ring)

private lemma hasDerivAt_vidunasR (x : ℂ) : HasDerivAt vidunasR (11 - 2 * x) x :=
  hasDerivAt_poly6 1 11 (-1) 0 0 0 0 x (fun v ↦ by simp [vidunasR]; ring) (by ring)

private lemma hasDerivAt_vidunasR' (x : ℂ) : HasDerivAt (fun v : ℂ ↦ 11 - 2 * v) (-2) x :=
  hasDerivAt_poly6 11 (-2) 0 0 0 0 0 x (fun _ ↦ by ring) (by ring)

private lemma hasDerivAt_vidunasU (x : ℂ) :
    HasDerivAt vidunasU (522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5) x :=
  hasDerivAt_poly6 1 522 (-10005) 0 (-10005) (-522) 1 x (fun v ↦ by simp [vidunasU]; ring) (by ring)

private lemma hasDerivAt_vidunasPhi1 {x : ℂ} (hQ : vidunasQ x ≠ 0) :
    HasDerivAt vidunasPhi1
      (-1728 * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x / vidunasQ x ^ 4) x := by
  let A := x ^ 2 - 11 * x - 1
  have hA : HasDerivAt (fun v : ℂ ↦ v ^ 2 - 11 * v - 1) (2 * x - 11) x :=
    (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 11)).sub_const 1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun v ↦ 1728 * v * (v ^ 2 - 11 * v - 1) ^ 5)
      (1728 * (A ^ 5 + 5 * x * A ^ 4 * (2 * x - 11))) x :=
    (((hasDerivAt_id x).const_mul 1728).mul (hA.pow 5)).congr_deriv
      (by simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]; dsimp only [A]; ring)
  have hden : HasDerivAt (fun v ↦ vidunasQ v ^ 3)
      (3 * vidunasQ x ^ 2 * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3)) x :=
    ((hasDerivAt_vidunasQ x).pow 3).congr_deriv (by ring)
  refine (hnum.div hden (pow_ne_zero 3 hQ)).congr_deriv ?_
  have hpoly := vidunas_first_deriv_poly x
  dsimp only [A]
  calc (1728 * ((x ^ 2 - 11 * x - 1) ^ 5 + 5 * x * (x ^ 2 - 11 * x - 1) ^ 4 * (2 * x - 11)) *
          vidunasQ x ^ 3 -
        1728 * x * (x ^ 2 - 11 * x - 1) ^ 5 *
          (3 * vidunasQ x ^ 2 * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3))) /
        (vidunasQ x ^ 3) ^ 2
      = (1728 * vidunasQ x ^ 2 *
          (((x ^ 2 - 11 * x - 1) ^ 5 + 5 * x * (x ^ 2 - 11 * x - 1) ^ 4 * (2 * x - 11)) *
            vidunasQ x -
           3 * (x * (x ^ 2 - 11 * x - 1) ^ 5) * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3))) /
          (vidunasQ x ^ 2 * vidunasQ x ^ 4) := by ring
    _ = (1728 * vidunasQ x ^ 2 * (-(x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x)) /
          (vidunasQ x ^ 2 * vidunasQ x ^ 4) := by rw [hpoly]
    _ = -1728 * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x / vidunasQ x ^ 4 := by
          have hQ2 : vidunasQ x ^ 2 ≠ 0 := pow_ne_zero 2 hQ; field_simp [hQ2]

private lemma hasDerivAt_deriv_vidunasPhi1 {x : ℂ} (hQ : vidunasQ x ≠ 0) :
    let Q := vidunasQ x
    let Q' := -228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3
    let U := vidunasU x
    let U' := 522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5
    let A := x ^ 2 - 11 * x - 1
    HasDerivAt (deriv vidunasPhi1)
      (-1728 * A ^ 3 * ((4 * (2 * x - 11) * U + A * U') * Q - 4 * A * U * Q') / Q ^ 5) x := by
  intro Q Q' U U' A
  have heq : (fun v ↦ -1728 * (v ^ 2 - 11 * v - 1) ^ 4 * vidunasU v / vidunasQ v ^ 4) =ᶠ[𝓝 x]
      deriv vidunasPhi1 := by
    filter_upwards [(hasDerivAt_vidunasQ x).continuousAt.eventually_ne hQ] with v hv
    exact (hasDerivAt_vidunasPhi1 hv).deriv.symm
  have hA : HasDerivAt (fun v : ℂ ↦ v ^ 2 - 11 * v - 1) (2 * x - 11) x :=
    (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 11)).sub_const 1).congr_deriv (by ring)
  have h_top : HasDerivAt (fun v : ℂ ↦ -1728 * (v ^ 2 - 11 * v - 1) ^ 4 * vidunasU v)
      (-1728 * (4 * A ^ 3 * (2 * x - 11) * U + A ^ 4 * U')) x :=
    (((hA.pow 4).const_mul (-1728)).mul (hasDerivAt_vidunasU x)).congr_deriv
      (by simp only [Pi.pow_apply]; dsimp only [A, U, U']; ring)
  have h_bot : HasDerivAt (fun v : ℂ ↦ vidunasQ v ^ 4) (4 * Q ^ 3 * Q') x :=
    ((hasDerivAt_vidunasQ x).pow 4).congr_deriv (by dsimp only [Q, Q']; ring)
  refine ((h_top.div h_bot (pow_ne_zero 4 hQ)).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  dsimp only [Q, Q', U, U', A]; field_simp [hQ]; ring

/-- Regular-singular ODE uniqueness on an open disk centered at `0`: if two holomorphic functions
on `Metric.ball 0 r` agree at `0` and both solve $x p_2(x) y'' + p_1(x) y' + p_0(x) y = 0$
where $n p_2(0) + p_1(0) \neq 0$ for all $n \in \mathbb{N}$, then they agree identically on
`Metric.ball 0 r`. -/
theorem eqOn_ball_of_regular_singular_ode {r : ℝ} (hr : 0 < r)
    {f g p2 p1 p0 : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hp2 : DifferentiableOn ℂ p2 (Metric.ball 0 r))
    (hp1 : DifferentiableOn ℂ p1 (Metric.ball 0 r))
    (hp0 : DifferentiableOn ℂ p0 (Metric.ball 0 r))
    (h0 : f 0 = g 0)
    (hind : ∀ n : ℕ, (n : ℂ) * p2 0 + p1 0 ≠ 0)
    (hode_f : ∀ x ∈ Metric.ball 0 r,
      x * p2 x * deriv (deriv f) x + p1 x * deriv f x + p0 x * f x = 0)
    (hode_g : ∀ x ∈ Metric.ball 0 r,
      x * p2 x * deriv (deriv g) x + p1 x * deriv g x + p0 x * g x = 0) :
    Set.EqOn f g (Metric.ball 0 r) := by
  let h : ℂ → ℂ := fun x ↦ f x - g x
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 r) := hf.sub hg
  have hh1_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 r) :=
    hh_diff.deriv Metric.isOpen_ball
  have hh2_diff : DifferentiableOn ℂ (deriv (deriv h)) (Metric.ball 0 r) :=
    hh1_diff.deriv Metric.isOpen_ball
  have h_ode : ∀ x ∈ Metric.ball 0 r,
      x * p2 x * deriv (deriv h) x + p1 x * deriv h x + p0 x * h x = 0 := by
    intro x hx
    have h_open := Metric.isOpen_ball.mem_nhds hx
    have hfx := (hf x hx).differentiableAt h_open
    have hgx := (hg x hx).differentiableAt h_open
    have hf1x := ((hf.deriv Metric.isOpen_ball) x hx).differentiableAt h_open
    have hg1x := ((hg.deriv Metric.isOpen_ball) x hx).differentiableAt h_open
    have hd1_eq : deriv h =ᶠ[𝓝 x] deriv f - deriv g := by
      filter_upwards [h_open] with v hv
      exact deriv_sub ((hf v hv).differentiableAt (Metric.isOpen_ball.mem_nhds hv))
        ((hg v hv).differentiableAt (Metric.isOpen_ball.mem_nhds hv))
    have hd2_eq : deriv (deriv h) x = deriv (deriv f - deriv g) x := hd1_eq.deriv_eq
    rw [hd2_eq, deriv_sub hf1x hg1x]
    change x * p2 x * (deriv (deriv f) x - deriv (deriv g) x) +
      p1 x * deriv (f - g) x + p0 x * (f x - g x) = 0
    rw [deriv_sub hfx hgx]; linear_combination hode_f x hx - hode_g x hx
  let q2 : ℂ → ℂ := fun x ↦ x * p2 x
  have h_ball_nhds : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hq2_ana : AnalyticAt ℂ q2 0 := (differentiableOn_id.mul hp2).analyticAt h_ball_nhds
  have hp1_ana : AnalyticAt ℂ p1 0 := hp1.analyticAt h_ball_nhds
  have hp0_ana : AnalyticAt ℂ p0 0 := hp0.analyticAt h_ball_nhds
  have hh_ana : AnalyticAt ℂ h 0 := hh_diff.analyticAt h_ball_nhds
  have hh1_ana : AnalyticAt ℂ (deriv h) 0 := hh1_diff.analyticAt h_ball_nhds
  have hh2_ana : AnalyticAt ℂ (deriv (deriv h)) 0 := hh2_diff.analyticAt h_ball_nhds
  have h_iter : ∀ m : ℕ, iteratedDeriv m h 0 = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | n
      · rw [iteratedDeriv_zero]; exact sub_eq_zero.mpr h0
      · have h_ev0 : (q2 * deriv (deriv h) + p1 * deriv h + p0 * h) =ᶠ[𝓝 0] 0 := by
          filter_upwards [h_ball_nhds] with x hx; exact h_ode x hx
        have h_it_zero : iteratedDeriv n (q2 * deriv (deriv h) + p1 * deriv h + p0 * h) 0 = 0 := by
          rw [h_ev0.iteratedDeriv_eq]; simp
        have hcd_q2 := hq2_ana.contDiffAt (n := n); have hcd_p1 := hp1_ana.contDiffAt (n := n)
        have hcd_p0 := hp0_ana.contDiffAt (n := n); have hcd_h0 := hh_ana.contDiffAt (n := n)
        have hcd_h1 := hh1_ana.contDiffAt (n := n); have hcd_h2 := hh2_ana.contDiffAt (n := n)
        have h_add_it : iteratedDeriv n (q2 * deriv (deriv h) + p1 * deriv h + p0 * h) 0 =
            iteratedDeriv n (q2 * deriv (deriv h)) 0 + iteratedDeriv n (p1 * deriv h) 0 +
              iteratedDeriv n (p0 * h) 0 := by
          calc iteratedDeriv n ((q2 * deriv (deriv h) + p1 * deriv h) + p0 * h) 0
              = iteratedDeriv n (q2 * deriv (deriv h) + p1 * deriv h) 0 +
                  iteratedDeriv n (p0 * h) 0 :=
                iteratedDeriv_add ((hcd_q2.mul hcd_h2).add (hcd_p1.mul hcd_h1)) (hcd_p0.mul hcd_h0)
            _ = iteratedDeriv n (q2 * deriv (deriv h)) 0 + iteratedDeriv n (p1 * deriv h) 0 +
                  iteratedDeriv n (p0 * h) 0 :=
                congrArg (· + iteratedDeriv n (p0 * h) 0)
                  (iteratedDeriv_add (hcd_q2.mul hcd_h2) (hcd_p1.mul hcd_h1))
        have h_term_q2 : iteratedDeriv n (q2 * deriv (deriv h)) 0 =
            (n : ℂ) * p2 0 * iteratedDeriv (n + 1) h 0 := by
          rw [iteratedDeriv_mul hcd_q2 hcd_h2]
          rcases n with _ | m
          · simp [q2]
          · rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have h_i1 : iteratedDeriv 1 q2 0 = p2 0 := by
              rw [iteratedDeriv_one]
              exact (((hasDerivAt_id (0 : ℂ)).mul
                ((hp2 0 (Metric.mem_ball_self hr)).differentiableAt
                  h_ball_nhds).hasDerivAt).congr_deriv (by simp)).deriv
            have h_rest : ∑ i ∈ Finset.range m, ((m + 1).choose (i + 2) : ℂ) *
                iteratedDeriv (i + 2) q2 0 *
                iteratedDeriv (m + 1 - (i + 2)) (deriv (deriv h)) 0 = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have := Finset.mem_range.mp hi
                rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
                  ih (m + 1 - (i + 2) + 1 + 1) (by omega), mul_zero]
            have h_s1 : iteratedDeriv (m + 1 - 1) (deriv (deriv h)) 0 =
                iteratedDeriv (m + 1 + 1) h 0 := by
              rw [show m + 1 - 1 = m by omega, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
            rw [h_rest, h_i1, h_s1]; simp [q2, Nat.choose_one_right]
        have h_term_p1 : iteratedDeriv n (p1 * deriv h) 0 = p1 0 * iteratedDeriv (n + 1) h 0 := by
          rw [iteratedDeriv_mul hcd_p1 hcd_h1, Finset.sum_range_succ']
          have h_rest : ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p1 0 *
              iteratedDeriv (n - (i + 1)) (deriv h) 0 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have := Finset.mem_range.mp hi
              rw [← iteratedDeriv_succ', ih (n - (i + 1) + 1) (by omega), mul_zero]
          rw [h_rest, zero_add]; simp [← iteratedDeriv_succ']
        have h_term_p0 : iteratedDeriv n (p0 * h) 0 = 0 := by
          rw [iteratedDeriv_mul hcd_p0 hcd_h0]
          exact Finset.sum_eq_zero fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [ih (n - i) (by omega), mul_zero]
        rw [h_add_it, h_term_q2, h_term_p1, h_term_p0] at h_it_zero
        exact (mul_eq_zero.mp (by linear_combination h_it_zero :
          ((n : ℂ) * p2 0 + p1 0) * iteratedDeriv (n + 1) h 0 = 0)).resolve_left (hind n)
  let R : NNReal := ⟨r / 2, by positivity⟩
  have hR_pos : (0 : NNReal) < R := Subtype.mk_lt_mk.mpr (by positivity)
  have hR_lt : (R : ℝ) < r := by change r / 2 < r; linarith
  have hP := (hh_diff.mono (Metric.closedBall_subset_ball hR_lt)).hasFPowerSeriesOnBall hR_pos
  have hh_ev0 : h =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hP.r_pos] with z hz
    rw [← zero_add z, hP.sum hz, FormalMultilinearSeries.sum]
    have hzero : (fun m ↦ cauchyPowerSeries h 0 R m fun _ ↦ z) = 0 := by
      ext m
      have hfm := hP.factorial_smul 1 m
      rw [← iteratedDeriv_eq_iteratedFDeriv, h_iter m, nsmul_eq_mul, mul_eq_zero] at hfm
      have hp0 : cauchyPowerSeries h 0 R m (fun _ ↦ (1 : ℂ)) = 0 :=
        hfm.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      have hzm : (fun _ : Fin m ↦ z) = fun _ ↦ z • (1 : ℂ) := by ext; simp
      rw [hzm, (cauchyPowerSeries h 0 R m).map_smul_univ, hp0, smul_zero]; rfl
    rw [hzero]; exact tsum_zero
  have hh_zero_on : Set.EqOn h 0 (Metric.ball 0 r) :=
    (hh_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hh_ev0
  exact fun x hx ↦ sub_eq_zero.mp (hh_zero_on hx)

private lemma hypergeom_pullback_vidunasPhi1_ode {a b c x : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hphi : ‖vidunasPhi1 x‖ < 1)
    (hQ : vidunasQ x ≠ 0) (hX : x ^ 2 - 11 * x - 1 ≠ 0) :
    let y : ℂ → ℂ := fun w ↦ ordinaryHypergeometric a b c (vidunasPhi1 w)
    x * vidunasP2 x * deriv (deriv y) x +
      vidunasP1 a b c x * deriv y x +
      vidunasP0 a b x * y x = 0 := by
  intro y
  let F : ℂ → ℂ := ordinaryHypergeometric a b c
  have hU_nhds : {w : ℂ | vidunasQ w ≠ 0 ∧ ‖vidunasPhi1 w‖ < 1} ∈ 𝓝 x :=
    ((hasDerivAt_vidunasQ x).continuousAt.eventually_ne hQ).and
      ((hasDerivAt_vidunasPhi1 hQ).continuousAt.norm.eventually_lt_const hphi)
  have hd1_on : ∀ w, vidunasQ w ≠ 0 → ‖vidunasPhi1 w‖ < 1 →
      deriv y w = deriv (ordinaryHypergeometric a b c) (vidunasPhi1 w) * deriv vidunasPhi1 w := by
    intro w hQw hphiw; dsimp only [y]
    have hd := ((hasDerivAt_ordinaryHypergeometric (a := a) (b := b) hc hphiw).differentiableAt
      |>.hasDerivAt.comp w (hasDerivAt_vidunasPhi1 hQw)).deriv
    rwa [← (hasDerivAt_vidunasPhi1 hQw).deriv] at hd
  have hd1_x : deriv y x = deriv F (vidunasPhi1 x) * deriv vidunasPhi1 x := hd1_on x hQ hphi
  have hd2_x : deriv (deriv y) x =
      deriv (deriv F) (vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 +
        deriv F (vidunasPhi1 x) * deriv (deriv vidunasPhi1) x := by
    have hcomp1 :=
      (hasDerivAt_deriv_ordinaryHypergeometric (a := a) (b := b) hc hphi).differentiableAt
        |>.hasDerivAt.comp x (hasDerivAt_vidunasPhi1 hQ).differentiableAt.hasDerivAt
    have heq : deriv y =ᶠ[𝓝 x]
        deriv (ordinaryHypergeometric a b c) ∘ vidunasPhi1 * deriv vidunasPhi1 := by
      filter_upwards [hU_nhds] with w ⟨hQw, hphiw⟩; exact hd1_on w hQw hphiw
    rw [((hcomp1.mul (hasDerivAt_deriv_vidunasPhi1 hQ)).congr_of_eventuallyEq heq).deriv,
      (hasDerivAt_deriv_vidunasPhi1 hQ).deriv]
    dsimp only [F, Function.comp_apply]; ring
  have hF_ode := ordinaryHypergeometric_ode (a := a) (b := b) hc hphi
  have hphi1_val := (hasDerivAt_vidunasPhi1 hQ).deriv
  have hphi2_val := (hasDerivAt_deriv_vidunasPhi1 hQ).deriv
  have h1_sub_phi : 1 - vidunasPhi1 x = vidunasU x ^ 2 / vidunasQ x ^ 3 := by
    dsimp only [vidunasPhi1]; rw [one_sub_div (pow_ne_zero 3 hQ), vidunas_poly_identity]
  have h_pull : vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv vidunasPhi1 x * deriv (deriv y) x +
      ((c - (a + b + 1) * vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 -
        vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv (deriv vidunasPhi1) x) * deriv y x -
      a * b * deriv vidunasPhi1 x ^ 3 * y x = 0 := by
    rw [hd2_x, hd1_x]
    calc vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv vidunasPhi1 x *
          (deriv (deriv F) (vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 +
            deriv F (vidunasPhi1 x) * deriv (deriv vidunasPhi1) x) +
          ((c - (a + b + 1) * vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 -
            vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv (deriv vidunasPhi1) x) *
            (deriv F (vidunasPhi1 x) * deriv vidunasPhi1 x) -
          a * b * deriv vidunasPhi1 x ^ 3 * F (vidunasPhi1 x)
        = deriv vidunasPhi1 x ^ 3 *
            (vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv (deriv F) (vidunasPhi1 x) +
              (c - (a + b + 1) * vidunasPhi1 x) * deriv F (vidunasPhi1 x) -
              a * b * F (vidunasPhi1 x)) := by ring
      _ = 0 := by rw [hF_ode, mul_zero]
  let s := -(vidunasQ x ^ 12 / (1728 ^ 2 * (x ^ 2 - 11 * x - 1) ^ 8))
  have hs_pull : s * (vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv vidunasPhi1 x) *
      deriv (deriv y) x +
      s * ((c - (a + b + 1) * vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 -
        vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv (deriv vidunasPhi1) x) * deriv y x +
      s * (-a * b * deriv vidunasPhi1 x ^ 3) * y x = 0 := by linear_combination s * h_pull
  have hX' : -1 - x * 11 + x ^ 2 ≠ 0 := by convert hX using 1; ring
  have hc2 : x * vidunasP2 x = s * (vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv vidunasPhi1 x) := by
    dsimp only [s]; rw [h1_sub_phi, hphi1_val]; dsimp only [vidunasP2, vidunasPhi1]
    field_simp [hQ, hX, hX']
  have hc1 : vidunasP1 a b c x =
      s * ((c - (a + b + 1) * vidunasPhi1 x) * deriv vidunasPhi1 x ^ 2 -
        vidunasPhi1 x * (1 - vidunasPhi1 x) * deriv (deriv vidunasPhi1) x) := by
    apply mul_right_cancel₀ (pow_ne_zero 8 hX)
    dsimp only [s]; rw [h1_sub_phi, hphi1_val, hphi2_val]; dsimp only [vidunasP1, vidunasPhi1]
    field_simp [hQ]; ring
  have hc0 : vidunasP0 a b x = s * (-a * b * deriv vidunasPhi1 x ^ 3) := by
    dsimp only [s]; rw [hphi1_val]; dsimp only [vidunasP0]; field_simp [hQ, hX, hX']
  rw [hc2, hc1, hc0]; exact hs_pull

private lemma vidunas_rhs7_ode {x : ℂ} (hQ : vidunasQ x ∈ Complex.slitPlane) (hR : vidunasR x ≠ 0) :
    let y : ℂ → ℂ := fun w ↦ vidunasQ w ^ ((11 : ℂ) / 20) / vidunasR w
    x * vidunasP2 x * deriv (deriv y) x +
      vidunasP1 (11 / 60) (31 / 60) (6 / 5) x * deriv y x +
      vidunasP0 (11 / 60) (31 / 60) x * y x = 0 := by
  intro y
  let Q' : ℂ → ℂ := fun v ↦ -228 + 988 * v + 684 * v ^ 2 + 4 * v ^ 3
  let R' : ℂ → ℂ := fun v ↦ 11 - 2 * v
  let L : ℂ → ℂ := fun v ↦ ((11 : ℂ) / 20) * (Q' v / vidunasQ v) - R' v / vidunasR v
  have hQ_ne : vidunasQ x ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hU_nhds : {w : ℂ | vidunasQ w ∈ Complex.slitPlane ∧ vidunasR w ≠ 0} ∈ 𝓝 x :=
    ((hasDerivAt_vidunasQ x).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hQ)).and
      ((hasDerivAt_vidunasR x).continuousAt.eventually_ne hR)
  have hy_d : ∀ w, vidunasQ w ∈ Complex.slitPlane → vidunasR w ≠ 0 →
      HasDerivAt y (L w * y w) w := fun w hQw hRw ↦ by
    have hQw_ne : vidunasQ w ≠ 0 := Complex.slitPlane_ne_zero hQw
    refine (((hasDerivAt_vidunasQ w).cpow_const (c := (11 : ℂ) / 20) hQw).div
      (hasDerivAt_vidunasR w) hRw).congr_deriv ?_
    rw [Complex.cpow_sub _ _ hQw_ne, Complex.cpow_one, div_eq_mul_inv]
    dsimp only [y, L]; field_simp [hQw_ne, hRw]; ring
  have hd1_x : deriv y x = L x * y x := (hy_d x hQ hR).deriv
  have hL_deriv : HasDerivAt L
      (((11 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) - (-2 * vidunasR x - R' x ^ 2) / vidunasR x ^ 2) x :=
    ((((hasDerivAt_vidunasQ' x).div (hasDerivAt_vidunasQ x) hQ_ne).const_mul ((11 : ℂ) / 20)).sub
      ((hasDerivAt_vidunasR' x).div (hasDerivAt_vidunasR x) hR)).congr_deriv
      (by dsimp only [Q', R']; ring)
  have hd2_x : deriv (deriv y) x =
      ((((11 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) - (-2 * vidunasR x - R' x ^ 2) / vidunasR x ^ 2) + L x ^ 2) * y x := by
    have heq : deriv y =ᶠ[𝓝 x] L * y := by
      filter_upwards [hU_nhds] with w ⟨hQw, hRw⟩; exact (hy_d w hQw hRw).deriv
    rw [((hL_deriv.mul (hy_d x hQ hR)).congr_of_eventuallyEq heq).deriv]; ring
  rw [hd2_x, hd1_x]
  set y0 := y x
  suffices h_poly : x * vidunasP2 x *
      (((11 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) - (-2 * vidunasR x - R' x ^ 2) / vidunasR x ^ 2 + L x ^ 2) +
      vidunasP1 (11 / 60) (31 / 60) (6 / 5) x * L x +
      vidunasP0 (11 / 60) (31 / 60) x = 0 by linear_combination y0 * h_poly
  have hden : (400 * vidunasQ x ^ 2 * vidunasR x ^ 2 : ℂ) ≠ 0 := by simp [hQ_ne, hR]
  have hL2 : ((11 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) - (-2 * vidunasR x - R' x ^ 2) / vidunasR x ^ 2 + L x ^ 2 =
      (220 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) * vidunasR x ^ 2 -
        400 * (-2 * vidunasR x - R' x ^ 2) * vidunasQ x ^ 2 +
        (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) ^ 2) /
        (400 * vidunasQ x ^ 2 * vidunasR x ^ 2) := by dsimp only [L]; field_simp [hQ_ne, hR]; ring
  have hL1 : L x = (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) /
      (20 * vidunasQ x * vidunasR x) := by dsimp only [L]; field_simp [hQ_ne, hR]
  rw [hL2, hL1]
  apply mul_right_cancel₀ hden
  have h1 : x * vidunasP2 x * ((220 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) *
      vidunasR x ^ 2 - 400 * (-2 * vidunasR x - R' x ^ 2) * vidunasQ x ^ 2 +
      (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) ^ 2) /
      (400 * vidunasQ x ^ 2 * vidunasR x ^ 2)) * (400 * vidunasQ x ^ 2 * vidunasR x ^ 2) =
      x * vidunasP2 x * (220 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) *
        vidunasR x ^ 2 - 400 * (-2 * vidunasR x - R' x ^ 2) * vidunasQ x ^ 2 +
        (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) ^ 2) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have h2 : vidunasP1 (11 / 60) (31 / 60) (6 / 5) x *
      ((11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) / (20 * vidunasQ x * vidunasR x)) *
      (400 * vidunasQ x ^ 2 * vidunasR x ^ 2) =
      20 * vidunasQ x * vidunasR x * vidunasP1 (11 / 60) (31 / 60) (6 / 5) x *
        (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) := by field_simp [hQ_ne, hR]; ring
  rw [zero_mul, add_mul, add_mul, h1, h2]; dsimp only [vidunasP2, vidunasP1, vidunasP0]
  suffices hred : x * ((x ^ 2 - 11 * x - 1) * vidunasU x * vidunasQ x ^ 2) *
        (220 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) * vidunasR x ^ 2 -
          400 * (-2 * vidunasR x - R' x ^ 2) * vidunasQ x ^ 2 +
          (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) ^ 2) +
      20 * vidunasQ x * vidunasR x * (-vidunasQ x * ((6 / 5 : ℂ) * vidunasQ x ^ 3 -
            ((11 / 60 : ℂ) + 31 / 60 + 1) * (1728 * x * (x ^ 2 - 11 * x - 1) ^ 5)) -
          x * vidunasQ x * ((4 * (2 * x - 11) * vidunasU x + (x ^ 2 - 11 * x - 1) *
                (522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5)) * vidunasQ x -
              4 * (x ^ 2 - 11 * x - 1) * vidunasU x * Q' x)) *
        (11 * Q' x * vidunasR x - 20 * R' x * vidunasQ x) +
      -1728 * (11 / 60 : ℂ) * (31 / 60 : ℂ) * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x *
        (400 * vidunasQ x ^ 2 * vidunasR x ^ 2) = 0 by linear_combination vidunasU x ^ 2 * hred
  dsimp only [Q', R', vidunasQ, vidunasR, vidunasU]; ring

private lemma vidunas_rhs8_ode {x : ℂ} (hQ : vidunasQ x ∈ Complex.slitPlane) :
    let w : ℂ → ℂ := fun v ↦ vidunasQ v ^ (-(1 : ℂ) / 20)
    x * vidunasP2 x * deriv (deriv w) x +
      vidunasP1 (-1 / 60) (19 / 60) (4 / 5) x * deriv w x +
      vidunasP0 (-1 / 60) (19 / 60) x * w x = 0 := by
  intro w
  let Q' : ℂ → ℂ := fun v ↦ -228 + 988 * v + 684 * v ^ 2 + 4 * v ^ 3
  let L : ℂ → ℂ := fun v ↦ (-(1 : ℂ) / 20) * (Q' v / vidunasQ v)
  have hQ_ne : vidunasQ x ≠ 0 := Complex.slitPlane_ne_zero hQ
  have hU_nhds : {v : ℂ | vidunasQ v ∈ Complex.slitPlane} ∈ 𝓝 x :=
    (hasDerivAt_vidunasQ x).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hQ)
  have hw_d : ∀ v, vidunasQ v ∈ Complex.slitPlane → HasDerivAt w (L v * w v) v := fun v hQv ↦ by
    have hQv_ne : vidunasQ v ≠ 0 := Complex.slitPlane_ne_zero hQv
    refine ((hasDerivAt_vidunasQ v).cpow_const (c := -(1 : ℂ) / 20) hQv).congr_deriv ?_
    rw [Complex.cpow_sub _ _ hQv_ne, Complex.cpow_one, div_eq_mul_inv]
    dsimp only [w, L]; field_simp [hQv_ne]; ring
  have hd1_x : deriv w x = L x * w x := (hw_d x hQ).deriv
  have hL_deriv : HasDerivAt L
      ((-(1 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2)) x :=
    (((hasDerivAt_vidunasQ' x).div (hasDerivAt_vidunasQ x) hQ_ne).const_mul
      (-(1 : ℂ) / 20)).congr_deriv (by dsimp only [Q']; ring)
  have hd2_x : deriv (deriv w) x =
      ((-(1 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) + L x ^ 2) * w x := by
    have heq : deriv w =ᶠ[𝓝 x] L * w := by
      filter_upwards [hU_nhds] with v hQv; exact (hw_d v hQv).deriv
    rw [((hL_deriv.mul (hw_d x hQ)).congr_of_eventuallyEq heq).deriv]; ring
  rw [hd2_x, hd1_x]
  set w0 := w x
  suffices h_poly : x * vidunasP2 x *
      ((-(1 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) + L x ^ 2) +
      vidunasP1 (-1 / 60) (19 / 60) (4 / 5) x * L x +
      vidunasP0 (-1 / 60) (19 / 60) x = 0 by linear_combination w0 * h_poly
  have hden : (400 * vidunasQ x ^ 2 : ℂ) ≠ 0 := by simp [hQ_ne]
  have hL2 : (-(1 : ℂ) / 20) * (((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) /
        vidunasQ x ^ 2) + L x ^ 2 =
      (-20 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) + Q' x ^ 2) /
        (400 * vidunasQ x ^ 2) := by dsimp only [L]; field_simp [hQ_ne]; ring
  rw [hL2]
  apply mul_right_cancel₀ hden
  have h1 : x * vidunasP2 x *
      ((-20 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) + Q' x ^ 2) /
        (400 * vidunasQ x ^ 2)) * (400 * vidunasQ x ^ 2) =
      x * vidunasP2 x *
        (-20 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) + Q' x ^ 2) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have h2 : vidunasP1 (-1 / 60) (19 / 60) (4 / 5) x * L x * (400 * vidunasQ x ^ 2) =
      -20 * vidunasQ x * vidunasP1 (-1 / 60) (19 / 60) (4 / 5) x * Q' x := by
    dsimp only [L]; field_simp [hQ_ne]; ring
  rw [zero_mul, add_mul, add_mul, h1, h2]; dsimp only [vidunasP2, vidunasP1, vidunasP0]
  suffices hred : x * ((x ^ 2 - 11 * x - 1) * vidunasU x * vidunasQ x ^ 2) *
        (-20 * ((988 + 1368 * x + 12 * x ^ 2) * vidunasQ x - Q' x ^ 2) + Q' x ^ 2) +
      -20 * vidunasQ x * (-vidunasQ x * ((4 / 5 : ℂ) * vidunasQ x ^ 3 -
            ((-1 / 60 : ℂ) + 19 / 60 + 1) * (1728 * x * (x ^ 2 - 11 * x - 1) ^ 5)) -
          x * vidunasQ x * ((4 * (2 * x - 11) * vidunasU x + (x ^ 2 - 11 * x - 1) *
                (522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5)) * vidunasQ x -
              4 * (x ^ 2 - 11 * x - 1) * vidunasU x * Q' x)) * Q' x +
      -1728 * (-1 / 60 : ℂ) * (19 / 60 : ℂ) * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x *
        (400 * vidunasQ x ^ 2) = 0 by linear_combination vidunasU x ^ 2 * hred
  dsimp only [Q', vidunasQ, vidunasU]; ring

private lemma exists_vidunas_ball_radius :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
      ‖vidunasPhi1 x‖ < 1 ∧ vidunasQ x ∈ Complex.slitPlane ∧
        vidunasR x ≠ 0 ∧ x ^ 2 - 11 * x - 1 ≠ 0 := by
  have hQ0 : vidunasQ 0 = 1 := by simp [vidunasQ]
  have hR0 : vidunasR 0 = 1 := by simp [vidunasR]
  have h_nhds : {x : ℂ | ‖vidunasPhi1 x‖ < 1 ∧ vidunasQ x ∈ Complex.slitPlane ∧
      vidunasR x ≠ 0 ∧ x ^ 2 - 11 * x - 1 ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem
      ((hasDerivAt_vidunasPhi1 (by simp [hQ0])).continuousAt.norm.eventually_lt_const
        (by simp [vidunasPhi1])) <|
      Filter.inter_mem
        (Complex.isOpen_slitPlane.preimage
            (by change Continuous (fun x : ℂ ↦ 1 - 228 * x + 494 * x ^ 2 + 228 * x ^ 3 + x ^ 4)
                fun_prop : Continuous vidunasQ)
          |>.mem_nhds (by simp [hQ0])) <|
        Filter.inter_mem
          ((by change Continuous (fun x : ℂ ↦ 1 + 11 * x - x ^ 2)
               fun_prop : Continuous vidunasR).continuousAt.eventually_ne
            (by simp [hR0]))
          ((by fun_prop : Continuous (fun x : ℂ ↦ x ^ 2 - 11 * x - 1)).continuousAt.eventually_ne
            (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h_nhds
  exact ⟨r, hr, fun x hx ↦ hsub hx⟩

private lemma vidunas_identity_aux {a b c : ℂ} (hc_pos : 0 < c.re) {g : ℂ → ℂ}
    (hg_diff : ∀ w, vidunasQ w ∈ Complex.slitPlane → vidunasR w ≠ 0 → DifferentiableAt ℂ g w)
    (hg0 : g 0 = 1)
    (hg_ode : ∀ w, vidunasQ w ∈ Complex.slitPlane → vidunasR w ≠ 0 →
      w * vidunasP2 w * deriv (deriv g) w +
        vidunasP1 a b c w * deriv g w + vidunasP0 a b w * g w = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
      ordinaryHypergeometric a b c (vidunasPhi1 x) = g x := by
  obtain ⟨r, hr, hball⟩ := exists_vidunas_ball_radius
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_diff : DifferentiableOn ℂ (fun w ↦ ordinaryHypergeometric a b c (vidunasPhi1 w))
      (Metric.ball 0 r) := fun w hw ↦ by
    obtain ⟨hphiw, hQw, _, _⟩ := hball w hw
    exact ((hasDerivAt_ordinaryHypergeometric (a := a) (b := b) hc hphiw).differentiableAt.comp w
      (hasDerivAt_vidunasPhi1
        (Complex.slitPlane_ne_zero hQw)).differentiableAt).differentiableWithinAt
  have hg_on : DifferentiableOn ℂ g (Metric.ball 0 r) := fun w hw ↦ by
    obtain ⟨_, hQw, hRw, _⟩ := hball w hw; exact (hg_diff w hQw hRw).differentiableWithinAt
  have hQ_diff : DifferentiableOn ℂ vidunasQ (Metric.ball 0 r) := fun w _ ↦
    (hasDerivAt_vidunasQ w).differentiableAt.differentiableWithinAt
  have hU_diff : DifferentiableOn ℂ vidunasU (Metric.ball 0 r) := fun w _ ↦
    (hasDerivAt_vidunasU w).differentiableAt.differentiableWithinAt
  have hp2 : DifferentiableOn ℂ vidunasP2 (Metric.ball 0 r) := by
    change DifferentiableOn ℂ (fun x ↦ (x ^ 2 - 11 * x - 1) * vidunasU x ^ 3 * vidunasQ x ^ 2)
      (Metric.ball 0 r)
    fun_prop
  have hp1 : DifferentiableOn ℂ (vidunasP1 a b c) (Metric.ball 0 r) := by
    change DifferentiableOn ℂ (fun x ↦
      -vidunasQ x * (c * vidunasQ x ^ 3 - (a + b + 1) * (1728 * x * (x ^ 2 - 11 * x - 1) ^ 5)) *
          vidunasU x ^ 2 -
        x * vidunasQ x * vidunasU x ^ 2 *
          ((4 * (2 * x - 11) * vidunasU x +
            (x ^ 2 - 11 * x - 1) *
              (522 - 20010 * x - 40020 * x ^ 3 - 2610 * x ^ 4 + 6 * x ^ 5)) *
            vidunasQ x -
            4 * (x ^ 2 - 11 * x - 1) * vidunasU x * (-228 + 988 * x + 684 * x ^ 2 + 4 * x ^ 3)))
      (Metric.ball 0 r)
    fun_prop
  have hp0 : DifferentiableOn ℂ (vidunasP0 a b) (Metric.ball 0 r) := by
    change DifferentiableOn ℂ
      (fun x ↦ -1728 * a * b * (x ^ 2 - 11 * x - 1) ^ 4 * vidunasU x ^ 3) (Metric.ball 0 r)
    fun_prop
  have hP2_0 : vidunasP2 0 = -1 := by norm_num [vidunasP2, vidunasU, vidunasQ]
  have hP1_0 : vidunasP1 a b c 0 = -c := by simp [vidunasP1, vidunasQ, vidunasU]
  have hind : ∀ n : ℕ, (n : ℂ) * vidunasP2 0 + vidunasP1 a b c 0 ≠ 0 := by
    intro n h0; rw [hP2_0, hP1_0] at h0
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨r, hr, eqOn_ball_of_regular_singular_ode hr hf_diff hg_on hp2 hp1 hp0
    (by simp [hg0]) hind (fun w hw ↦ ?_) (fun w hw ↦ ?_)⟩
  · obtain ⟨hphiw, hQw, _, hXw⟩ := hball w hw
    exact hypergeom_pullback_vidunasPhi1_ode hc hphiw (Complex.slitPlane_ne_zero hQw) hXw
  · obtain ⟨_, hQw, hRw, _⟩ := hball w hw; exact hg_ode w hQw hRw

/-- First Vidunas algebraic hypergeometric identity (`\label{iden7}`): on a neighborhood
`Metric.ball (0 : ℂ) r` (`0 < r`) of $x = 0$,
$F\left(\frac{11}{60}, \frac{31}{60}, \frac{6}{5}; \varphi_1(x)\right) =
\frac{(1 - 228 x + 494 x^2 + 228 x^3 + x^4)^{11/20}}{1 + 11 x - x^2}$. -/
theorem vidunas_identity_seven :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
      ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) (vidunasPhi1 x) =
        vidunasQ x ^ ((11 : ℂ) / 20) / vidunasR x :=
  vidunas_identity_aux (by norm_num)
    (fun w hQw hRw ↦ (((hasDerivAt_vidunasQ w).cpow_const hQw).div
      (hasDerivAt_vidunasR w) hRw).differentiableAt)
    (by simp [vidunasQ, vidunasR]) (fun _ hQw hRw ↦ vidunas_rhs7_ode hQw hRw)

/-- Second Vidunas algebraic hypergeometric identity (`\label{iden8}`): on a neighborhood
`Metric.ball (0 : ℂ) r` (`0 < r`) of $x = 0$,
$F\left(-\frac{1}{60}, \frac{19}{60}, \frac{4}{5}; \varphi_1(x)\right) =
(1 - 228 x + 494 x^2 + 228 x^3 + x^4)^{-1/20}$. -/
theorem vidunas_identity_eight :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
      ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) (vidunasPhi1 x) =
        vidunasQ x ^ (-(1 : ℂ) / 20) :=
  vidunas_identity_aux (by norm_num)
    (fun w hQw _ ↦ ((hasDerivAt_vidunasQ w).cpow_const hQw).differentiableAt)
    (by simp [vidunasQ]) (fun _ hQw _ ↦ vidunas_rhs8_ode hQw)

/-- Quotient identity (`\label{iden10}`): on a neighborhood of $x = 0$, the Schwarz ratio
pulled back along $J^{-1} = \varphi_1(x)$ simplifies to
$\frac{Q(x)^{3/5}}{J^{1/5} R(x)}$. -/
theorem vidunas_schwarz_quotient :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : ℂ) r, ∀ J : ℂ,
      ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) (vidunasPhi1 x) /
        (J ^ ((1 : ℂ) / 5) *
          ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) (vidunasPhi1 x)) =
        vidunasQ x ^ ((3 : ℂ) / 5) / (J ^ ((1 : ℂ) / 5) * vidunasR x) := by
  obtain ⟨r, hr, hball⟩ := exists_vidunas_ball_radius
  obtain ⟨r1, hr1, hid7⟩ := vidunas_identity_seven
  obtain ⟨r2, hr2, hid8⟩ := vidunas_identity_eight
  refine ⟨min r (min r1 r2), lt_min hr (lt_min hr1 hr2), fun x hx J ↦ ?_⟩
  obtain ⟨_, hQ, _, _⟩ := hball x (Metric.ball_subset_ball (min_le_left _ _) hx)
  rw [hid7 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx),
    hid8 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx),
    div_div, show vidunasR x * (J ^ ((1 : ℂ) / 5) * vidunasQ x ^ (-(1 : ℂ) / 20)) =
      vidunasQ x ^ (-(1 : ℂ) / 20) * (J ^ ((1 : ℂ) / 5) * vidunasR x) by ring, ← div_div]
  congr 1
  rw [← Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hQ)]; congr 1; norm_num
end VidunasIdentities
end Papers.arxiv_2102_01019
