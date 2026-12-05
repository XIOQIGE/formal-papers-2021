module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00224.Upsilon1
public import Papers.arxiv_2108_00224.Upsilon2
public import Papers.arxiv_2108_00224.Upsilon3

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curve-Level General Geodesic Differential Equations on `Υ¹`, `Υ²`, and `Υ³`

This module formalizes Theorems 5, 7, and 9 (`main.tex`, lines
670--720, 907--944, and 1122--1166) directly on geodesics `γ : ℝ → U` of the induced
pseudo-Riemannian metrics `upsilon1Metric`, `upsilon2Metric`, and `upsilon3Metric` in `E₂⁴`.

For each rotational hypersurface:
- The constant Lagrangian `L` along `γ` is pulled directly from the corresponding Clairaut
  forward conservation theorem (`upsilon1_clairaut_forward`, `upsilon2_clairaut_forward`,
  `upsilon3_clairaut_forward`).
- The differential equations are proved simultaneously for the coordinate derivative ratios
  `deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 i) s` (`i = 0, 1`) and for the slope
  `deriv t_of_q ((γ s).1 i)` of any local differentiable reparametrization
  `(γ r).1 2 = t_of_q ((γ r).1 i)` near `s` via the chain rule (`geodesic_reparam_deriv_eq_ratio`).

Companion genuine-geodesic counterexamples for the printed ODE errata in Theorems 5, 7, and 9 live
in `Papers.arxiv_2108_00224.GeodesicODEErrata`.

## Main declarations

- `Papers.arxiv_2108_00224.geodesic_reparam_deriv_eq_ratio`
- `Papers.arxiv_2108_00224.upsilon1_geodesic_ode_paperParams`
- `Papers.arxiv_2108_00224.upsilon1_geodesic_ode_timelike`
- `Papers.arxiv_2108_00224.upsilon2_geodesic_ode`
- `Papers.arxiv_2108_00224.upsilon2_geodesic_ode_timelike`
- `Papers.arxiv_2108_00224.upsilon3_geodesic_ode_paperParams`
- `Papers.arxiv_2108_00224.upsilon3_geodesic_ode_paperAngles`
- `Papers.arxiv_2108_00224.upsilon3_geodesic_ode_timelike`
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Papers.arxiv_2108_00224

/-! ### 0. Chain-Rule Bridge -/

section ChainRule

/-- **Chain-rule reparametrization bridge**: along any `C²` curve `γ` in an open set `U ⊆ ℝ³` on
`(a, b)`, if the `i`-th coordinate derivative is nonzero at `s ∈ (a, b)` and `t_of_q` is a local
differentiable reparametrization satisfying `(γ r).1 2 = t_of_q ((γ r).1 i)` near `s`, then
`deriv t_of_q ((γ s).1 i)` equals the coordinate derivative ratio
`deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 i) s`. -/
theorem geodesic_reparam_deriv_eq_ratio {U : Opens (Fin 3 → ℝ)} {γ : ℝ → U}
    {a b s : ℝ} {i : Fin 3} (hcd : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) (Ioo a b)) (hs : s ∈ Ioo a b)
    (hqi : deriv (fun r ↦ (γ r).1 i) s ≠ 0) {t_of_q : ℝ → ℝ}
    (ht_diff : DifferentiableAt ℝ t_of_q ((γ s).1 i))
    (hrep : ∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_q ((γ r).1 i)) :
    deriv t_of_q ((γ s).1 i) =
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 i) s := by
  have hi_diff : DifferentiableAt ℝ (fun r ↦ (γ r).1 i) s :=
    (((contDiffOn_pi.mp (hcd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))) i).differentiableOn
      one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hcomp : HasDerivAt (fun r ↦ t_of_q ((γ r).1 i))
      (deriv t_of_q ((γ s).1 i) * deriv (fun r ↦ (γ r).1 i) s) s :=
    ht_diff.hasDerivAt.comp s hi_diff.hasDerivAt
  have hdt : deriv (fun r ↦ (γ r).1 2) s =
      deriv t_of_q ((γ s).1 i) * deriv (fun r ↦ (γ r).1 i) s :=
    (Filter.EventuallyEq.deriv_eq hrep).trans hcomp.deriv
  exact (eq_div_iff hqi).mpr hdt.symm

private lemma abs_eq_abs_mul_sqrt_of_sq {q f R : ℝ} (hsq : q ^ 2 = f ^ 2 * R) :
    |q| = |f| * Real.sqrt R := by
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg f), Real.sqrt_sq_eq_abs] at h
  exact h

end ChainRule

/-! ### 1. General Geodesic Differential Equations on `Υ¹` -/

section Upsilon1ODE

private lemma upsilon1_ode_paperParams_pointwise {f₁ f₄ xdot αdot tdot φ₁ θ₁ L : ℝ}
    (hf₁ : f₁ ≠ 0) (hf₄ : f₄ ≠ 0)
    (hxdot : xdot = Real.cos φ₁ / f₁) (hαdot : αdot = Real.cosh θ₁ * Real.sin φ₁ / f₄)
    (hL : f₁ ^ 2 * xdot ^ 2 - f₄ ^ 2 * αdot ^ 2 - tdot ^ 2 = L) :
    (xdot ≠ 0 →
      (tdot / xdot) ^ 2 =
        f₁ ^ 2 * (1 - Real.cosh θ₁ ^ 2 * Real.tan φ₁ ^ 2 - L * (Real.cos φ₁)⁻¹ ^ 2) ∧
      |tdot / xdot| =
        |f₁| * Real.sqrt (1 - Real.cosh θ₁ ^ 2 * Real.tan φ₁ ^ 2 - L * (Real.cos φ₁)⁻¹ ^ 2)) ∧
    (αdot ≠ 0 →
      (tdot / αdot) ^ 2 =
        f₄ ^ 2 * ((Real.cos φ₁ / Real.sin φ₁) ^ 2 * (Real.cosh θ₁)⁻¹ ^ 2 - 1 -
          L * (Real.cosh θ₁)⁻¹ ^ 2 * (Real.sin φ₁)⁻¹ ^ 2) ∧
      |tdot / αdot| =
        |f₄| * Real.sqrt ((Real.cos φ₁ / Real.sin φ₁) ^ 2 * (Real.cosh θ₁)⁻¹ ^ 2 - 1 -
          L * (Real.cosh θ₁)⁻¹ ^ 2 * (Real.sin φ₁)⁻¹ ^ 2)) := by
  have hfx : f₁ * xdot = Real.cos φ₁ := by rw [hxdot]; field_simp [hf₁]
  have hfα : f₄ * αdot = Real.cosh θ₁ * Real.sin φ₁ := by rw [hαdot]; field_simp [hf₄]
  have htdot_sq : tdot ^ 2 = Real.cos φ₁ ^ 2 - Real.cosh θ₁ ^ 2 * Real.sin φ₁ ^ 2 - L := by
    have h1 : f₁ ^ 2 * xdot ^ 2 = Real.cos φ₁ ^ 2 := by
      calc f₁ ^ 2 * xdot ^ 2 = (f₁ * xdot) ^ 2 := by ring
        _ = Real.cos φ₁ ^ 2 := by rw [hfx]
    have h2 : f₄ ^ 2 * αdot ^ 2 = Real.cosh θ₁ ^ 2 * Real.sin φ₁ ^ 2 := by
      calc f₄ ^ 2 * αdot ^ 2 = (f₄ * αdot) ^ 2 := by ring
        _ = (Real.cosh θ₁ * Real.sin φ₁) ^ 2 := by rw [hfα]
        _ = Real.cosh θ₁ ^ 2 * Real.sin φ₁ ^ 2 := by ring
    linarith
  refine ⟨fun hx_ne ↦ ?_, fun hα_ne ↦ ?_⟩
  · have hcos_ne : Real.cos φ₁ ≠ 0 := by rw [← hfx]; exact mul_ne_zero hf₁ hx_ne
    have hsq : (tdot / xdot) ^ 2 =
        f₁ ^ 2 * (1 - Real.cosh θ₁ ^ 2 * Real.tan φ₁ ^ 2 - L * (Real.cos φ₁)⁻¹ ^ 2) := by
      rw [div_pow, htdot_sq, hxdot, Real.tan_eq_sin_div_cos]
      field_simp [hf₁, hcos_ne]
    exact ⟨hsq, abs_eq_abs_mul_sqrt_of_sq hsq⟩
  · have hch_ne : Real.cosh θ₁ ≠ 0 := (Real.cosh_pos θ₁).ne'
    have hsin_ne : Real.sin φ₁ ≠ 0 := fun h0 ↦
      mul_ne_zero hf₄ hα_ne (by rw [hfα, h0, mul_zero])
    have hsq : (tdot / αdot) ^ 2 =
        f₄ ^ 2 * ((Real.cos φ₁ / Real.sin φ₁) ^ 2 * (Real.cosh θ₁)⁻¹ ^ 2 - 1 -
          L * (Real.cosh θ₁)⁻¹ ^ 2 * (Real.sin φ₁)⁻¹ ^ 2) := by
      rw [div_pow, htdot_sq, hαdot]
      field_simp [hf₄, hch_ne, hsin_ne]
    exact ⟨hsq, abs_eq_abs_mul_sqrt_of_sq hsq⟩

/-- **Curve-level general geodesic ODEs on `Υ¹` for the `(cos φ₁, cosh θ₁ sin φ₁)` angle
equations**: along any geodesic `γ` of `upsilon1Metric` on `(a, b)` whose coordinate velocities
satisfy `ẋ = cos φ₁ / f₁` and `α̇ = cosh θ₁ sin φ₁ / f₄`, the Lagrangian `L` is constant along `γ`,
and at every `s ∈ (a, b)` where `ẋ ≠ 0` (resp. `α̇ ≠ 0`), both the coordinate derivative ratio
`ṫ / ẋ` (resp. `ṫ / α̇`) and the derivative `deriv t_of_x` (resp. `deriv t_of_α`) of any local
differentiable reparametrization `t = t_of_x(x)` (resp. `t = t_of_α(α)`) satisfy the exact
squared and absolute-value geodesic ODEs. -/
theorem upsilon1_geodesic_ode_paperParams (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hgeo : (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hx_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 0) s = Real.cos (φ₁ s) / f₁ ((γ s).1 2))
    (hα_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 1) s = Real.cosh (θ₁ s) * Real.sin (φ₁ s) / f₄ ((γ s).1 2)) :
    ∃ L : ℝ,
      (∀ s ∈ Ioo a b,
        f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 -
          f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
          deriv (fun r ↦ (γ r).1 2) s ^ 2 = L) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
        let Rx := 1 - Real.cosh (θ₁ s) ^ 2 * Real.tan (φ₁ s) ^ 2 - L * (Real.cos (φ₁ s))⁻¹ ^ 2
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s) ^ 2 =
          f₁ ((γ s).1 2) ^ 2 * Rx ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s| =
          |f₁ ((γ s).1 2)| * Real.sqrt Rx ∧
        ∀ t_of_x : ℝ → ℝ, DifferentiableAt ℝ t_of_x ((γ s).1 0) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_x ((γ r).1 0)) →
          deriv t_of_x ((γ s).1 0) ^ 2 = f₁ ((γ s).1 2) ^ 2 * Rx ∧
          |deriv t_of_x ((γ s).1 0)| = |f₁ ((γ s).1 2)| * Real.sqrt Rx) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
        let Rα := (Real.cos (φ₁ s) / Real.sin (φ₁ s)) ^ 2 * (Real.cosh (θ₁ s))⁻¹ ^ 2 - 1 -
          L * (Real.cosh (θ₁ s))⁻¹ ^ 2 * (Real.sin (φ₁ s))⁻¹ ^ 2
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s) ^ 2 =
          f₄ ((γ s).1 2) ^ 2 * Rα ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s| =
          |f₄ ((γ s).1 2)| * Real.sqrt Rα ∧
        ∀ t_of_α : ℝ → ℝ, DifferentiableAt ℝ t_of_α ((γ s).1 1) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_α ((γ r).1 1)) →
          deriv t_of_α ((γ s).1 1) ^ 2 = f₄ ((γ s).1 2) ^ 2 * Rα ∧
          |deriv t_of_α ((γ s).1 1)| = |f₄ ((γ s).1 2)| * Real.sqrt Rα) := by
  have hcd := ((upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₄ hf₁ hf₄ hf₁_ne
    hf₄_ne).mp hgeo).1
  obtain ⟨_, L, hL⟩ := upsilon1_clairaut_forward U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne hgeo
  refine ⟨L, hL, fun s hs hx_ne ↦ ?_, fun s hs hα_ne ↦ ?_⟩
  · have hpt := (upsilon1_ode_paperParams_pointwise (hf₁_ne (γ s).1 (γ s).2)
      (hf₄_ne (γ s).1 (γ s).2) (hx_param s hs) (hα_param s hs) (hL s hs)).1 hx_ne
    refine ⟨hpt.1, hpt.2, fun t_of_x hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hx_ne hdiff hrep]
    exact hpt
  · have hpt := (upsilon1_ode_paperParams_pointwise (hf₁_ne (γ s).1 (γ s).2)
      (hf₄_ne (γ s).1 (γ s).2) (hx_param s hs) (hα_param s hs) (hL s hs)).2 hα_ne
    refine ⟨hpt.1, hpt.2, fun t_of_α hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hα_ne hdiff hrep]
    exact hpt

/-- **Curve-level general geodesic ODEs on `Υ¹` in universal timelike Clairaut angles**: along any
geodesic `γ` of `upsilon1Metric` on `(a, b)` satisfying `IsUpsilon1TimelikeAngles`, both coordinate
derivative ratios `ṫ / ẋ`, `ṫ / α̇` and the derivatives of any local reparametrizations
`t = t_of_x(x)`, `t = t_of_α(α)` satisfy the exact signed formulas
`dt/dx = f₁ coth φ₁ sin θ₁` and `dt/dα = f₄ tan θ₁`. -/
theorem upsilon1_geodesic_ode_timelike (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c : ℝ} {φ₁ θ₁ : ℝ → ℝ}
    (hgeo : (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon1TimelikeAngles f₁ f₄ (fun r ↦ (γ r).1) c φ₁ θ₁ (Ioo a b)) :
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₁ ((γ s).1 2) * Real.cosh (φ₁ s) * Real.sin (θ₁ s) / Real.sinh (φ₁ s) ∧
      ∀ t_of_x : ℝ → ℝ, DifferentiableAt ℝ t_of_x ((γ s).1 0) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_x ((γ r).1 0)) →
        deriv t_of_x ((γ s).1 0) =
          f₁ ((γ s).1 2) * Real.cosh (φ₁ s) * Real.sin (θ₁ s) / Real.sinh (φ₁ s)) ∧
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.tan (θ₁ s) ∧
      ∀ t_of_α : ℝ → ℝ, DifferentiableAt ℝ t_of_α ((γ s).1 1) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_α ((γ r).1 1)) →
        deriv t_of_α ((γ s).1 1) = f₄ ((γ s).1 2) * Real.tan (θ₁ s)) := by
  have hcd := ((upsilon1_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₄ hf₁ hf₄ hf₁_ne
    hf₄_ne).mp hgeo).1
  refine ⟨fun s hs hx_ne ↦ ?_, fun s hs hα_ne ↦ ?_⟩
  · obtain ⟨hx, _, ht⟩ := hang s hs
    have hf₁s : f₁ ((γ s).1 2) ≠ 0 := hf₁_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.sinh (φ₁ s) ≠ 0 := by rw [← hx]; exact mul_ne_zero hf₁s hx_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hsh_ne : Real.sinh (φ₁ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₁ ((γ s).1 2) * Real.cosh (φ₁ s) * Real.sin (θ₁ s) / Real.sinh (φ₁ s) := by
      have hx' : deriv (fun r ↦ (γ r).1 0) s = c * Real.sinh (φ₁ s) / f₁ ((γ s).1 2) :=
        (eq_div_iff hf₁s).mpr (by linear_combination hx)
      rw [ht, hx']; field_simp [hf₁s, hc_ne, hsh_ne]
    exact ⟨hrat, fun t_of_x hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hx_ne hdiff hrep).trans hrat⟩
  · obtain ⟨_, hα, ht⟩ := hang s hs
    have hf₄s : f₄ ((γ s).1 2) ≠ 0 := hf₄_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) ≠ 0 := by
      rw [← hα]; exact mul_ne_zero hf₄s hα_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hch_ne : Real.cosh (φ₁ s) ≠ 0 := (Real.cosh_pos _).ne'
    have hcos_ne : Real.cos (θ₁ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.tan (θ₁ s) := by
      have hα' : deriv (fun r ↦ (γ r).1 1) s =
          c * Real.cosh (φ₁ s) * Real.cos (θ₁ s) / f₄ ((γ s).1 2) :=
        (eq_div_iff hf₄s).mpr (by linear_combination hα)
      rw [ht, hα', Real.tan_eq_sin_div_cos]; field_simp [hf₄s, hc_ne, hch_ne, hcos_ne]
    exact ⟨hrat, fun t_of_α hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hα_ne hdiff hrep).trans hrat⟩

end Upsilon1ODE

/-! ### 2. General Geodesic Differential Equations on `Υ²` -/

section Upsilon2ODE

private lemma upsilon2_ode_pointwise {f₁ f₂ ydot zdot tdot φ₂ θ₂ L : ℝ}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hydot : ydot = Real.cos θ₂ * Real.sinh φ₂ / f₁)
    (hzdot : zdot = Real.sin θ₂ * Real.sinh φ₂ / f₂)
    (hL : f₁ ^ 2 * ydot ^ 2 + f₂ ^ 2 * zdot ^ 2 - tdot ^ 2 = L) :
    (ydot ≠ 0 →
      (tdot / ydot) ^ 2 = f₁ ^ 2 * (Real.sinh φ₂ ^ 2 - L) / (Real.cos θ₂ * Real.sinh φ₂) ^ 2 ∧
      |tdot / ydot| =
        |f₁| * Real.sqrt (Real.sinh φ₂ ^ 2 - L) / |Real.cos θ₂ * Real.sinh φ₂|) ∧
    (zdot ≠ 0 →
      (tdot / zdot) ^ 2 = f₂ ^ 2 * (Real.sinh φ₂ ^ 2 - L) / (Real.sin θ₂ * Real.sinh φ₂) ^ 2 ∧
      |tdot / zdot| =
        |f₂| * Real.sqrt (Real.sinh φ₂ ^ 2 - L) / |Real.sin θ₂ * Real.sinh φ₂|) := by
  have hfy : f₁ * ydot = Real.cos θ₂ * Real.sinh φ₂ := by rw [hydot]; field_simp [hf₁]
  have hfz : f₂ * zdot = Real.sin θ₂ * Real.sinh φ₂ := by rw [hzdot]; field_simp [hf₂]
  have htdot_sq : tdot ^ 2 = Real.sinh φ₂ ^ 2 - L := by
    have hsum : f₁ ^ 2 * ydot ^ 2 + f₂ ^ 2 * zdot ^ 2 = Real.sinh φ₂ ^ 2 := by
      calc f₁ ^ 2 * ydot ^ 2 + f₂ ^ 2 * zdot ^ 2
          = (f₁ * ydot) ^ 2 + (f₂ * zdot) ^ 2 := by ring
        _ = (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) * Real.sinh φ₂ ^ 2 := by rw [hfy, hfz]; ring
        _ = Real.sinh φ₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    linarith
  have hrad_nonneg : 0 ≤ Real.sinh φ₂ ^ 2 - L := by linarith [sq_nonneg tdot]
  refine ⟨fun hy_ne ↦ ?_, fun hz_ne ↦ ?_⟩
  · have hden_ne : Real.cos θ₂ * Real.sinh φ₂ ≠ 0 := by rw [← hfy]; exact mul_ne_zero hf₁ hy_ne
    have hsq : (tdot / ydot) ^ 2 =
        f₁ ^ 2 * (Real.sinh φ₂ ^ 2 - L) / (Real.cos θ₂ * Real.sinh φ₂) ^ 2 := by
      rw [div_pow, htdot_sq, hydot]; field_simp [hf₁, hden_ne]
    refine ⟨hsq, ?_⟩
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (mul_nonneg (sq_nonneg f₁) hrad_nonneg),
      Real.sqrt_mul (sq_nonneg f₁), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
    exact h
  · have hden_ne : Real.sin θ₂ * Real.sinh φ₂ ≠ 0 := by rw [← hfz]; exact mul_ne_zero hf₂ hz_ne
    have hsq : (tdot / zdot) ^ 2 =
        f₂ ^ 2 * (Real.sinh φ₂ ^ 2 - L) / (Real.sin θ₂ * Real.sinh φ₂) ^ 2 := by
      rw [div_pow, htdot_sq, hzdot]; field_simp [hf₂, hden_ne]
    refine ⟨hsq, ?_⟩
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (mul_nonneg (sq_nonneg f₂) hrad_nonneg),
      Real.sqrt_mul (sq_nonneg f₂), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
    exact h

/-- **Curve-level general geodesic ODEs on `Υ²`**: along any geodesic `γ` of `upsilon2Metric` on
`(a, b)` satisfying `ẏ = cos θ₂ sinh φ₂ / f₁` and `ż = sin θ₂ sinh φ₂ / f₂`, the Lagrangian `L` is
constant along `γ`, and at every `s ∈ (a, b)` where `ẏ ≠ 0` (resp. `ż ≠ 0`), both the coordinate
derivative ratio `ṫ / ẏ` (resp. `ṫ / ż`) and `deriv t_of_y` (resp. `deriv t_of_z`) for any local
differentiable reparametrization satisfy the exact squared and absolute-value geodesic ODEs. -/
theorem upsilon2_geodesic_ode (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    {γ : ℝ → U} {a b : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hgeo : (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hy_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 0) s = Real.cos (θ₂ s) * Real.sinh (φ₂ s) / f₁ ((γ s).1 2))
    (hz_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 1) s = Real.sin (θ₂ s) * Real.sinh (φ₂ s) / f₂ ((γ s).1 2)) :
    ∃ L : ℝ,
      (∀ s ∈ Ioo a b,
        f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 +
          f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
          deriv (fun r ↦ (γ r).1 2) s ^ 2 = L) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s) ^ 2 =
          f₁ ((γ s).1 2) ^ 2 * (Real.sinh (φ₂ s) ^ 2 - L) /
            (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s| =
          |f₁ ((γ s).1 2)| * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - L) /
            |Real.cos (θ₂ s) * Real.sinh (φ₂ s)| ∧
        ∀ t_of_y : ℝ → ℝ, DifferentiableAt ℝ t_of_y ((γ s).1 0) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_y ((γ r).1 0)) →
          deriv t_of_y ((γ s).1 0) ^ 2 =
            f₁ ((γ s).1 2) ^ 2 * (Real.sinh (φ₂ s) ^ 2 - L) /
              (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 ∧
          |deriv t_of_y ((γ s).1 0)| =
            |f₁ ((γ s).1 2)| * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - L) /
              |Real.cos (θ₂ s) * Real.sinh (φ₂ s)|) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s) ^ 2 =
          f₂ ((γ s).1 2) ^ 2 * (Real.sinh (φ₂ s) ^ 2 - L) /
            (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s| =
          |f₂ ((γ s).1 2)| * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - L) /
            |Real.sin (θ₂ s) * Real.sinh (φ₂ s)| ∧
        ∀ t_of_z : ℝ → ℝ, DifferentiableAt ℝ t_of_z ((γ s).1 1) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_z ((γ r).1 1)) →
          deriv t_of_z ((γ s).1 1) ^ 2 =
            f₂ ((γ s).1 2) ^ 2 * (Real.sinh (φ₂ s) ^ 2 - L) /
              (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) ^ 2 ∧
          |deriv t_of_z ((γ s).1 1)| =
            |f₂ ((γ s).1 2)| * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - L) /
              |Real.sin (θ₂ s) * Real.sinh (φ₂ s)|) := by
  have hcd := ((upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₂ hf₁ hf₂ hf₁_ne
    hf₂_ne).mp hgeo).1
  obtain ⟨_, L, hL⟩ := upsilon2_clairaut_forward U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne hgeo
  refine ⟨L, hL, fun s hs hy_ne ↦ ?_, fun s hs hz_ne ↦ ?_⟩
  · have hpt := (upsilon2_ode_pointwise (hf₁_ne (γ s).1 (γ s).2) (hf₂_ne (γ s).1 (γ s).2)
      (hy_param s hs) (hz_param s hs) (hL s hs)).1 hy_ne
    refine ⟨hpt.1, hpt.2, fun t_of_y hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hy_ne hdiff hrep]
    exact hpt
  · have hpt := (upsilon2_ode_pointwise (hf₁_ne (γ s).1 (γ s).2) (hf₂_ne (γ s).1 (γ s).2)
      (hy_param s hs) (hz_param s hs) (hL s hs)).2 hz_ne
    refine ⟨hpt.1, hpt.2, fun t_of_z hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hz_ne hdiff hrep]
    exact hpt

/-- **Signed geodesic ODEs on `Υ²` in causal timelike Clairaut angles**: along any geodesic `γ` of
`upsilon2Metric` on `(a, b)` satisfying `IsUpsilon2TimelikeAngles` with time-orientation sign `σ`,
both coordinate ratios and local reparametrizations satisfy the exact signed formulas
`dt/dy = σ f₁ cosh φ₂ / (cos θ₂ sinh φ₂)` and `dt/dz = σ f₂ cosh φ₂ / (sin θ₂ sinh φ₂)`. -/
theorem upsilon2_geodesic_ode_timelike (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c σ : ℝ} {φ₂ θ₂ : ℝ → ℝ}
    (hgeo : (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon2TimelikeAngles f₁ f₂ (fun r ↦ (γ r).1) c σ φ₂ θ₂ (Ioo a b)) :
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        σ * f₁ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ∧
      ∀ t_of_y : ℝ → ℝ, DifferentiableAt ℝ t_of_y ((γ s).1 0) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_y ((γ r).1 0)) →
        deriv t_of_y ((γ s).1 0) =
          σ * f₁ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.cos (θ₂ s) * Real.sinh (φ₂ s))) ∧
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        σ * f₂ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) ∧
      ∀ t_of_z : ℝ → ℝ, DifferentiableAt ℝ t_of_z ((γ s).1 1) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_z ((γ r).1 1)) →
        deriv t_of_z ((γ s).1 1) =
          σ * f₂ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.sin (θ₂ s) * Real.sinh (φ₂ s))) := by
  have hcd := ((upsilon2_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₁ f₂ hf₁ hf₂ hf₁_ne
    hf₂_ne).mp hgeo).1
  refine ⟨fun s hs hy_ne ↦ ?_, fun s hs hz_ne ↦ ?_⟩
  · obtain ⟨hy, _, ht⟩ := hang.2 s hs
    have hf₁s : f₁ ((γ s).1 2) ≠ 0 := hf₁_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) ≠ 0 := by
      rw [← hy]; exact mul_ne_zero hf₁s hy_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hcos_ne : Real.cos (θ₂ s) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hsh_ne : Real.sinh (φ₂ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        σ * f₁ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) := by
      have hy' : deriv (fun r ↦ (γ r).1 0) s =
          c * Real.cos (θ₂ s) * Real.sinh (φ₂ s) / f₁ ((γ s).1 2) :=
        (eq_div_iff hf₁s).mpr (by linear_combination hy)
      rw [ht, hy']; field_simp [hf₁s, hc_ne, hcos_ne, hsh_ne]
    exact ⟨hrat, fun t_of_y hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hy_ne hdiff hrep).trans hrat⟩
  · obtain ⟨_, hz, ht⟩ := hang.2 s hs
    have hf₂s : f₂ ((γ s).1 2) ≠ 0 := hf₂_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) ≠ 0 := by
      rw [← hz]; exact mul_ne_zero hf₂s hz_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hsin_ne : Real.sin (θ₂ s) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hsh_ne : Real.sinh (φ₂ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        σ * f₂ ((γ s).1 2) * Real.cosh (φ₂ s) / (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) := by
      have hz' : deriv (fun r ↦ (γ r).1 1) s =
          c * Real.sin (θ₂ s) * Real.sinh (φ₂ s) / f₂ ((γ s).1 2) :=
        (eq_div_iff hf₂s).mpr (by linear_combination hz)
      rw [ht, hz']; field_simp [hf₂s, hc_ne, hsin_ne, hsh_ne]
    exact ⟨hrat, fun t_of_z hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hz_ne hdiff hrep).trans hrat⟩

end Upsilon2ODE

/-! ### 3. General Geodesic Differential Equations on `Υ³` -/

section Upsilon3ODE

private lemma upsilon3_ode_paperParams_pointwise {f₂ f₄ βdot θdot tdot φ₃ θ₃ L : ℝ}
    (hf₂ : f₂ ≠ 0) (hf₄ : f₄ ≠ 0)
    (hβdot : βdot = Real.sin φ₃ * Real.cosh θ₃ / f₂)
    (hθdot : θdot = Real.sinh θ₃ * Real.sin φ₃ / f₄)
    (hL : -(f₂ ^ 2 * βdot ^ 2) + f₄ ^ 2 * θdot ^ 2 - tdot ^ 2 = L) :
    (βdot ≠ 0 →
      (tdot / βdot) ^ 2 =
        f₂ ^ 2 * (-L - Real.sin φ₃ ^ 2) / (Real.sin φ₃ * Real.cosh θ₃) ^ 2 ∧
      |tdot / βdot| =
        |f₂| * Real.sqrt (-L - Real.sin φ₃ ^ 2) / |Real.sin φ₃ * Real.cosh θ₃|) ∧
    (θdot ≠ 0 →
      (tdot / θdot) ^ 2 =
        f₄ ^ 2 * (-L - Real.sin φ₃ ^ 2) / (Real.sinh θ₃ * Real.sin φ₃) ^ 2 ∧
      |tdot / θdot| =
        |f₄| * Real.sqrt (-L - Real.sin φ₃ ^ 2) / |Real.sinh θ₃ * Real.sin φ₃|) := by
  have hfβ : f₂ * βdot = Real.sin φ₃ * Real.cosh θ₃ := by rw [hβdot]; field_simp [hf₂]
  have hfθ : f₄ * θdot = Real.sinh θ₃ * Real.sin φ₃ := by rw [hθdot]; field_simp [hf₄]
  have htdot_sq : tdot ^ 2 = -L - Real.sin φ₃ ^ 2 := by
    have hdiff : -(f₂ ^ 2 * βdot ^ 2) + f₄ ^ 2 * θdot ^ 2 = -(Real.sin φ₃ ^ 2) := by
      calc -(f₂ ^ 2 * βdot ^ 2) + f₄ ^ 2 * θdot ^ 2
          = -((f₂ * βdot) ^ 2) + (f₄ * θdot) ^ 2 := by ring
        _ = -((Real.cosh θ₃ ^ 2 - Real.sinh θ₃ ^ 2) * Real.sin φ₃ ^ 2) := by
            rw [hfβ, hfθ]; ring
        _ = -(Real.sin φ₃ ^ 2) := by rw [Real.cosh_sq_sub_sinh_sq, one_mul]
    linarith
  have hrad_nonneg : 0 ≤ -L - Real.sin φ₃ ^ 2 := by linarith [sq_nonneg tdot]
  refine ⟨fun hβ_ne ↦ ?_, fun hθ_ne ↦ ?_⟩
  · have hden_ne : Real.sin φ₃ * Real.cosh θ₃ ≠ 0 := by rw [← hfβ]; exact mul_ne_zero hf₂ hβ_ne
    have hsq : (tdot / βdot) ^ 2 =
        f₂ ^ 2 * (-L - Real.sin φ₃ ^ 2) / (Real.sin φ₃ * Real.cosh θ₃) ^ 2 := by
      rw [div_pow, htdot_sq, hβdot]; field_simp [hf₂, hden_ne]
    refine ⟨hsq, ?_⟩
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (mul_nonneg (sq_nonneg f₂) hrad_nonneg),
      Real.sqrt_mul (sq_nonneg f₂), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
    exact h
  · have hden_ne : Real.sinh θ₃ * Real.sin φ₃ ≠ 0 := by rw [← hfθ]; exact mul_ne_zero hf₄ hθ_ne
    have hsq : (tdot / θdot) ^ 2 =
        f₄ ^ 2 * (-L - Real.sin φ₃ ^ 2) / (Real.sinh θ₃ * Real.sin φ₃) ^ 2 := by
      rw [div_pow, htdot_sq, hθdot]; field_simp [hf₄, hden_ne]
    refine ⟨hsq, ?_⟩
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (mul_nonneg (sq_nonneg f₄) hrad_nonneg),
      Real.sqrt_mul (sq_nonneg f₄), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
    exact h

/-- **Curve-level general geodesic ODEs on `Υ³` for the `(sin φ₃ cosh θ₃, sinh θ₃ sin φ₃)` angle
equations**: along any geodesic `γ` of `upsilon3Metric` on `(a, b)` satisfying
`β̇ = sin φ₃ cosh θ₃ / f₂` and `θ̇ = sinh θ₃ sin φ₃ / f₄`, the Lagrangian `L` is constant along `γ`,
and at every `s ∈ (a, b)` where `β̇ ≠ 0` (resp. `θ̇ ≠ 0`), both the coordinate derivative ratio
`ṫ / β̇` (resp. `ṫ / θ̇`) and any local differentiable reparametrization `t_of_β` (resp. `t_of_θ`)
satisfy the exact real squared and absolute-value ODEs with nonnegative radicand `-L - sin² φ₃`. -/
theorem upsilon3_geodesic_ode_paperParams (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hβ_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 0) s = Real.sin (φ₃ s) * Real.cosh (θ₃ s) / f₂ ((γ s).1 2))
    (hθ_param : ∀ s ∈ Ioo a b,
      deriv (fun r ↦ (γ r).1 1) s = Real.sinh (θ₃ s) * Real.sin (φ₃ s) / f₄ ((γ s).1 2)) :
    ∃ L : ℝ,
      (∀ s ∈ Ioo a b,
        -(f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2) +
          f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
          deriv (fun r ↦ (γ r).1 2) s ^ 2 = L) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s) ^ 2 =
          f₂ ((γ s).1 2) ^ 2 * (-L - Real.sin (φ₃ s) ^ 2) /
            (Real.sin (φ₃ s) * Real.cosh (θ₃ s)) ^ 2 ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s| =
          |f₂ ((γ s).1 2)| * Real.sqrt (-L - Real.sin (φ₃ s) ^ 2) /
            |Real.sin (φ₃ s) * Real.cosh (θ₃ s)| ∧
        ∀ t_of_β : ℝ → ℝ, DifferentiableAt ℝ t_of_β ((γ s).1 0) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_β ((γ r).1 0)) →
          deriv t_of_β ((γ s).1 0) ^ 2 =
            f₂ ((γ s).1 2) ^ 2 * (-L - Real.sin (φ₃ s) ^ 2) /
              (Real.sin (φ₃ s) * Real.cosh (θ₃ s)) ^ 2 ∧
          |deriv t_of_β ((γ s).1 0)| =
            |f₂ ((γ s).1 2)| * Real.sqrt (-L - Real.sin (φ₃ s) ^ 2) /
              |Real.sin (φ₃ s) * Real.cosh (θ₃ s)|) ∧
      (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
        (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s) ^ 2 =
          f₄ ((γ s).1 2) ^ 2 * (-L - Real.sin (φ₃ s) ^ 2) /
            (Real.sinh (θ₃ s) * Real.sin (φ₃ s)) ^ 2 ∧
        |deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s| =
          |f₄ ((γ s).1 2)| * Real.sqrt (-L - Real.sin (φ₃ s) ^ 2) /
            |Real.sinh (θ₃ s) * Real.sin (φ₃ s)| ∧
        ∀ t_of_θ : ℝ → ℝ, DifferentiableAt ℝ t_of_θ ((γ s).1 1) →
          (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_θ ((γ r).1 1)) →
          deriv t_of_θ ((γ s).1 1) ^ 2 =
            f₄ ((γ s).1 2) ^ 2 * (-L - Real.sin (φ₃ s) ^ 2) /
              (Real.sinh (θ₃ s) * Real.sin (φ₃ s)) ^ 2 ∧
          |deriv t_of_θ ((γ s).1 1)| =
            |f₄ ((γ s).1 2)| * Real.sqrt (-L - Real.sin (φ₃ s) ^ 2) /
              |Real.sinh (θ₃ s) * Real.sin (φ₃ s)|) := by
  have hcd := ((upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₂ f₄ hf₂ hf₄ hf₂_ne
    hf₄_ne).mp hgeo).1
  obtain ⟨_, L, hL⟩ := upsilon3_clairaut_forward U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne hgeo
  refine ⟨L, hL, fun s hs hβ_ne ↦ ?_, fun s hs hθ_ne ↦ ?_⟩
  · have hpt := (upsilon3_ode_paperParams_pointwise (hf₂_ne (γ s).1 (γ s).2)
      (hf₄_ne (γ s).1 (γ s).2) (hβ_param s hs) (hθ_param s hs) (hL s hs)).1 hβ_ne
    refine ⟨hpt.1, hpt.2, fun t_of_β hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hβ_ne hdiff hrep]
    exact hpt
  · have hpt := (upsilon3_ode_paperParams_pointwise (hf₂_ne (γ s).1 (γ s).2)
      (hf₄_ne (γ s).1 (γ s).2) (hβ_param s hs) (hθ_param s hs) (hL s hs)).2 hθ_ne
    refine ⟨hpt.1, hpt.2, fun t_of_θ hdiff hrep ↦ ?_⟩
    rw [geodesic_reparam_deriv_eq_ratio hcd hs hθ_ne hdiff hrep]
    exact hpt

/-- **Curve-level signed geodesic ODEs on `Υ³` in the restricted unit-timelike Clairaut angle
parametrization**: along any geodesic `γ` of `upsilon3Metric` on `(a, b)` satisfying
`IsUpsilon3PaperAngles`, both coordinate ratios and local reparametrizations satisfy
`dt/dβ = f₂ cos φ₃ / (sin φ₃ cosh θ₃)` and `dt/dθ = f₄ cos φ₃ / (sinh θ₃ sin φ₃)`. -/
theorem upsilon3_geodesic_ode_paperAngles (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon3PaperAngles f₂ f₄ (fun r ↦ (γ r).1) φ₃ θ₃ (Ioo a b)) :
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₂ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sin (φ₃ s) * Real.cosh (θ₃ s)) ∧
      ∀ t_of_β : ℝ → ℝ, DifferentiableAt ℝ t_of_β ((γ s).1 0) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_β ((γ r).1 0)) →
        deriv t_of_β ((γ s).1 0) =
          f₂ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sin (φ₃ s) * Real.cosh (θ₃ s))) ∧
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sinh (θ₃ s) * Real.sin (φ₃ s)) ∧
      ∀ t_of_θ : ℝ → ℝ, DifferentiableAt ℝ t_of_θ ((γ s).1 1) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_θ ((γ r).1 1)) →
        deriv t_of_θ ((γ s).1 1) =
          f₄ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sinh (θ₃ s) * Real.sin (φ₃ s))) := by
  have hcd := ((upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₂ f₄ hf₂ hf₄ hf₂_ne
    hf₄_ne).mp hgeo).1
  refine ⟨fun s hs hβ_ne ↦ ?_, fun s hs hθ_ne ↦ ?_⟩
  · obtain ⟨hβ, _, ht⟩ := hang s hs
    have hf₂s : f₂ ((γ s).1 2) ≠ 0 := hf₂_ne (γ s).1 (γ s).2
    have hden_ne : Real.sin (φ₃ s) * Real.cosh (θ₃ s) ≠ 0 := by
      rw [← hβ]; exact mul_ne_zero hf₂s hβ_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₂ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sin (φ₃ s) * Real.cosh (θ₃ s)) := by
      have hβ' : deriv (fun r ↦ (γ r).1 0) s =
          Real.sin (φ₃ s) * Real.cosh (θ₃ s) / f₂ ((γ s).1 2) :=
        (eq_div_iff hf₂s).mpr (by linear_combination hβ)
      rw [ht, hβ']; field_simp [hf₂s, hden_ne]
    exact ⟨hrat, fun t_of_β hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hβ_ne hdiff hrep).trans hrat⟩
  · obtain ⟨_, hθ, ht⟩ := hang s hs
    have hf₄s : f₄ ((γ s).1 2) ≠ 0 := hf₄_ne (γ s).1 (γ s).2
    have hden_ne : Real.sinh (θ₃ s) * Real.sin (φ₃ s) ≠ 0 := by
      rw [← hθ]; exact mul_ne_zero hf₄s hθ_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.cos (φ₃ s) / (Real.sinh (θ₃ s) * Real.sin (φ₃ s)) := by
      have hθ' : deriv (fun r ↦ (γ r).1 1) s =
          Real.sinh (θ₃ s) * Real.sin (φ₃ s) / f₄ ((γ s).1 2) :=
        (eq_div_iff hf₄s).mpr (by linear_combination hθ)
      rw [ht, hθ']; field_simp [hf₄s, hden_ne]
    exact ⟨hrat, fun t_of_θ hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hθ_ne hdiff hrep).trans hrat⟩

/-- **Curve-level signed geodesic ODEs on `Υ³` in universal timelike Clairaut angles**: along any
geodesic `γ` of `upsilon3Metric` on `(a, b)` satisfying `IsUpsilon3TimelikeAngles`, both coordinate
ratios and local reparametrizations satisfy `dt/dβ = f₂ cos θ₃ / sin θ₃` and
`dt/dθ = f₄ cosh φ₃ cos θ₃ / sinh φ₃`. -/
theorem upsilon3_geodesic_ode_timelike (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
    (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
    (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
    (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
    {γ : ℝ → U} {a b c : ℝ} {φ₃ θ₃ : ℝ → ℝ}
    (hgeo : (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo a b))
    (hang : IsUpsilon3TimelikeAngles f₂ f₄ (fun r ↦ (γ r).1) c φ₃ θ₃ (Ioo a b)) :
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 0) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₂ ((γ s).1 2) * Real.cos (θ₃ s) / Real.sin (θ₃ s) ∧
      ∀ t_of_β : ℝ → ℝ, DifferentiableAt ℝ t_of_β ((γ s).1 0) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_β ((γ r).1 0)) →
        deriv t_of_β ((γ s).1 0) = f₂ ((γ s).1 2) * Real.cos (θ₃ s) / Real.sin (θ₃ s)) ∧
    (∀ s ∈ Ioo a b, deriv (fun r ↦ (γ r).1 1) s ≠ 0 →
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.cosh (φ₃ s) * Real.cos (θ₃ s) / Real.sinh (φ₃ s) ∧
      ∀ t_of_θ : ℝ → ℝ, DifferentiableAt ℝ t_of_θ ((γ s).1 1) →
        (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_θ ((γ r).1 1)) →
        deriv t_of_θ ((γ s).1 1) =
          f₄ ((γ s).1 2) * Real.cosh (φ₃ s) * Real.cos (θ₃ s) / Real.sinh (φ₃ s)) := by
  have hcd := ((upsilon3_isPseudoGeodesicCurveOn_iff_eulerLagrange U f₂ f₄ hf₂ hf₄ hf₂_ne
    hf₄_ne).mp hgeo).1
  refine ⟨fun s hs hβ_ne ↦ ?_, fun s hs hθ_ne ↦ ?_⟩
  · obtain ⟨_, hβ, ht⟩ := hang s hs
    have hf₂s : f₂ ((γ s).1 2) ≠ 0 := hf₂_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) ≠ 0 := by
      rw [← hβ]; exact mul_ne_zero hf₂s hβ_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
    have hch_ne : Real.cosh (φ₃ s) ≠ 0 := (Real.cosh_pos _).ne'
    have hsin_ne : Real.sin (θ₃ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s =
        f₂ ((γ s).1 2) * Real.cos (θ₃ s) / Real.sin (θ₃ s) := by
      have hβ' : deriv (fun r ↦ (γ r).1 0) s =
          c * Real.cosh (φ₃ s) * Real.sin (θ₃ s) / f₂ ((γ s).1 2) :=
        (eq_div_iff hf₂s).mpr (by linear_combination hβ)
      rw [ht, hβ']; field_simp [hf₂s, hc_ne, hch_ne, hsin_ne]
    exact ⟨hrat, fun t_of_β hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hβ_ne hdiff hrep).trans hrat⟩
  · obtain ⟨hθ, _, ht⟩ := hang s hs
    have hf₄s : f₄ ((γ s).1 2) ≠ 0 := hf₄_ne (γ s).1 (γ s).2
    have hprod_ne : c * Real.sinh (φ₃ s) ≠ 0 := by rw [← hθ]; exact mul_ne_zero hf₄s hθ_ne
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hsh_ne : Real.sinh (φ₃ s) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hrat : deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s =
        f₄ ((γ s).1 2) * Real.cosh (φ₃ s) * Real.cos (θ₃ s) / Real.sinh (φ₃ s) := by
      have hθ' : deriv (fun r ↦ (γ r).1 1) s = c * Real.sinh (φ₃ s) / f₄ ((γ s).1 2) :=
        (eq_div_iff hf₄s).mpr (by linear_combination hθ)
      rw [ht, hθ']; field_simp [hf₄s, hc_ne, hsh_ne]
    exact ⟨hrat, fun t_of_θ hdiff hrep ↦
      (geodesic_reparam_deriv_eq_ratio hcd hs hθ_ne hdiff hrep).trans hrat⟩

end Upsilon3ODE

end Papers.arxiv_2108_00224
