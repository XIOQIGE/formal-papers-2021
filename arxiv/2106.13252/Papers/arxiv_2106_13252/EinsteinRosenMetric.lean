module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert F. Penna, "Einstein–Rosen waves and
   the Geroch group", arXiv:2106.13252 (arXiv:2106.13252v1), https://arxiv.org/abs/2106.13252,
   DOI: https://doi.org/10.1063/5.0061929. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselQuadraticSum
public import PaperLib.Geometry.Lorentzian.WeylCylindrical

/-!
# The Einstein–Rosen Cylindrical Gravitational Wave Metric

This module formalizes Section 2 (and the physical and geometric properties stated in Section 1) of
Robert F. Penna's *Einstein–Rosen waves and the Geroch group* (`arXiv:2106.13252v1`), constructing
the exact Einstein–Rosen cylindrical gravitational wave metric with wave number `k : ℝ` on the
four-dimensional Weyl cylindrical spacetime manifold
`WeylCylindricalSpace = ℝ × WeylPosReal × WeylAngleCircle × ℝ` (`(t, ρ, φ, z)` with `ρ > 0` and
`φ ∈ ℝ ⧸ 2πℤ`):
$$ds^2 = e^{2\gamma - 2\psi}(-dt^2 + d\rho^2) + e^{-2\psi}\rho^2 d\phi^2 + e^{2\psi} dz^2,$$
where at wave number `k = 1` (`t → k t`, `ρ → k ρ` for general constant `k : ℝ`),
$$\psi(t, \rho) = J_0(k\rho)\cos(kt), \qquad
  \gamma(t, \rho) = \frac{1}{2}(k\rho)^2 J_0(k\rho)^2 + \frac{1}{2}(k\rho)^2 J_1(k\rho)^2
    - (k\rho) J_0(k\rho) J_1(k\rho) \cos^2(kt).$$
All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `einsteinRosenPsi`, `einsteinRosenPsi_def`, `einsteinRosenGamma`, `einsteinRosenGamma_def`:
  metric potentials `ψ` and `γ` for arbitrary constant wave number `k : ℝ`, together with `k = 1`
  specializations `einsteinRosenPsi_one`, `einsteinRosenGamma_one`, wave-number scaling
  `einsteinRosenPsi_eq_one_mul`, `einsteinRosenGamma_eq_one_mul`, axis boundary values
  `einsteinRosenPsi_zero_right`, `einsteinRosenGamma_zero_right`, `einsteinRosenPsi_one_zero_right`,
  and time-periodicity `einsteinRosenPsi_periodic_t`, `einsteinRosenGamma_periodic_t`,
  `einsteinRosenPsi_one_periodic_t`, `einsteinRosenGamma_one_periodic_t`.
* `contDiff_einsteinRosenPsi`, `contDiff_einsteinRosenGamma`, `contDiffOn_einsteinRosenPsi`,
  `contDiffOn_einsteinRosenGamma`: global `C^∞` smoothness on `ℝ × ℝ` and restriction to
  `ℝ × (0, ∞)`.
* `hasDerivAt_einsteinRosenPsi_t`, `deriv_einsteinRosenPsi_t`, `hasDerivAt_einsteinRosenPsi_rho`,
  `deriv_einsteinRosenPsi_rho`, `deriv_deriv_einsteinRosenPsi_t`,
  `deriv_deriv_einsteinRosenPsi_rho`, `mul_wave_einsteinRosenPsi`, `wave_einsteinRosenPsi`,
  `hasDerivAt_einsteinRosenGamma_t`, `deriv_einsteinRosenGamma_t`,
  `hasDerivAt_einsteinRosenGamma_rho`, `deriv_einsteinRosenGamma_rho`: exact `(1 + 1)`-dimensional
  cylindrical wave equation and first-order quadrature PDEs on `ℝ × ℝ`.
* `einsteinRosenMetric`, `einsteinRosenMetric_def`, `einsteinRosenMetric_apply`,
  `einsteinRosenMetric_basis`, `signature_einsteinRosenMetric`,
  `isLorentzianMetric_einsteinRosenMetric`: smooth Lorentzian metric of signature `(3, 1)` on
  `WeylCylindricalSpace`.
* `ricciTensor_einsteinRosenMetric_eq_zero`, `scalarCurvature_einsteinRosenMetric_eq_zero`: exact
  vacuum Einstein equations `Ric = 0` and scalar flatness `R = 0` everywhere on
  `WeylCylindricalSpace`.
* `isKillingField_einsteinRosenMetric_weylDphi`, `isKillingField_einsteinRosenMetric_weylDz`,
  `Lorentzian.mlieBracket_weylDphi_weylDz`, `isSpacelikeVector_weylDphi_einsteinRosenMetric`,
  `isSpacelikeVector_weylDz_einsteinRosenMetric`, `isTimelikeVector_weylDt_einsteinRosenMetric`,
  `einsteinRosenMetric_periodic_t`, `einsteinRosenMetric_one_periodic_t`: commuting spacelike
  Killing symmetries, causal character, and time-periodicity of the metric.
* `not_isKillingField_weylDt_einsteinRosenMetric`, `isKillingField_weylDt_einsteinRosenMetric_iff`,
  `curvatureTensor_einsteinRosenMetric_dt_dz_dt`,
  `curvatureTensor_einsteinRosenMetric_coord_witness`,
  `curvatureTensor_einsteinRosenMetric_ne_zero`, `einsteinRosenWave_k_one_summary`:
  non-stationarity and nonvanishing Riemann curvature for every nonzero wave number `k ≠ 0`, plus
  the bundled `k = 1` summary.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Section 1 (lines 102–104): vacuum Einstein solution with two commuting Killing vectors that is
    not stationary.
  - Section 2 (`\eqref{eq:metric}`–`\eqref{eq:gamma}`, lines 109–129): explicit Weyl canonical
    metric `ds²`, Bessel potentials `ψ` and `γ`, radial/angular/temporal/axial domains,
    `t`-periodicity, commuting spacelike Killing vector fields `∂_φ` and `∂_z`, and restoration of
    arbitrary constant wave number `k` via `t → k t`, `ρ → k ρ`.
  - Section 3 (line 143): axis boundary value `ψ(t, 0) = cos t` at `k = 1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Bundle CovariantDerivative Function Lorentzian Manifold Set TauCeti.Manifold VectorField
open scoped ContDiff Lorentzian Manifold Topology

/-! ### 1. Metric Potentials, Wave-Number Scaling, Boundary Values, and Periodicity -/

/-- The Einstein–Rosen cylindrical wave potential `ψ_k(t, ρ) = J_0(k ρ) cos(k t)` with constant
wave number `k : ℝ`. -/
def einsteinRosenPsi (k t ρ : ℝ) : ℝ :=
  Real.besselJ 0 (k * ρ) * Real.cos (k * t)

/-- Unfolding equation for `einsteinRosenPsi`. -/
theorem einsteinRosenPsi_def (k t ρ : ℝ) :
    einsteinRosenPsi k t ρ = Real.besselJ 0 (k * ρ) * Real.cos (k * t) := by rfl

/-- At unit wave number `k = 1`, `einsteinRosenPsi 1 t ρ = J_0(ρ) cos t`. -/
theorem einsteinRosenPsi_one (t ρ : ℝ) :
    einsteinRosenPsi 1 t ρ = Real.besselJ 0 ρ * Real.cos t := by
  simp [einsteinRosenPsi_def]

/-- The Einstein–Rosen metric function
`γ_k(t, ρ) = (1/2)(k ρ)² J_0(k ρ)² + (1/2)(k ρ)² J_1(k ρ)² - (k ρ) J_0(k ρ) J_1(k ρ) cos²(k t)`
with constant wave number `k : ℝ`. -/
def einsteinRosenGamma (k t ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 0 (k * ρ) ^ 2 +
    (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 1 (k * ρ) ^ 2 -
    (k * ρ) * Real.besselJ 0 (k * ρ) * Real.besselJ 1 (k * ρ) * Real.cos (k * t) ^ 2

/-- Unfolding equation for `einsteinRosenGamma`. -/
theorem einsteinRosenGamma_def (k t ρ : ℝ) :
    einsteinRosenGamma k t ρ =
      (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 0 (k * ρ) ^ 2 +
        (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 1 (k * ρ) ^ 2 -
        (k * ρ) * Real.besselJ 0 (k * ρ) * Real.besselJ 1 (k * ρ) * Real.cos (k * t) ^ 2 := by
  rfl

/-- At unit wave number `k = 1`,
`einsteinRosenGamma 1 t ρ = (1/2) ρ² J_0(ρ)² + (1/2) ρ² J_1(ρ)² - ρ J_0(ρ) J_1(ρ) cos² t`. -/
theorem einsteinRosenGamma_one (t ρ : ℝ) :
    einsteinRosenGamma 1 t ρ =
      (1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 0 ρ ^ 2 +
        (1 / 2 : ℝ) * ρ ^ 2 * Real.besselJ 1 ρ ^ 2 -
        ρ * Real.besselJ 0 ρ * Real.besselJ 1 ρ * Real.cos t ^ 2 := by
  simp [einsteinRosenGamma_def]

/-- Wave-number rescaling `ψ_k(t, ρ) = ψ_1(k t, k ρ)`. -/
theorem einsteinRosenPsi_eq_one_mul (k t ρ : ℝ) :
    einsteinRosenPsi k t ρ = einsteinRosenPsi 1 (k * t) (k * ρ) := by
  simp [einsteinRosenPsi_def]

/-- Wave-number rescaling `γ_k(t, ρ) = γ_1(k t, k ρ)`. -/
theorem einsteinRosenGamma_eq_one_mul (k t ρ : ℝ) :
    einsteinRosenGamma k t ρ = einsteinRosenGamma 1 (k * t) (k * ρ) := by
  simp [einsteinRosenGamma_def]

/-- Axis boundary value `ψ_k(t, 0) = cos(k t)` on the symmetry axis `ρ = 0`. -/
@[simp, grind =] theorem einsteinRosenPsi_zero_right (k t : ℝ) :
    einsteinRosenPsi k t 0 = Real.cos (k * t) := by
  simp [einsteinRosenPsi_def]

/-- Axis boundary value `γ_k(t, 0) = 0` on the symmetry axis `ρ = 0`, ensuring absence of conical
excess along the axis. -/
@[simp, grind =] theorem einsteinRosenGamma_zero_right (k t : ℝ) :
    einsteinRosenGamma k t 0 = 0 := by
  simp [einsteinRosenGamma_def]

/-- Unit-wave-number axis value `ψ_1(t, 0) = cos t`, whose complexification yields the monodromy
function `m(τ) = cos τ`. -/
theorem einsteinRosenPsi_one_zero_right (t : ℝ) :
    einsteinRosenPsi 1 t 0 = Real.cos t := by
  simp

/-- Zero-wave-number value `ψ_0(t, ρ) = 1`. -/
@[simp, grind =] theorem einsteinRosenPsi_zero_left (t ρ : ℝ) :
    einsteinRosenPsi 0 t ρ = 1 := by
  simp [einsteinRosenPsi_def]

/-- Zero-wave-number value `γ_0(t, ρ) = 0`. -/
@[simp, grind =] theorem einsteinRosenGamma_zero_left (t ρ : ℝ) :
    einsteinRosenGamma 0 t ρ = 0 := by
  simp [einsteinRosenGamma_def]

/-- Time-periodicity of `einsteinRosenPsi k` with period `2π / k` for every `k ≠ 0`. -/
theorem einsteinRosenPsi_periodic_t {k : ℝ} (hk : k ≠ 0) (t ρ : ℝ) :
    einsteinRosenPsi k (t + 2 * Real.pi / k) ρ = einsteinRosenPsi k t ρ := by
  rw [einsteinRosenPsi_def, einsteinRosenPsi_def]
  have harg : k * (t + 2 * Real.pi / k) = k * t + 2 * Real.pi := by
    field_simp [hk]
  rw [harg, Real.cos_add_two_pi]

/-- Time-periodicity of `einsteinRosenGamma k` with period `2π / k` for every `k ≠ 0`. -/
theorem einsteinRosenGamma_periodic_t {k : ℝ} (hk : k ≠ 0) (t ρ : ℝ) :
    einsteinRosenGamma k (t + 2 * Real.pi / k) ρ = einsteinRosenGamma k t ρ := by
  rw [einsteinRosenGamma_def, einsteinRosenGamma_def]
  have harg : k * (t + 2 * Real.pi / k) = k * t + 2 * Real.pi := by
    field_simp [hk]
  rw [harg, Real.cos_add_two_pi]

/-- Time-periodicity `ψ_1(t + 2π, ρ) = ψ_1(t, ρ)` at unit wave number `k = 1`. -/
theorem einsteinRosenPsi_one_periodic_t (t ρ : ℝ) :
    einsteinRosenPsi 1 (t + 2 * Real.pi) ρ = einsteinRosenPsi 1 t ρ := by
  simpa using einsteinRosenPsi_periodic_t one_ne_zero t ρ

/-- Time-periodicity `γ_1(t + 2π, ρ) = γ_1(t, ρ)` at unit wave number `k = 1`. -/
theorem einsteinRosenGamma_one_periodic_t (t ρ : ℝ) :
    einsteinRosenGamma 1 (t + 2 * Real.pi) ρ = einsteinRosenGamma 1 t ρ := by
  simpa using einsteinRosenGamma_periodic_t one_ne_zero t ρ

/-! ### 2. Global `C^∞` Smoothness -/

/-- The uncurried potential `(t, ρ) ↦ einsteinRosenPsi k t ρ` is globally `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_einsteinRosenPsi (k : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (einsteinRosenPsi k)) := by
  have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by
    simpa using Real.contDiff_besselJ_natCast 0
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.besselJ 0 (k * p.2)) :=
    hJ0.comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos (k * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  exact h1.mul h2

/-- The uncurried metric function `(t, ρ) ↦ einsteinRosenGamma k t ρ` is globally `C^∞` on
`ℝ × ℝ`. -/
theorem contDiff_einsteinRosenGamma (k : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (einsteinRosenGamma k)) := by
  have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by
    simpa using Real.contDiff_besselJ_natCast 0
  have hJ1 : ContDiff ℝ ∞ (Real.besselJ 1) := by
    simpa using Real.contDiff_besselJ_natCast 1
  have hkr : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ k * p.2) := contDiff_const.mul contDiff_snd
  have hb0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.besselJ 0 (k * p.2)) := hJ0.comp hkr
  have hb1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.besselJ 1 (k * p.2)) := hJ1.comp hkr
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos (k * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have ht1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (k * p.2) ^ 2 * Real.besselJ 0 (k * p.2) ^ 2) :=
    (contDiff_const.mul (hkr.pow 2)).mul (hb0.pow 2)
  have ht2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (k * p.2) ^ 2 * Real.besselJ 1 (k * p.2) ^ 2) :=
    (contDiff_const.mul (hkr.pow 2)).mul (hb1.pow 2)
  have ht3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (k * p.2) * Real.besselJ 0 (k * p.2) * Real.besselJ 1 (k * p.2) *
        Real.cos (k * p.1) ^ 2) :=
    ((hkr.mul hb0).mul hb1).mul (hcos.pow 2)
  exact (ht1.add ht2).sub ht3

/-- Smoothness of `einsteinRosenPsi k` on the open half-plane `ℝ × (0, ∞)`. -/
theorem contDiffOn_einsteinRosenPsi (k : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (einsteinRosenPsi k)) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiff_einsteinRosenPsi k).contDiffOn

/-- Smoothness of `einsteinRosenGamma k` on the open half-plane `ℝ × (0, ∞)`. -/
theorem contDiffOn_einsteinRosenGamma (k : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (einsteinRosenGamma k)) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiff_einsteinRosenGamma k).contDiffOn

/-! ### 3. Exact Cylindrical Wave Equation and First-Order Quadrature PDEs -/

/-- Time derivative `HasDerivAt` for `einsteinRosenPsi`:
`∂_t ψ_k(t, ρ) = -k J_0(k ρ) sin(k t)`. -/
theorem hasDerivAt_einsteinRosenPsi_t (k t ρ : ℝ) :
    HasDerivAt (fun s ↦ einsteinRosenPsi k s ρ)
      (-k * Real.besselJ 0 (k * ρ) * Real.sin (k * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * t) * k) t :=
    (Real.hasDerivAt_cos (k * t)).comp t hlin
  exact (hcos.const_mul (Real.besselJ 0 (k * ρ))).congr_deriv (by ring)

/-- Pointwise time derivative `∂_t ψ_k(t, ρ) = -k J_0(k ρ) sin(k t)`. -/
theorem deriv_einsteinRosenPsi_t (k t ρ : ℝ) :
    deriv (fun s ↦ einsteinRosenPsi k s ρ) t =
      -k * Real.besselJ 0 (k * ρ) * Real.sin (k * t) :=
  (hasDerivAt_einsteinRosenPsi_t k t ρ).deriv

/-- Radial derivative `HasDerivAt` for `einsteinRosenPsi`:
`∂_ρ ψ_k(t, ρ) = -k J_1(k ρ) cos(k t)`. -/
theorem hasDerivAt_einsteinRosenPsi_rho (k t ρ : ℝ) :
    HasDerivAt (fun s ↦ einsteinRosenPsi k t s)
      (-k * Real.besselJ 1 (k * ρ) * Real.cos (k * t)) ρ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have hb0 : HasDerivAt (fun s : ℝ ↦ Real.besselJ 0 (k * s)) (-Real.besselJ 1 (k * ρ) * k) ρ :=
    (Real.hasDerivAt_besselJ_zero (k * ρ)).comp ρ hlin
  exact (hb0.mul_const (Real.cos (k * t))).congr_deriv (by ring)

/-- Pointwise radial derivative `∂_ρ ψ_k(t, ρ) = -k J_1(k ρ) cos(k t)`. -/
theorem deriv_einsteinRosenPsi_rho (k t ρ : ℝ) :
    deriv (fun s ↦ einsteinRosenPsi k t s) ρ =
      -k * Real.besselJ 1 (k * ρ) * Real.cos (k * t) :=
  (hasDerivAt_einsteinRosenPsi_rho k t ρ).deriv

/-- Second time derivative `∂_t² ψ_k(t, ρ) = -k² J_0(k ρ) cos(k t)`. -/
theorem deriv_deriv_einsteinRosenPsi_t (k t ρ : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k u ρ) s) t =
      -k ^ 2 * Real.besselJ 0 (k * ρ) * Real.cos (k * t) := by
  have heq : (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k u ρ) s) =
      fun s ↦ (-k * Real.besselJ 0 (k * ρ)) * Real.sin (k * s) := by
    funext s
    rw [deriv_einsteinRosenPsi_t]
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (Real.cos (k * t) * k) t :=
    (Real.hasDerivAt_sin (k * t)).comp t hlin
  exact ((hsin.const_mul (-k * Real.besselJ 0 (k * ρ))).deriv).trans (by ring)

/-- Second radial derivative `∂_ρ² ψ_k(t, ρ) = k² J_0''(k ρ) cos(k t)`. -/
theorem deriv_deriv_einsteinRosenPsi_rho (k t ρ : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k t u) s) ρ =
      k ^ 2 * deriv (deriv (Real.besselJ 0)) (k * ρ) * Real.cos (k * t) := by
  have heq : (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k t u) s) =
      fun s ↦ k * deriv (Real.besselJ 0) (k * s) * Real.cos (k * t) := by
    funext s
    rw [deriv_einsteinRosenPsi_rho, Real.deriv_besselJ_zero]
    ring
  rw [heq]
  have hd_b1 : DifferentiableAt ℝ (Real.besselJ 1) (k * ρ) := by
    simpa using (Real.analyticAt_besselJ_natCast 1 (k * ρ)).differentiableAt
  have hd_dJ0 : HasDerivAt (deriv (Real.besselJ 0))
      (deriv (deriv (Real.besselJ 0)) (k * ρ)) (k * ρ) := by
    have hd : DifferentiableAt ℝ (deriv (Real.besselJ 0)) (k * ρ) := by
      rw [funext Real.deriv_besselJ_zero]
      exact hd_b1.neg
    exact hd.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have hcomp : HasDerivAt (fun s : ℝ ↦ deriv (Real.besselJ 0) (k * s))
      (deriv (deriv (Real.besselJ 0)) (k * ρ) * k) ρ :=
    hd_dJ0.comp ρ hlin
  exact (((hcomp.const_mul k).mul_const (Real.cos (k * t))).deriv).trans (by ring)

/-- Cleared-denominator `(1 + 1)`-dimensional cylindrical wave equation
`ρ (∂_t² ψ_k - ∂_ρ² ψ_k) = ∂_ρ ψ_k`, valid globally for all `(k, t, ρ) ∈ ℝ³` (including `ρ = 0`). -/
theorem mul_wave_einsteinRosenPsi (k t ρ : ℝ) :
    ρ * (deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k u ρ) s) t -
        deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k t u) s) ρ) =
      deriv (fun s ↦ einsteinRosenPsi k t s) ρ := by
  rw [deriv_deriv_einsteinRosenPsi_t, deriv_deriv_einsteinRosenPsi_rho,
    deriv_einsteinRosenPsi_rho]
  have hode := Real.besselJ_zero_ode (k * ρ)
  rw [Real.deriv_besselJ_zero] at hode
  linear_combination -k * Real.cos (k * t) * hode

/-- Exact `(1 + 1)`-dimensional cylindrical wave equation
`∂_t² ψ_k - ∂_ρ² ψ_k - ρ⁻¹ ∂_ρ ψ_k = 0` for all `k, t : ℝ` and `ρ ≠ 0`. -/
theorem wave_einsteinRosenPsi (k t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k u ρ) s) t -
      deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k t u) s) ρ -
      ρ⁻¹ * deriv (fun s ↦ einsteinRosenPsi k t s) ρ = 0 := by
  have hmul := mul_wave_einsteinRosenPsi k t ρ
  field_simp [hρ]
  linear_combination hmul

/-- Time derivative `HasDerivAt` for `einsteinRosenGamma`:
`∂_t γ_k = 2 ρ (∂_t ψ_k)(∂_ρ ψ_k)` everywhere on `ℝ × ℝ`. -/
theorem hasDerivAt_einsteinRosenGamma_t (k t ρ : ℝ) :
    HasDerivAt (fun s ↦ einsteinRosenGamma k s ρ)
      (2 * ρ * deriv (fun s ↦ einsteinRosenPsi k s ρ) t *
        deriv (fun s ↦ einsteinRosenPsi k t s) ρ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * t) * k) t :=
    (Real.hasDerivAt_cos (k * t)).comp t hlin
  have hcos_sq : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s) ^ 2)
      (2 * Real.cos (k * t) * (-Real.sin (k * t) * k)) t :=
    (hcos.pow 2).congr_deriv (by norm_num)
  let c0 : ℝ := (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 0 (k * ρ) ^ 2 +
    (1 / 2 : ℝ) * (k * ρ) ^ 2 * Real.besselJ 1 (k * ρ) ^ 2
  let c1 : ℝ := (k * ρ) * Real.besselJ 0 (k * ρ) * Real.besselJ 1 (k * ρ)
  have hmain : HasDerivAt (fun s ↦ c0 - c1 * Real.cos (k * s) ^ 2)
      (0 - c1 * (2 * Real.cos (k * t) * (-Real.sin (k * t) * k))) t :=
    (hasDerivAt_const t c0).sub (hcos_sq.const_mul c1)
  refine hmain.congr_deriv ?_
  rw [deriv_einsteinRosenPsi_t, deriv_einsteinRosenPsi_rho]
  dsimp [c1]
  ring

/-- First-order time quadrature equation `∂_t γ_k = 2 ρ (∂_t ψ_k)(∂_ρ ψ_k)` on `ℝ × ℝ`. -/
theorem deriv_einsteinRosenGamma_t (k t ρ : ℝ) :
    deriv (fun s ↦ einsteinRosenGamma k s ρ) t =
      2 * ρ * deriv (fun s ↦ einsteinRosenPsi k s ρ) t *
        deriv (fun s ↦ einsteinRosenPsi k t s) ρ :=
  (hasDerivAt_einsteinRosenGamma_t k t ρ).deriv

/-- Radial derivative `HasDerivAt` for `einsteinRosenGamma`:
`∂_ρ γ_k = ρ ((∂_t ψ_k)² + (∂_ρ ψ_k)²)` everywhere on `ℝ × ℝ`. -/
theorem hasDerivAt_einsteinRosenGamma_rho (k t ρ : ℝ) :
    HasDerivAt (fun s ↦ einsteinRosenGamma k t s)
      (ρ * (deriv (fun s ↦ einsteinRosenPsi k s ρ) t ^ 2 +
        deriv (fun s ↦ einsteinRosenPsi k t s) ρ ^ 2)) ρ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have h1 : HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * (k * s) ^ 2 * Real.besselJ 0 (k * s) ^ 2 +
        (1 / 2 : ℝ) * (k * s) ^ 2 * Real.besselJ 1 (k * s) ^ 2)
      ((k * ρ * Real.besselJ 0 (k * ρ) ^ 2) * k) ρ :=
    (Real.hasDerivAt_half_sq_besselJ_zero_add_one (k * ρ)).comp ρ hlin
  have h2 : HasDerivAt
      (fun s : ℝ ↦ (k * s) * Real.besselJ 0 (k * s) * Real.besselJ 1 (k * s) *
        Real.cos (k * t) ^ 2)
      (((k * ρ) * (Real.besselJ 0 (k * ρ) ^ 2 - Real.besselJ 1 (k * ρ) ^ 2) * k) *
        Real.cos (k * t) ^ 2) ρ :=
    ((Real.hasDerivAt_id_mul_besselJ_zero_mul_one (k * ρ)).comp ρ hlin).mul_const
      (Real.cos (k * t) ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  rw [deriv_einsteinRosenPsi_t, deriv_einsteinRosenPsi_rho]
  have htrig := Real.sin_sq_add_cos_sq (k * t)
  linear_combination -ρ * k ^ 2 * Real.besselJ 0 (k * ρ) ^ 2 * htrig

/-- First-order radial quadrature equation `∂_ρ γ_k = ρ ((∂_t ψ_k)² + (∂_ρ ψ_k)²)` on `ℝ × ℝ`. -/
theorem deriv_einsteinRosenGamma_rho (k t ρ : ℝ) :
    deriv (fun s ↦ einsteinRosenGamma k t s) ρ =
      ρ * (deriv (fun s ↦ einsteinRosenPsi k s ρ) t ^ 2 +
        deriv (fun s ↦ einsteinRosenPsi k t s) ρ ^ 2) :=
  (hasDerivAt_einsteinRosenGamma_rho k t ρ).deriv

/-! ### 4. Four-Dimensional Lorentzian Metric, Vacuum Equations, and Symmetries -/

/-- The four-dimensional **Einstein–Rosen cylindrical gravitational wave metric** with constant
wave number `k : ℝ` on `WeylCylindricalSpace = ℝ × (0, ∞) × (ℝ ⧸ 2πℤ) × ℝ`:
`ds² = e^{2(γ_k - ψ_k)}(-dt² + dρ²) + ρ² e^{-2ψ_k} dφ² + e^{2ψ_k} dz²`. -/
def einsteinRosenMetric (k : ℝ) :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  weylCylindricalMetric (einsteinRosenPsi k) (einsteinRosenGamma k)
    (contDiffOn_einsteinRosenPsi k) (contDiffOn_einsteinRosenGamma k)

/-- Unfolding equation expressing `einsteinRosenMetric k` as a `weylCylindricalMetric`. -/
theorem einsteinRosenMetric_def (k : ℝ) :
    einsteinRosenMetric k =
      weylCylindricalMetric (einsteinRosenPsi k) (einsteinRosenGamma k)
        (contDiffOn_einsteinRosenPsi k) (contDiffOn_einsteinRosenGamma k) := by rfl

/-- Pointwise coordinate evaluation of `einsteinRosenMetric k`. -/
@[simp, grind =] theorem einsteinRosenMetric_apply (k : ℝ) (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    einsteinRosenMetric k x v w =
      Real.exp (2 * (einsteinRosenGamma k x.1 (x.2.1 : ℝ) -
          einsteinRosenPsi k x.1 (x.2.1 : ℝ))) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * einsteinRosenPsi k x.1 (x.2.1 : ℝ)) *
          v.2.2.1 * w.2.2.1 +
        Real.exp (2 * einsteinRosenPsi k x.1 (x.2.1 : ℝ)) * v.2.2.2 * w.2.2.2 := by
  rw [einsteinRosenMetric_def, weylCylindricalMetric_apply]

/-- Diagonal coordinate Gram matrix of `einsteinRosenMetric k` in `weylCoordBasis`. -/
@[grind =] theorem einsteinRosenMetric_basis (k : ℝ) (x : WeylCylindricalSpace) (i j : Fin 4) :
    einsteinRosenMetric k x (weylCoordBasis i) (weylCoordBasis j) =
      if i = j then match i with
        | 0 => -Real.exp (2 * (einsteinRosenGamma k x.1 (x.2.1 : ℝ) -
            einsteinRosenPsi k x.1 (x.2.1 : ℝ)))
        | 1 => Real.exp (2 * (einsteinRosenGamma k x.1 (x.2.1 : ℝ) -
            einsteinRosenPsi k x.1 (x.2.1 : ℝ)))
        | 2 => (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * einsteinRosenPsi k x.1 (x.2.1 : ℝ))
        | 3 => Real.exp (2 * einsteinRosenPsi k x.1 (x.2.1 : ℝ))
      else 0 := by
  rw [einsteinRosenMetric_def, weylCylindricalMetric_basis]
  split_ifs <;> fin_cases i <;> rfl

/-- At every point `x : WeylCylindricalSpace`, `einsteinRosenMetric k` has signature `(3, 1)`. -/
theorem signature_einsteinRosenMetric (k : ℝ) (x : WeylCylindricalSpace) :
    (einsteinRosenMetric k).signature x = (3, 1) := by
  rw [einsteinRosenMetric_def]
  exact signature_weylCylindricalMetric _ _ _ _ x

/-- `einsteinRosenMetric k` is a Lorentzian metric of spatial dimension `3` (signature `(3, 1)`
everywhere on `WeylCylindricalSpace`). -/
theorem isLorentzianMetric_einsteinRosenMetric (k : ℝ) :
    IsLorentzianMetric 3 (einsteinRosenMetric k) := by
  rw [einsteinRosenMetric_def]
  exact isLorentzianMetric_weylCylindricalMetric _ _ _ _

/-- **Vacuum Einstein equations for the Einstein–Rosen wave**: for every wave number `k : ℝ`,
`einsteinRosenMetric k` has identically vanishing Ricci tensor (`Ric = 0`) everywhere on
`WeylCylindricalSpace`. -/
theorem ricciTensor_einsteinRosenMetric_eq_zero (k : ℝ) (x : WeylCylindricalSpace) :
    (einsteinRosenMetric k).leviCivitaConnection.ricciTensor x = 0 := by
  rw [einsteinRosenMetric_def]
  exact ricciTensor_weylCylindricalMetric_eq_zero
    (einsteinRosenPsi k) (einsteinRosenGamma k)
    (contDiffOn_einsteinRosenPsi k) (contDiffOn_einsteinRosenGamma k)
    (fun t r hr ↦ wave_einsteinRosenPsi k t hr.ne')
    (fun t r _ ↦ deriv_einsteinRosenGamma_rho k t r)
    (fun t r _ ↦ deriv_einsteinRosenGamma_t k t r) x

/-- Every Einstein–Rosen spacetime `(WeylCylindricalSpace, einsteinRosenMetric k)` has vanishing
scalar curvature (`R = 0`) everywhere. -/
theorem scalarCurvature_einsteinRosenMetric_eq_zero (k : ℝ) (x : WeylCylindricalSpace) :
    (einsteinRosenMetric k).scalarCurvature
      (einsteinRosenMetric k).leviCivitaConnection x = 0 := by
  rw [einsteinRosenMetric_def]
  exact scalarCurvature_weylCylindricalMetric_eq_zero
    (einsteinRosenPsi k) (einsteinRosenGamma k)
    (contDiffOn_einsteinRosenPsi k) (contDiffOn_einsteinRosenGamma k)
    (fun t r hr ↦ wave_einsteinRosenPsi k t hr.ne')
    (fun t r _ ↦ deriv_einsteinRosenGamma_rho k t r)
    (fun t r _ ↦ deriv_einsteinRosenGamma_t k t r) x

/-- The angular coordinate vector field `∂_φ` is a Killing vector field of `einsteinRosenMetric k`.
-/
theorem isKillingField_einsteinRosenMetric_weylDphi (k : ℝ) :
    (einsteinRosenMetric k).IsKillingField
      (einsteinRosenMetric k).leviCivitaConnection weylDphi := by
  rw [einsteinRosenMetric_def]
  exact isKillingField_weylDphi _ _ _ _

/-- The axial coordinate vector field `∂_z` is a Killing vector field of `einsteinRosenMetric k`. -/
theorem isKillingField_einsteinRosenMetric_weylDz (k : ℝ) :
    (einsteinRosenMetric k).IsKillingField
      (einsteinRosenMetric k).leviCivitaConnection weylDz := by
  rw [einsteinRosenMetric_def]
  exact isKillingField_weylDz _ _ _ _

/-- `∂_φ` is spacelike everywhere on `WeylCylindricalSpace` with respect to
`einsteinRosenMetric k`. -/
theorem isSpacelikeVector_weylDphi_einsteinRosenMetric (k : ℝ) (x : WeylCylindricalSpace) :
    IsSpacelikeVector (einsteinRosenMetric k) x (weylDphi x) := by
  rw [einsteinRosenMetric_def]
  exact isSpacelikeVector_weylDphi _ _ _ _ x

/-- `∂_z` is spacelike everywhere on `WeylCylindricalSpace` with respect to
`einsteinRosenMetric k`. -/
theorem isSpacelikeVector_weylDz_einsteinRosenMetric (k : ℝ) (x : WeylCylindricalSpace) :
    IsSpacelikeVector (einsteinRosenMetric k) x (weylDz x) := by
  rw [einsteinRosenMetric_def]
  exact isSpacelikeVector_weylDz _ _ _ _ x

/-- `∂_t` is timelike everywhere on `WeylCylindricalSpace` with respect to
`einsteinRosenMetric k`. -/
theorem isTimelikeVector_weylDt_einsteinRosenMetric (k : ℝ) (x : WeylCylindricalSpace) :
    IsTimelikeVector (einsteinRosenMetric k) x (weylDt x) := by
  rw [einsteinRosenMetric_def]
  exact isTimelikeVector_weylDt _ _ _ _ x

/-- Time-periodicity of `einsteinRosenMetric k` under `t ↦ t + 2π / k` for every `k ≠ 0`. -/
theorem einsteinRosenMetric_periodic_t {k : ℝ} (hk : k ≠ 0) (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    einsteinRosenMetric k (x.1 + 2 * Real.pi / k, x.2) v w =
      einsteinRosenMetric k x v w := by
  let x' : WeylCylindricalSpace := (x.1 + 2 * Real.pi / k, x.2)
  let v' : TangentSpace weylModel x' := v
  let w' : TangentSpace weylModel x' := w
  change einsteinRosenMetric k x' v' w' = einsteinRosenMetric k x v w
  rw [einsteinRosenMetric_apply, einsteinRosenMetric_apply]
  dsimp only [x', v', w']
  rw [einsteinRosenPsi_periodic_t hk, einsteinRosenGamma_periodic_t hk]

/-- At unit wave number `k = 1`, `einsteinRosenMetric 1` is `2π`-periodic in the time coordinate
`t`. -/
theorem einsteinRosenMetric_one_periodic_t (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    einsteinRosenMetric 1 (x.1 + 2 * Real.pi, x.2) v w =
      einsteinRosenMetric 1 x v w := by
  let x' : WeylCylindricalSpace := (x.1 + 2 * Real.pi, x.2)
  let v' : TangentSpace weylModel x' := v
  let w' : TangentSpace weylModel x' := w
  change einsteinRosenMetric 1 x' v' w' = einsteinRosenMetric 1 x v w
  rw [einsteinRosenMetric_apply, einsteinRosenMetric_apply]
  dsimp only [x', v', w']
  rw [einsteinRosenPsi_one_periodic_t, einsteinRosenGamma_one_periodic_t]

/-! ### 5. Non-Stationarity and Genuine Gravitational Wave Curvature -/

private lemma besselJ_zero_mul_abs_inv {k : ℝ} (hk : k ≠ 0) :
    Real.besselJ 0 (k * |k|⁻¹) = Real.besselJ 0 1 := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have harg : k * |k|⁻¹ = -1 := by
      rw [abs_of_neg hneg]
      field_simp [hk]
    rw [harg]
    exact Real.even_besselJ_zero 1
  · have harg : k * |k|⁻¹ = 1 := by
      rw [abs_of_pos hpos]
      exact mul_inv_cancel₀ hk
    rw [harg]

/-- **Non-stationarity of the Einstein–Rosen wave**: for every nonzero wave number `k ≠ 0`, the
coordinate time vector field `∂_t` is *not* a Killing vector field of `einsteinRosenMetric k`. -/
theorem not_isKillingField_weylDt_einsteinRosenMetric {k : ℝ} (hk : k ≠ 0) :
    ¬ (einsteinRosenMetric k).IsKillingField
      (einsteinRosenMetric k).leviCivitaConnection weylDt := by
  rw [einsteinRosenMetric_def]
  have hr : |k|⁻¹ ∈ Set.Ioi (0 : ℝ) := inv_pos.mpr (abs_pos.mpr hk)
  refine not_isKillingField_weylDt_of_deriv_ne_zero
    (einsteinRosenPsi k) (einsteinRosenGamma k)
    (contDiffOn_einsteinRosenPsi k) (contDiffOn_einsteinRosenGamma k)
    (t := Real.pi / (2 * k)) hr ?_
  rw [deriv_einsteinRosenPsi_t, besselJ_zero_mul_abs_inv hk,
    show k * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk],
    Real.sin_pi_div_two, mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr hk) Real.besselJ_zero_one_pos.ne'

/-- Exact characterization of stationarity along `∂_t`: `weylDt` is a Killing vector field of
`einsteinRosenMetric k` if and only if `k = 0`. -/
theorem isKillingField_weylDt_einsteinRosenMetric_iff (k : ℝ) :
    (einsteinRosenMetric k).IsKillingField
        (einsteinRosenMetric k).leviCivitaConnection weylDt ↔ k = 0 := by
  refine ⟨fun hK ↦ by_contra fun hk ↦ not_isKillingField_weylDt_einsteinRosenMetric hk hK, ?_⟩
  rintro rfl
  rw [einsteinRosenMetric_def, isKillingField_weylDt_iff]
  intro t r _
  rw [deriv_einsteinRosenPsi_t, deriv_einsteinRosenGamma_t]
  simp

private lemma eq_of_two_mul_weyl_apply_eq
    {g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)}
    {y : WeylCylindricalSpace} {u v : TangentSpace weylModel y}
    (h : ∀ l : Fin 4, 2 * g y u (weylCoordField l y) = 2 * g y v (weylCoordField l y)) :
    u = v := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate y).1 (u - v) fun w ↦ ?_
  let e := weylCoordBasisAt y
  have hb (l : Fin 4) : (g y).toBilinForm (u - v) (e l) = 0 := by
    have hl := h l
    rw [weylCoordField_apply] at hl
    change 2 * g y u (e l) = 2 * g y v (e l) at hl
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply]
    linarith
  rw [← e.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, hb, mul_zero, Finset.sum_const_zero]

private lemma weylCoordField_zero_eq : weylCoordField 0 = weylDt :=
  funext fun z ↦ (weylCoordField_apply 0 z).trans (weylDt_apply z).symm

private lemma weylCoordField_one_eq : weylCoordField 1 = weylDrho :=
  funext fun z ↦ (weylCoordField_apply 1 z).trans (weylDrho_apply z).symm

private lemma weylCoordField_three_eq : weylCoordField 3 = weylDz :=
  funext fun z ↦ (weylCoordField_apply 3 z).trans (weylDz_apply z).symm

private lemma koszul_weyl_pair_eq {ψ γ : ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (hγ : ContDiff ℝ ∞ (Function.uncurry γ))
    (y : WeylCylindricalSpace) (a b : Fin 4)
    {v : TangentSpace weylModel y}
    (hv : ∀ l : Fin 4,
      (if b = l then match a with
        | 0 => deriv (fun s ↦ weylDiagWeight ψ γ s (y.2.1 : ℝ) b) y.1
        | 1 => deriv (fun s ↦ weylDiagWeight ψ γ y.1 s b) (y.2.1 : ℝ)
        | 2 => 0 | 3 => 0 else 0) +
      (if l = a then match b with
        | 0 => deriv (fun s ↦ weylDiagWeight ψ γ s (y.2.1 : ℝ) l) y.1
        | 1 => deriv (fun s ↦ weylDiagWeight ψ γ y.1 s l) (y.2.1 : ℝ)
        | 2 => 0 | 3 => 0 else 0) -
      (if a = b then match l with
        | 0 => deriv (fun s ↦ weylDiagWeight ψ γ s (y.2.1 : ℝ) a) y.1
        | 1 => deriv (fun s ↦ weylDiagWeight ψ γ y.1 s a) (y.2.1 : ℝ)
        | 2 => 0 | 3 => 0 else 0) =
      2 * weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn y v (weylCoordField l y)) :
    (weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn).leviCivitaConnection
        (weylCoordField b) y (weylCoordField a y) = v := by
  let g := weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hmd (i : Fin 4) : MDifferentiableAt weylModel weylModel.tangent (T% (weylCoordField i)) y :=
    (contMDiff_weylCoordField i).mdifferentiable (by simp) y
  have hmv (p q c : Fin 4) :
      mvfderiv weylModel (fun z ↦ g z (weylCoordField p z) (weylCoordField q z)) y
          (weylCoordField c y) =
        if p = q then
          match c with
          | 0 => deriv (fun s ↦ weylDiagWeight ψ γ s (y.2.1 : ℝ) p) y.1
          | 1 => deriv (fun s ↦ weylDiagWeight ψ γ y.1 s p) (y.2.1 : ℝ)
          | 2 => 0 | 3 => 0
        else 0 := by
    have hpair : (fun z : WeylCylindricalSpace ↦ g z (weylCoordField p z) (weylCoordField q z)) =
        fun z ↦ if p = q then weylDiagWeight ψ γ z.1 (z.2.1 : ℝ) p else 0 := by
      funext z
      rw [weylCoordField_apply, weylCoordField_apply, weylCylindricalMetric_basis]
      split_ifs <;> fin_cases p <;> rfl
    rw [hpair]
    split_ifs with hpq
    · exact mvfderiv_weylEval (contDiffOn_weylDiagWeight hψ.contDiffOn hγ.contDiffOn p) y c
    · simp only [mvfderiv_const, zero_apply]
  refine eq_of_two_mul_weyl_apply_eq (g := g) fun l ↦ ?_
  rw [hlc.two_apply_eq_koszul (hmd a) (hmd b) (hmd l),
    ContMDiffNondegenerateMetric.koszul_apply, mlieBracket_weylCoordField,
    mlieBracket_weylCoordField, mlieBracket_weylCoordField]
  simp only [map_zero, zero_apply, add_zero, sub_zero]
  rw [hmv b l a, hmv l a b, hmv a b l]
  exact hv l

private lemma leviCivita_weyl_dt_dz
    {ψ γ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ)) (y : WeylCylindricalSpace) :
    let g := weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn
    g.leviCivitaConnection weylDt y (weylDz y) =
      deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1 • weylDz y ∧
    g.leviCivitaConnection weylDz y (weylDt y) =
      deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1 • weylDz y ∧
    g.leviCivitaConnection weylDrho y (weylDz y) =
      deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ) • weylDz y ∧
    g.leviCivitaConnection weylDt y (weylDt y) =
      (deriv (fun s ↦ γ s (y.2.1 : ℝ)) y.1 - deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1) • weylDt y +
        (deriv (fun s ↦ γ y.1 s) (y.2.1 : ℝ) - deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ)) •
          weylDrho y := by
  have hd_e2ψ_t : deriv (fun s ↦ Real.exp (2 * ψ s (y.2.1 : ℝ))) y.1 =
      2 * deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1 * Real.exp (2 * ψ y.1 (y.2.1 : ℝ)) :=
    ((((hasDerivAt_weylT hψ.contDiffOn y.1 y.2.1.2).const_mul 2).exp).deriv).trans (by ring)
  have hc : ContDiff ℝ ∞ (fun s : ℝ ↦ (y.1, s)) :=
    (contDiff_const (c := y.1)).prodMk contDiff_id
  have hψr : HasDerivAt (fun s ↦ ψ y.1 s) (deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ)) (y.2.1 : ℝ) :=
    ((hψ.comp hc).differentiable (by simp) (y.2.1 : ℝ)).hasDerivAt
  have hγr : HasDerivAt (fun s ↦ γ y.1 s) (deriv (fun s ↦ γ y.1 s) (y.2.1 : ℝ)) (y.2.1 : ℝ) :=
    ((hγ.comp hc).differentiable (by simp) (y.2.1 : ℝ)).hasDerivAt
  have hd_e2ψ_r : deriv (fun s ↦ Real.exp (2 * ψ y.1 s)) (y.2.1 : ℝ) =
      2 * deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ) * Real.exp (2 * ψ y.1 (y.2.1 : ℝ)) :=
    ((hψr.const_mul 2).exp).deriv.trans (by ring)
  have hd_w0_t : deriv (fun s ↦ -Real.exp (2 * (γ s (y.2.1 : ℝ) - ψ s (y.2.1 : ℝ)))) y.1 =
      -2 * (deriv (fun s ↦ γ s (y.2.1 : ℝ)) y.1 - deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1) *
        Real.exp (2 * (γ y.1 (y.2.1 : ℝ) - ψ y.1 (y.2.1 : ℝ))) := by
    have hsub : HasDerivAt (fun s ↦ 2 * (γ s (y.2.1 : ℝ) - ψ s (y.2.1 : ℝ)))
        (2 * (deriv (fun s ↦ γ s (y.2.1 : ℝ)) y.1 - deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1)) y.1 :=
      (((hasDerivAt_weylT hγ.contDiffOn y.1 y.2.1.2).sub
        (hasDerivAt_weylT hψ.contDiffOn y.1 y.2.1.2)).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hsub.exp.neg.deriv.trans (by ring)
  have hd_w0_r : deriv (fun s ↦ -Real.exp (2 * (γ y.1 s - ψ y.1 s))) (y.2.1 : ℝ) =
      -2 * (deriv (fun s ↦ γ y.1 s) (y.2.1 : ℝ) - deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ)) *
        Real.exp (2 * (γ y.1 (y.2.1 : ℝ) - ψ y.1 (y.2.1 : ℝ))) := by
    have hsub : HasDerivAt (fun s ↦ 2 * (γ y.1 s - ψ y.1 s))
        (2 * (deriv (fun s ↦ γ y.1 s) (y.2.1 : ℝ) -
          deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ))) (y.2.1 : ℝ) :=
      ((hγr.sub hψr).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hsub.exp.neg.deriv.trans (by ring)
  let g := weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn
  change g.leviCivitaConnection weylDt y (weylDz y) =
      deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1 • weylDz y ∧
    g.leviCivitaConnection weylDz y (weylDt y) =
      deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1 • weylDz y ∧
    g.leviCivitaConnection weylDrho y (weylDz y) =
      deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ) • weylDz y ∧
    g.leviCivitaConnection weylDt y (weylDt y) =
      (deriv (fun s ↦ γ s (y.2.1 : ℝ)) y.1 - deriv (fun s ↦ ψ s (y.2.1 : ℝ)) y.1) • weylDt y +
        (deriv (fun s ↦ γ y.1 s) (y.2.1 : ℝ) - deriv (fun s ↦ ψ y.1 s) (y.2.1 : ℝ)) •
          weylDrho y
  rw [← weylCoordField_zero_eq, ← weylCoordField_one_eq, ← weylCoordField_three_eq]
  refine ⟨koszul_weyl_pair_eq hψ hγ y 3 0 fun l ↦ ?_,
    koszul_weyl_pair_eq hψ hγ y 0 3 fun l ↦ ?_,
    koszul_weyl_pair_eq hψ hγ y 3 1 fun l ↦ ?_,
    koszul_weyl_pair_eq hψ hγ y 0 0 fun l ↦ ?_⟩
  · rw [map_smul, smul_apply, smul_eq_mul, weylCoordField_apply, weylCoordField_apply,
      weylCylindricalMetric_basis]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, weylDiagWeight_three,
        hd_e2ψ_t, mul_zero, add_zero, sub_zero, zero_add]
    ring
  · rw [map_smul, smul_apply, smul_eq_mul, weylCoordField_apply, weylCoordField_apply,
      weylCylindricalMetric_basis]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, weylDiagWeight_three,
        hd_e2ψ_t, mul_zero, add_zero, sub_zero]
    ring
  · rw [map_smul, smul_apply, smul_eq_mul, weylCoordField_apply, weylCoordField_apply,
      weylCylindricalMetric_basis]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, weylDiagWeight_three,
        hd_e2ψ_r, mul_zero, add_zero, sub_zero, zero_add]
    ring
  · rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      weylCoordField_apply, weylCoordField_apply, weylCoordField_apply,
      weylCylindricalMetric_basis, weylCylindricalMetric_basis]
    fin_cases l <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, weylDiagWeight_zero,
        hd_w0_t, hd_w0_r, mul_zero, add_zero, sub_zero, zero_add, zero_sub] <;> ring

private lemma contDiff_weyl_eval {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContMDiff weylModel 𝓘(ℝ) ∞ (fun y : WeylCylindricalSpace ↦ f y.1 (y.2.1 : ℝ)) :=
  hf.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd.fst))

/-- Exact Riemann curvature formula for `R(∂_t, ∂_z) ∂_t` on `WeylCylindricalSpace` for
`einsteinRosenMetric k`:
`R(∂_t, ∂_z) ∂_t =
  (∂_t² ψ_k + 2 (∂_t ψ_k)² - (∂_t γ_k)(∂_t ψ_k) - (∂_ρ γ_k - ∂_ρ ψ_k)(∂_ρ ψ_k)) ∂_z`. -/
theorem curvatureTensor_einsteinRosenMetric_dt_dz_dt (k : ℝ) (x : WeylCylindricalSpace) :
    (einsteinRosenMetric k).leviCivitaConnection.curvatureTensor x
        (weylDt x) (weylDz x) (weylDt x) =
      (deriv (fun s ↦ deriv (fun u ↦ einsteinRosenPsi k u (x.2.1 : ℝ)) s) x.1 +
        2 * deriv (fun s ↦ einsteinRosenPsi k s (x.2.1 : ℝ)) x.1 ^ 2 -
        deriv (fun s ↦ einsteinRosenGamma k s (x.2.1 : ℝ)) x.1 *
          deriv (fun s ↦ einsteinRosenPsi k s (x.2.1 : ℝ)) x.1 -
        (deriv (fun s ↦ einsteinRosenGamma k x.1 s) (x.2.1 : ℝ) -
          deriv (fun s ↦ einsteinRosenPsi k x.1 s) (x.2.1 : ℝ)) *
          deriv (fun s ↦ einsteinRosenPsi k x.1 s) (x.2.1 : ℝ)) • weylDz x := by
  let ψ := einsteinRosenPsi k
  let γ := einsteinRosenGamma k
  have hψ := contDiff_einsteinRosenPsi k
  have hγ := contDiff_einsteinRosenGamma k
  let g := weylCylindricalMetric ψ γ hψ.contDiffOn hγ.contDiffOn
  let cov := g.leviCivitaConnection
  have hg_eq : einsteinRosenMetric k = g := einsteinRosenMetric_def k
  rw [hg_eq,
    cov.curvatureTensor_apply x contMDiff_weylDt contMDiff_weylDz contMDiff_weylDt,
    cov.curvatureOperator_apply]
  have hbr : mlieBracket weylModel weylDt weylDz x = 0 := by
    rw [← weylCoordField_zero_eq, ← weylCoordField_three_eq]
    exact mlieBracket_weylCoordField 0 3 x
  rw [hbr, map_zero, sub_zero]
  let fψt : ℝ → ℝ → ℝ := fun t r ↦ deriv (fun s ↦ ψ s r) t
  let fψr : ℝ → ℝ → ℝ := fun t r ↦ deriv (fun s ↦ ψ t s) r
  let fαt : ℝ → ℝ → ℝ := fun t r ↦ deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t
  let fαr : ℝ → ℝ → ℝ := fun t r ↦ deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r
  have hfψt_cd : ContDiff ℝ ∞ (Function.uncurry fψt) := by
    have heq : Function.uncurry fψt =
        fun p : ℝ × ℝ ↦ -k * Real.besselJ 0 (k * p.2) * Real.sin (k * p.1) := by
      ext p; exact deriv_einsteinRosenPsi_t k p.1 p.2
    rw [heq]
    have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_natCast 0
    exact (contDiff_const.mul (hJ0.comp (contDiff_const.mul contDiff_snd))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have hfψr_cd : ContDiff ℝ ∞ (Function.uncurry fψr) := by
    have heq : Function.uncurry fψr =
        fun p : ℝ × ℝ ↦ -k * Real.besselJ 1 (k * p.2) * Real.cos (k * p.1) := by
      ext p; exact deriv_einsteinRosenPsi_rho k p.1 p.2
    rw [heq]
    have hJ1 : ContDiff ℝ ∞ (Real.besselJ 1) := by simpa using Real.contDiff_besselJ_natCast 1
    exact (contDiff_const.mul (hJ1.comp (contDiff_const.mul contDiff_snd))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  have hfαt_cd : ContDiff ℝ ∞ (Function.uncurry fαt) := by
    have heq : Function.uncurry fαt =
        fun p : ℝ × ℝ ↦ 2 * p.2 * fψt p.1 p.2 * fψr p.1 p.2 - fψt p.1 p.2 := by
      ext p; dsimp [Function.uncurry, fαt, ψ, γ]; rw [deriv_einsteinRosenGamma_t]
    rw [heq]
    exact (((contDiff_const.mul contDiff_snd).mul hfψt_cd).mul hfψr_cd).sub hfψt_cd
  have hfαr_cd : ContDiff ℝ ∞ (Function.uncurry fαr) := by
    have heq : Function.uncurry fαr =
        fun p : ℝ × ℝ ↦ p.2 * (fψt p.1 p.2 ^ 2 + fψr p.1 p.2 ^ 2) - fψr p.1 p.2 := by
      ext p; dsimp [Function.uncurry, fαr, ψ, γ]; rw [deriv_einsteinRosenGamma_rho]
    rw [heq]
    exact (contDiff_snd.mul ((hfψt_cd.pow 2).add (hfψr_cd.pow 2))).sub hfψr_cd
  have h1_sec : (fun y ↦ cov weylDt y (weylDz y)) =
      (fun y : WeylCylindricalSpace ↦ fψt y.1 (y.2.1 : ℝ)) • weylDz := by
    funext y
    exact (leviCivita_weyl_dt_dz hψ hγ y).1
  have h2_sec : (fun y ↦ cov weylDt y (weylDt y)) =
      (fun y : WeylCylindricalSpace ↦ fαt y.1 (y.2.1 : ℝ)) • weylDt +
        (fun y : WeylCylindricalSpace ↦ fαr y.1 (y.2.1 : ℝ)) • weylDrho := by
    funext y
    exact (leviCivita_weyl_dt_dz hψ hγ y).2.2.2
  have hmd_t := contMDiff_weylDt.mdifferentiable (by simp) x
  have hmd_r := contMDiff_weylDrho.mdifferentiable (by simp) x
  have hmd_z := contMDiff_weylDz.mdifferentiable (by simp) x
  have hmd_fψt := (contDiff_weyl_eval hfψt_cd).mdifferentiable (by simp) x
  have hmd_fαt := (contDiff_weyl_eval hfαt_cd).mdifferentiable (by simp) x
  have hmd_fαr := (contDiff_weyl_eval hfαr_cd).mdifferentiable (by simp) x
  have hterm1 : cov (fun y ↦ cov weylDt y (weylDz y)) x (weylDt x) =
      (deriv (fun s ↦ deriv (fun u ↦ ψ u (x.2.1 : ℝ)) s) x.1 +
        deriv (fun s ↦ ψ s (x.2.1 : ℝ)) x.1 ^ 2) • weylDz x := by
    rw [h1_sec, cov.covariantDerivative_smul_section_apply hmd_fψt hmd_z (weylDt x),
      (leviCivita_weyl_dt_dz hψ hγ x).2.1, ← weylCoordField_zero_eq,
      mvfderiv_weylEval hfψt_cd.contDiffOn x 0]
    dsimp [fψt]
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hterm2 : cov (fun y ↦ cov weylDt y (weylDt y)) x (weylDz x) =
      (fαt x.1 (x.2.1 : ℝ) * fψt x.1 (x.2.1 : ℝ) +
        fαr x.1 (x.2.1 : ℝ) * fψr x.1 (x.2.1 : ℝ)) • weylDz x := by
    have hsm1 : MDifferentiableAt weylModel weylModel.tangent
        (T% ((fun y : WeylCylindricalSpace ↦ fαt y.1 (y.2.1 : ℝ)) • weylDt)) x :=
      ((contDiff_weyl_eval hfαt_cd).smul_section contMDiff_weylDt).mdifferentiable (by simp) x
    have hsm2 : MDifferentiableAt weylModel weylModel.tangent
        (T% ((fun y : WeylCylindricalSpace ↦ fαr y.1 (y.2.1 : ℝ)) • weylDrho)) x :=
      ((contDiff_weyl_eval hfαr_cd).smul_section contMDiff_weylDrho).mdifferentiable (by simp) x
    rw [h2_sec, cov.isCovariantDerivativeOnUniv.add hsm1 hsm2 trivial, add_apply,
      cov.covariantDerivative_smul_section_apply hmd_fαt hmd_t (weylDz x),
      cov.covariantDerivative_smul_section_apply hmd_fαr hmd_r (weylDz x),
      (leviCivita_weyl_dt_dz hψ hγ x).1, (leviCivita_weyl_dt_dz hψ hγ x).2.2.1]
    have hm1 : mvfderiv weylModel (fun y : WeylCylindricalSpace ↦ fαt y.1 (y.2.1 : ℝ)) x
        (weylDz x) = 0 := by
      rw [← weylCoordField_three_eq]
      exact mvfderiv_weylEval hfαt_cd.contDiffOn x 3
    have hm2 : mvfderiv weylModel (fun y : WeylCylindricalSpace ↦ fαr y.1 (y.2.1 : ℝ)) x
        (weylDz x) = 0 := by
      rw [← weylCoordField_three_eq]
      exact mvfderiv_weylEval hfαr_cd.contDiffOn x 3
    rw [hm1, hm2, zero_smul, zero_smul, add_zero, add_zero, smul_smul, smul_smul, ← add_smul]
  rw [hterm1, hterm2, ← sub_smul]
  dsimp [fαt, fαr, fψt, fψr, ψ, γ]
  congr 1
  ring

/-- Explicit strictly positive Riemann curvature component
`weylCoordBasis.repr (R(∂_t, ∂_z) ∂_t) 3 = 2 k² J_0(1)² > 0`
at the witness point `x = (π / (2k), |k|⁻¹, 0, 0)` for any nonzero wave number `k ≠ 0`. -/
theorem curvatureTensor_einsteinRosenMetric_coord_witness {k : ℝ} (hk : k ≠ 0) :
    weylCoordBasis.repr
      ((einsteinRosenMetric k).leviCivitaConnection.curvatureTensor
        (Real.pi / (2 * k), ⟨|k|⁻¹, inv_pos.mpr (abs_pos.mpr hk)⟩, 0, 0)
        (weylCoordBasis 0) (weylCoordBasis 3) (weylCoordBasis 0)) 3 =
      2 * k ^ 2 * Real.besselJ 0 1 ^ 2 := by
  let x : WeylCylindricalSpace :=
    (Real.pi / (2 * k), ⟨|k|⁻¹, inv_pos.mpr (abs_pos.mpr hk)⟩, 0, 0)
  have h0 : weylCoordBasisAt x 0 = weylDt x :=
    (weylCoordBasisAt_apply x 0).trans (weylDt_apply x).symm
  have h3 : weylCoordBasisAt x 3 = weylDz x :=
    (weylCoordBasisAt_apply x 3).trans (weylDz_apply x).symm
  change (weylCoordBasisAt x).repr
    ((einsteinRosenMetric k).leviCivitaConnection.curvatureTensor x
      (weylCoordBasisAt x 0) (weylCoordBasisAt x 3) (weylCoordBasisAt x 0)) 3 = _
  rw [h0, h3, curvatureTensor_einsteinRosenMetric_dt_dz_dt k x, ← h3, map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one]
  dsimp only [x]
  have hkt : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp [hk]
  rw [deriv_deriv_einsteinRosenPsi_t, deriv_einsteinRosenPsi_t, deriv_einsteinRosenGamma_t,
    deriv_einsteinRosenPsi_rho, hkt, Real.cos_pi_div_two, Real.sin_pi_div_two,
    besselJ_zero_mul_abs_inv hk]
  ring

/-- **Genuine gravitational curvature of the Einstein–Rosen wave**: for every nonzero wave number
`k ≠ 0`, `einsteinRosenMetric k` is not flat (`∃ x, curvatureTensor x ≠ 0`). -/
theorem curvatureTensor_einsteinRosenMetric_ne_zero {k : ℝ} (hk : k ≠ 0) :
    ∃ x : WeylCylindricalSpace,
      (einsteinRosenMetric k).leviCivitaConnection.curvatureTensor x ≠ 0 := by
  let x : WeylCylindricalSpace :=
    (Real.pi / (2 * k), ⟨|k|⁻¹, inv_pos.mpr (abs_pos.mpr hk)⟩, 0, 0)
  refine ⟨x, fun hzero ↦ ?_⟩
  have hcomp := curvatureTensor_einsteinRosenMetric_coord_witness hk
  change (weylCoordBasisAt x).repr
    ((einsteinRosenMetric k).leviCivitaConnection.curvatureTensor x
      (weylCoordBasisAt x 0) (weylCoordBasisAt x 3) (weylCoordBasisAt x 0)) 3 = _ at hcomp
  rw [hzero] at hcomp
  simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcomp
  have hpos : 0 < 2 * k ^ 2 * Real.besselJ 0 1 ^ 2 :=
    mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hk)) (sq_pos_of_pos Real.besselJ_zero_one_pos)
  linarith

/-- **Summary theorem for the canonical `k = 1` Einstein–Rosen cylindrical gravitational wave**
`(WeylCylindricalSpace, einsteinRosenMetric 1)`, jointly establishing:
1. Lorentzian signature `(3, 1)` everywhere (`IsLorentzianMetric 3`);
2. exact vacuum Einstein equations `Ric = 0` everywhere;
3. commuting spacelike Killing vector fields `∂_φ` and `∂_z` (`[∂_φ, ∂_z] = 0`) and timelike `∂_t`;
4. `2π`-periodicity of the metric in the time coordinate `t`;
5. non-stationarity (`∂_t` is not a Killing vector field);
6. nonvanishing Riemann curvature (`∃ x, curvatureTensor x ≠ 0`). -/
theorem einsteinRosenWave_k_one_summary :
    IsLorentzianMetric 3 (einsteinRosenMetric 1) ∧
      (∀ x : WeylCylindricalSpace,
        (einsteinRosenMetric 1).leviCivitaConnection.ricciTensor x = 0) ∧
      (einsteinRosenMetric 1).IsKillingField
        (einsteinRosenMetric 1).leviCivitaConnection weylDphi ∧
      (einsteinRosenMetric 1).IsKillingField
        (einsteinRosenMetric 1).leviCivitaConnection weylDz ∧
      (∀ x : WeylCylindricalSpace, mlieBracket weylModel weylDphi weylDz x = 0) ∧
      (∀ x : WeylCylindricalSpace,
        IsSpacelikeVector (einsteinRosenMetric 1) x (weylDphi x) ∧
          IsSpacelikeVector (einsteinRosenMetric 1) x (weylDz x) ∧
          IsTimelikeVector (einsteinRosenMetric 1) x (weylDt x)) ∧
      (∀ (x : WeylCylindricalSpace) (v w : TangentSpace weylModel x),
        einsteinRosenMetric 1 (x.1 + 2 * Real.pi, x.2) v w = einsteinRosenMetric 1 x v w) ∧
      ¬ (einsteinRosenMetric 1).IsKillingField
        (einsteinRosenMetric 1).leviCivitaConnection weylDt ∧
      (∃ x : WeylCylindricalSpace,
        (einsteinRosenMetric 1).leviCivitaConnection.curvatureTensor x ≠ 0) :=
  ⟨isLorentzianMetric_einsteinRosenMetric 1,
    ricciTensor_einsteinRosenMetric_eq_zero 1,
    isKillingField_einsteinRosenMetric_weylDphi 1,
    isKillingField_einsteinRosenMetric_weylDz 1,
    Lorentzian.mlieBracket_weylDphi_weylDz,
    fun x ↦ ⟨isSpacelikeVector_weylDphi_einsteinRosenMetric 1 x,
      isSpacelikeVector_weylDz_einsteinRosenMetric 1 x,
      isTimelikeVector_weylDt_einsteinRosenMetric 1 x⟩,
    einsteinRosenMetric_one_periodic_t,
    not_isKillingField_weylDt_einsteinRosenMetric one_ne_zero,
    curvatureTensor_einsteinRosenMetric_ne_zero one_ne_zero⟩

end Papers.arxiv_2106_13252

end
