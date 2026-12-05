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

public import Papers.arxiv_2106_13252.PulseWaves

/-!
# Concrete Non-Degenerate Gravitational Pulse-Wave Witnesses

This module constructs and verifies two explicit, non-degenerate, non-stationary gravitational
pulse-wave spacetimes in `namespace Papers.arxiv_2106_13252`, instantiating the universal
diagonal monodromy recovery theory from `PulseWaves` and `DiagonalMonodromy`:

1. **Two-mode harmonic gravitational pulse wave** (`twoModePulseMonodromy`, `twoModePulseMetric`):
   the finite superposition `m(τ) = cos τ + (1 / 2) cos(2 τ)`, yielding exact `(3, 1)` Lorentzian
   Ricci-flat dynamics with linear potential `ψ = ψ_1 + (1 / 2) ψ_2`, non-stationarity along `∂_t`,
   and round-trip extraction `diagonalMonodromy twoModePulseMetric = twoModePulseMonodromy`.
2. **Aperiodic Gaussian gravitational pulse wave** (`gaussianPulseMonodromy`,
   `gaussianPulseMetric`): the localized monodromy `m(τ) = exp(-τ²)`, yielding a non-`2π`-periodic
   (both in `ψ` and on `WeylCylindricalSpace`), non-stationary `(3, 1)` Lorentzian vacuum spacetime
   whose extracted `diagonalMonodromy` recovers `gaussianPulseMonodromy`.

All results hold unconditionally under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `twoModePulseMonodromy`, `twoModePulseMonodromy_def`,
  `twoModePulseMonodromy_eq_pulseWaveMonodromy`, `differentiable_twoModePulseMonodromy`,
  `twoModePulseMonodromy_im_eq_zero`, `twoModePulseMonodromy_even`, `twoModePulsePsi_eq`,
  `twoModePulseMetric`, `twoModePulseMetric_def`, `twoModePulseMetric_apply`,
  `twoModePulseMetric_eq_pulseWaveMetric`, `diagonalMonodromy_twoModePulseMetric`,
  `weylMonodromyMatrix_twoModePulseMetric`, `not_isKillingField_weylDt_twoModePulseMetric`,
  `twoModePulse_summary`.
* `gaussianPulseMonodromy`, `gaussianPulseMonodromy_def`, `differentiable_gaussianPulseMonodromy`,
  `gaussianPulseMonodromy_im_eq_zero`, `gaussianPulseMonodromy_even`, `gaussianPulseMetric`,
  `gaussianPulseMetric_def`, `gaussianPulseMetric_apply`, `diagonalMonodromy_gaussianPulseMetric`,
  `weylMonodromyMatrix_gaussianPulseMetric`, `gaussianPulse_not_periodic`,
  `gaussianPulseMetric_not_periodic_t`, `not_isKillingField_weylDt_gaussianPulseMetric`,
  `gaussianPulse_summary`.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Abstract (line 71), Section 2 (lines 127–128), and Section 3 (lines 134–151, 190, 201–206):
    non-degenerate harmonic and localized gravitational pulse-wave spacetimes built by algebraic
    monodromy recovery.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Bundle CovariantDerivative Function Lorentzian Manifold MeasureTheory Set
  TauCeti.Manifold VectorField
open scoped ContDiff Lorentzian Manifold Topology

/-! ### 1. Two-Mode Harmonic Gravitational Pulse Wave -/

/-- Monodromy function `m(τ) = cos τ + (1 / 2) cos(2 τ)` of the concrete two-mode harmonic
gravitational pulse wave with wave numbers `k = ![1, 2]` and amplitudes `c = ![1, 1 / 2]`. -/
def twoModePulseMonodromy (τ : ℂ) : ℂ := Complex.cos τ + (1 / 2 : ℂ) * Complex.cos (2 * τ)

/-- Unfolding equation for `twoModePulseMonodromy`. -/
theorem twoModePulseMonodromy_def (τ : ℂ) :
    twoModePulseMonodromy τ = Complex.cos τ + (1 / 2 : ℂ) * Complex.cos (2 * τ) := by rfl

/-- Identification of `twoModePulseMonodromy` as the `Fin 2` specialization
`pulseWaveMonodromy Finset.univ ![1, 1 / 2] ![1, 2]`. -/
theorem twoModePulseMonodromy_eq_pulseWaveMonodromy :
    twoModePulseMonodromy =
      pulseWaveMonodromy (Finset.univ : Finset (Fin 2)) ![1, 1 / 2] ![1, 2] := by
  funext τ; rw [twoModePulseMonodromy_def, pulseWaveMonodromy_def, Fin.sum_univ_two]; simp

/-- `twoModePulseMonodromy` is an entire (`Differentiable ℂ`) function on `ℂ`. -/
theorem differentiable_twoModePulseMonodromy : Differentiable ℂ twoModePulseMonodromy := by
  rw [twoModePulseMonodromy_eq_pulseWaveMonodromy]; exact differentiable_pulseWaveMonodromy _ _ _

/-- `twoModePulseMonodromy` takes purely real values on `ℝ`. -/
theorem twoModePulseMonodromy_im_eq_zero (x : ℝ) : (twoModePulseMonodromy x).im = 0 := by
  rw [twoModePulseMonodromy_eq_pulseWaveMonodromy]; exact pulseWaveMonodromy_im_eq_zero _ _ _ x

/-- Evenness `twoModePulseMonodromy (-τ) = twoModePulseMonodromy τ` on `ℂ`. -/
theorem twoModePulseMonodromy_even (τ : ℂ) :
    twoModePulseMonodromy (-τ) = twoModePulseMonodromy τ := by
  rw [twoModePulseMonodromy_eq_pulseWaveMonodromy]; exact pulseWaveMonodromy_even _ _ _ τ

/-- Closed-form two-mode superposition formula
`recoveredPsiReal twoModePulseMonodromy t ρ = ψ_1(t, ρ) + (1 / 2) ψ_2(t, ρ)`. -/
theorem twoModePulsePsi_eq (t ρ : ℝ) :
    recoveredPsiReal twoModePulseMonodromy t ρ =
      einsteinRosenPsi 1 t ρ + (1 / 2 : ℝ) * einsteinRosenPsi 2 t ρ := by
  rw [twoModePulseMonodromy_eq_pulseWaveMonodromy, recoveredPsiReal_pulseWaveMonodromy,
    Fin.sum_univ_two]; simp

/-- The four-dimensional Lorentzian vacuum metric of the two-mode gravitational pulse wave on
`WeylCylindricalSpace`. -/
def twoModePulseMetric :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  monodromyWeylMetric twoModePulseMonodromy
    differentiable_twoModePulseMonodromy twoModePulseMonodromy_im_eq_zero

/-- Unfolding equation for `twoModePulseMetric`. -/
theorem twoModePulseMetric_def :
    twoModePulseMetric =
      monodromyWeylMetric twoModePulseMonodromy
        differentiable_twoModePulseMonodromy twoModePulseMonodromy_im_eq_zero := by rfl

@[simp, grind =] theorem twoModePulseMetric_apply (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    twoModePulseMetric x v w =
      Real.exp (2 * (recoveredGammaReal twoModePulseMonodromy x.1 (x.2.1 : ℝ) -
          recoveredPsiReal twoModePulseMonodromy x.1 (x.2.1 : ℝ))) *
          (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 *
          Real.exp (-2 * recoveredPsiReal twoModePulseMonodromy x.1 (x.2.1 : ℝ)) *
          v.2.2.1 * w.2.2.1 +
        Real.exp (2 * recoveredPsiReal twoModePulseMonodromy x.1 (x.2.1 : ℝ)) *
          v.2.2.2 * w.2.2.2 := by
  rw [twoModePulseMetric_def, monodromyWeylMetric_apply]

/-- Identification of `twoModePulseMetric` with `pulseWaveMetric Finset.univ ![1, 1 / 2] ![1, 2]`.
-/
theorem twoModePulseMetric_eq_pulseWaveMetric :
    twoModePulseMetric =
      pulseWaveMetric (Finset.univ : Finset (Fin 2)) ![1, 1 / 2] ![1, 2] := by
  rw [twoModePulseMetric_def, pulseWaveMetric_def, monodromyWeylMetric_def,
    monodromyWeylMetric_def]
  simp_rw [twoModePulseMonodromy_eq_pulseWaveMonodromy]

/-- Round-trip extraction: `diagonalMonodromy twoModePulseMetric` recovers
`twoModePulseMonodromy` identically on `ℂ`. -/
@[simp] theorem diagonalMonodromy_twoModePulseMetric (τ : ℂ) :
    diagonalMonodromy twoModePulseMetric τ = twoModePulseMonodromy τ := by
  rw [twoModePulseMetric_def, diagonalMonodromy_monodromyWeylMetric]

/-- Round-trip monodromy matrix: `weylMonodromyMatrix twoModePulseMetric τ =
diagSL2C (twoModePulseMonodromy τ)`. -/
theorem weylMonodromyMatrix_twoModePulseMetric (τ : ℂ) :
    weylMonodromyMatrix twoModePulseMetric τ = diagSL2C (twoModePulseMonodromy τ) := by
  rw [weylMonodromyMatrix_def, diagonalMonodromy_twoModePulseMetric]

/-- **Non-stationarity of the two-mode pulse wave**: `∂_t` is not a Killing vector field of
`twoModePulseMetric` (witnessed at `t = π / 2, ρ = 1`, where `∂_t ψ(π / 2, 1) = -J_0(1) < 0`). -/
theorem not_isKillingField_weylDt_twoModePulseMetric :
    ¬ twoModePulseMetric.IsKillingField twoModePulseMetric.leviCivitaConnection weylDt := by
  rw [twoModePulseMetric_def]
  refine not_isKillingField_weylDt_monodromyWeylMetric_of_deriv_ne_zero
    differentiable_twoModePulseMonodromy twoModePulseMonodromy_im_eq_zero
    (t := Real.pi / 2) (r := 1) one_pos ?_
  have hfun : (fun s ↦ recoveredPsiReal twoModePulseMonodromy s 1) =
      fun s ↦ einsteinRosenPsi 1 s 1 + (1 / 2 : ℝ) * einsteinRosenPsi 2 s 1 :=
    funext fun s ↦ twoModePulsePsi_eq s 1
  have hd : HasDerivAt (fun s ↦ einsteinRosenPsi 1 s 1 + (1 / 2 : ℝ) * einsteinRosenPsi 2 s 1)
      (-1 * Real.besselJ 0 (1 * 1) * Real.sin (1 * (Real.pi / 2)) +
        (1 / 2 : ℝ) * (-2 * Real.besselJ 0 (2 * 1) * Real.sin (2 * (Real.pi / 2))))
      (Real.pi / 2) :=
    ((hasDerivAt_einsteinRosenPsi_t 1 (Real.pi / 2) 1).add
      ((hasDerivAt_einsteinRosenPsi_t 2 (Real.pi / 2) 1).const_mul
        (1 / 2 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hfun, hd.deriv, one_mul, one_mul, show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.sin_pi_div_two, Real.sin_pi]
  have hval :
      -1 * Real.besselJ 0 1 * 1 + 1 / 2 * (-2 * Real.besselJ 0 (2 * 1) * 0) =
        -Real.besselJ 0 1 := by ring
  rw [hval]
  exact neg_ne_zero.mpr Real.besselJ_zero_one_pos.ne'

/-- **Joint summary theorem for the two-mode gravitational pulse wave**
`(WeylCylindricalSpace, twoModePulseMetric)`, establishing Lorentzian `(3, 1)` signature, exact
vacuum Einstein equations `Ric = 0`, commuting spacelike Killing vector fields `∂_φ` and `∂_z`,
timelike `∂_t`, the explicit two-mode superposition `ψ = ψ_1 + (1/2) ψ_2`, round-trip monodromy
extraction, and strict non-stationarity (`¬ IsKillingField _ weylDt`). -/
theorem twoModePulse_summary :
    IsLorentzianMetric 3 twoModePulseMetric ∧
      (∀ x : WeylCylindricalSpace, twoModePulseMetric.leviCivitaConnection.ricciTensor x = 0) ∧
      twoModePulseMetric.IsKillingField twoModePulseMetric.leviCivitaConnection weylDphi ∧
      twoModePulseMetric.IsKillingField twoModePulseMetric.leviCivitaConnection weylDz ∧
      (∀ x : WeylCylindricalSpace, mlieBracket weylModel weylDphi weylDz x = 0) ∧
      (∀ x : WeylCylindricalSpace,
        IsSpacelikeVector twoModePulseMetric x (weylDphi x) ∧
          IsSpacelikeVector twoModePulseMetric x (weylDz x) ∧
          IsTimelikeVector twoModePulseMetric x (weylDt x)) ∧
      (∀ t ρ : ℝ, recoveredPsiReal twoModePulseMonodromy t ρ =
        einsteinRosenPsi 1 t ρ + (1 / 2 : ℝ) * einsteinRosenPsi 2 t ρ) ∧
      (∀ τ : ℂ, diagonalMonodromy twoModePulseMetric τ = twoModePulseMonodromy τ) ∧
      ¬ twoModePulseMetric.IsKillingField twoModePulseMetric.leviCivitaConnection weylDt :=
  ⟨by rw [twoModePulseMetric_def]; exact isLorentzianMetric_monodromyWeylMetric _ _ _,
    fun x ↦ by rw [twoModePulseMetric_def]; exact ricciTensor_monodromyWeylMetric_eq_zero _ _ _ x,
    by rw [twoModePulseMetric_def]; exact isKillingField_monodromyWeylMetric_weylDphi _ _ _,
    by rw [twoModePulseMetric_def]; exact isKillingField_monodromyWeylMetric_weylDz _ _ _,
    mlieBracket_weylDphi_weylDz,
    fun x ↦ ⟨by rw [twoModePulseMetric_def]
                exact isSpacelikeVector_weylDphi_monodromyWeylMetric _ _ _ x,
      by rw [twoModePulseMetric_def]; exact isSpacelikeVector_weylDz_monodromyWeylMetric _ _ _ x,
      by rw [twoModePulseMetric_def]; exact isTimelikeVector_weylDt_monodromyWeylMetric _ _ _ x⟩,
    twoModePulsePsi_eq, diagonalMonodromy_twoModePulseMetric,
    not_isKillingField_weylDt_twoModePulseMetric⟩

/-! ### 2. Non-Periodic Gaussian Gravitational Pulse Wave -/

/-- Monodromy function `m(τ) = exp(-τ²)` of a localized, aperiodic Gaussian gravitational pulse
wave. -/
def gaussianPulseMonodromy (τ : ℂ) : ℂ := Complex.exp (-τ ^ 2)

/-- Unfolding equation for `gaussianPulseMonodromy`. -/
theorem gaussianPulseMonodromy_def (τ : ℂ) :
    gaussianPulseMonodromy τ = Complex.exp (-τ ^ 2) := by rfl

/-- `gaussianPulseMonodromy` is an entire (`Differentiable ℂ`) function on `ℂ`. -/
theorem differentiable_gaussianPulseMonodromy : Differentiable ℂ gaussianPulseMonodromy := by
  rw [funext gaussianPulseMonodromy_def]; exact Complex.differentiable_exp.comp
    ((differentiable_id.pow 2).neg)

/-- `gaussianPulseMonodromy` takes purely real values on `ℝ`. -/
theorem gaussianPulseMonodromy_im_eq_zero (x : ℝ) : (gaussianPulseMonodromy x).im = 0 := by
  rw [gaussianPulseMonodromy_def, show -(x : ℂ) ^ 2 = ((-(x ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_im]

/-- Evenness `gaussianPulseMonodromy (-τ) = gaussianPulseMonodromy τ` on `ℂ`. -/
theorem gaussianPulseMonodromy_even (τ : ℂ) :
    gaussianPulseMonodromy (-τ) = gaussianPulseMonodromy τ := by
  rw [gaussianPulseMonodromy_def, gaussianPulseMonodromy_def, neg_sq]

/-- The four-dimensional Lorentzian vacuum metric of the Gaussian gravitational pulse wave on
`WeylCylindricalSpace`. -/
def gaussianPulseMetric :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  monodromyWeylMetric gaussianPulseMonodromy
    differentiable_gaussianPulseMonodromy gaussianPulseMonodromy_im_eq_zero

/-- Unfolding equation for `gaussianPulseMetric`. -/
theorem gaussianPulseMetric_def :
    gaussianPulseMetric = monodromyWeylMetric gaussianPulseMonodromy
      differentiable_gaussianPulseMonodromy gaussianPulseMonodromy_im_eq_zero := by rfl

@[simp, grind =] theorem gaussianPulseMetric_apply (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    gaussianPulseMetric x v w =
      Real.exp (2 * (recoveredGammaReal gaussianPulseMonodromy x.1 (x.2.1 : ℝ) -
          recoveredPsiReal gaussianPulseMonodromy x.1 (x.2.1 : ℝ))) *
          (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 *
          Real.exp (-2 * recoveredPsiReal gaussianPulseMonodromy x.1 (x.2.1 : ℝ)) *
          v.2.2.1 * w.2.2.1 +
        Real.exp (2 * recoveredPsiReal gaussianPulseMonodromy x.1 (x.2.1 : ℝ)) *
          v.2.2.2 * w.2.2.2 := by
  rw [gaussianPulseMetric_def, monodromyWeylMetric_apply]

/-- Round-trip extraction: `diagonalMonodromy gaussianPulseMetric` recovers
`gaussianPulseMonodromy` identically on `ℂ`. -/
@[simp] theorem diagonalMonodromy_gaussianPulseMetric (τ : ℂ) :
    diagonalMonodromy gaussianPulseMetric τ = gaussianPulseMonodromy τ := by
  rw [gaussianPulseMetric_def, diagonalMonodromy_monodromyWeylMetric]

/-- Round-trip monodromy matrix: `weylMonodromyMatrix gaussianPulseMetric τ =
diagSL2C (gaussianPulseMonodromy τ)`. -/
theorem weylMonodromyMatrix_gaussianPulseMetric (τ : ℂ) :
    weylMonodromyMatrix gaussianPulseMetric τ = diagSL2C (gaussianPulseMonodromy τ) := by
  rw [weylMonodromyMatrix_def, diagonalMonodromy_gaussianPulseMetric]

/-- **Aperiodicity of the Gaussian pulse potential**: `recoveredPsiReal gaussianPulseMonodromy` is
not `2π`-periodic in `t` (at `t = 0, ρ = 0`, `ψ(2π, 0) = exp(-(2π)²) < 1 = ψ(0, 0)`). -/
theorem gaussianPulse_not_periodic :
    ¬ ∀ t ρ : ℝ, recoveredPsiReal gaussianPulseMonodromy (t + 2 * Real.pi) ρ =
      recoveredPsiReal gaussianPulseMonodromy t ρ := by
  intro hper; have h0 := hper 0 0
  rw [zero_add, recoveredPsiReal_zero_right_even gaussianPulseMonodromy_even,
    recoveredPsiReal_zero_right_even gaussianPulseMonodromy_even,
    gaussianPulseMonodromy_def, gaussianPulseMonodromy_def] at h0
  have hre0 : (Complex.exp (-(0 : ℂ) ^ 2)).re = 1 := by simp
  have hre2pi : (Complex.exp (-((2 * Real.pi : ℝ) : ℂ) ^ 2)).re =
      Real.exp (-(2 * Real.pi) ^ 2) := by
    rw [show -((2 * Real.pi : ℝ) : ℂ) ^ 2 = ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [Complex.ofReal_zero, hre0, hre2pi] at h0
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos Real.two_pi_pos))).ne h0

/-- **Manifold-level aperiodicity of `gaussianPulseMetric`**: unlike the `k = 1` Einstein–Rosen
wave (`einsteinRosenMetric_one_periodic_t`), `gaussianPulseMetric` is not `2π`-periodic in `t` on
`WeylCylindricalSpace`. -/
theorem gaussianPulseMetric_not_periodic_t :
    ¬ ∀ (x : WeylCylindricalSpace) (v w : TangentSpace weylModel x),
      gaussianPulseMetric (x.1 + 2 * Real.pi, x.2) v w = gaussianPulseMetric x v w := by
  intro hper
  let x : WeylCylindricalSpace := (0, ⟨1, one_pos⟩, 0, 0)
  have hx := hper x (weylDz x) (weylDz x)
  let x' : WeylCylindricalSpace := (x.1 + 2 * Real.pi, x.2)
  let v' : TangentSpace weylModel x' := weylDz x
  change gaussianPulseMetric x' v' v' = gaussianPulseMetric x (weylDz x) (weylDz x) at hx
  rw [gaussianPulseMetric_apply, gaussianPulseMetric_apply] at hx
  dsimp only [x', v'] at hx
  rw [weylDz_apply, weylCoordBasis_three] at hx
  simp only [neg_zero, mul_zero, add_zero, mul_one, zero_add] at hx
  have hpsi_eq :
      recoveredPsiReal gaussianPulseMonodromy (2 * Real.pi) 1 =
        recoveredPsiReal gaussianPulseMonodromy 0 1 := by
    dsimp only [x] at hx
    rw [zero_add] at hx
    exact mul_left_cancel₀ two_ne_zero (Real.exp_injective hx)
  have hm_cont : Continuous fun y : ℝ ↦ gaussianPulseMonodromy y :=
    differentiable_gaussianPulseMonodromy.continuous.comp Complex.continuous_ofReal
  have hre_eval (u : ℝ) : (gaussianPulseMonodromy (u : ℂ)).re = Real.exp (-u ^ 2) := by
    rw [gaussianPulseMonodromy_def, show -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hpsi0_ge : Real.exp (-1) ≤ recoveredPsiReal gaussianPulseMonodromy 0 1 := by
    rw [recoveredPsiReal_eq_integral hm_cont]
    simp_rw [hre_eval, one_mul, sub_zero]
    have hlow : ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.exp (-1) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-Real.cos θ ^ 2) :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)) fun θ _ ↦
          Real.exp_le_exp.mpr (by linarith [Real.cos_sq_le_one θ])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    exact (show Real.exp (-1) = (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.exp (-1)) by
      field_simp [Real.two_pi_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr Real.two_pi_pos.le))
  have hpsi2pi_le : recoveredPsiReal gaussianPulseMonodromy (2 * Real.pi) 1 ≤ Real.exp (-9) := by
    rw [recoveredPsiReal_eq_integral hm_cont]
    simp_rw [hre_eval, one_mul]
    have hhigh : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(Real.cos θ - 2 * Real.pi) ^ 2) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.exp (-9) :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        intervalIntegrable_const fun θ _ ↦
          Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi, Real.cos_le_one θ])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hhigh
    exact (mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hexp_lt : Real.exp (-9 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Non-stationarity of the Gaussian pulse wave**: `∂_t` is not a Killing vector field of
`gaussianPulseMetric` (witnessed at `t = 10, ρ = 1`, where
`∂_t ψ(10, 1) = -(2π)⁻¹ ∫₀^{2π} -2(cos θ - 10) exp(-(cos θ - 10)²) dθ ≤ -18 exp(-121) < 0`). -/
theorem not_isKillingField_weylDt_gaussianPulseMetric :
    ¬ gaussianPulseMetric.IsKillingField gaussianPulseMetric.leviCivitaConnection weylDt := by
  rw [gaussianPulseMetric_def]
  refine not_isKillingField_weylDt_monodromyWeylMetric_of_deriv_ne_zero
    differentiable_gaussianPulseMonodromy gaussianPulseMonodromy_im_eq_zero
    (t := 10) (r := 1) one_pos ?_
  have hd_gauss (z : ℂ) :
      deriv gaussianPulseMonodromy z = -2 * z * Complex.exp (-z ^ 2) := by
    rw [funext gaussianPulseMonodromy_def]
    have hq : HasDerivAt (fun w : ℂ ↦ -w ^ 2) (-2 * z) z :=
      ((hasDerivAt_pow 2 z).neg).congr_deriv (by ring)
    exact ((hq.cexp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv
  have hdm_cont : Continuous fun x : ℝ ↦ deriv gaussianPulseMonodromy x :=
    differentiable_gaussianPulseMonodromy.deriv.continuous.comp Complex.continuous_ofReal
  rw [deriv_recoveredPsiReal_t differentiable_gaussianPulseMonodromy,
    recoveredPsiReal_eq_integral hdm_cont]
  have hre_dm (u : ℝ) :
      (deriv gaussianPulseMonodromy (u : ℂ)).re = -2 * u * Real.exp (-u ^ 2) := by
    rw [hd_gauss, show -2 * (u : ℂ) * Complex.exp (-(u : ℂ) ^ 2) =
        ((-2 * u : ℝ) : ℂ) * Complex.exp ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hre_dm, one_mul]
  have hlow : ∫ _ in (0 : ℝ)..(2 * Real.pi), (18 * Real.exp (-121)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), -2 * (Real.cos θ - 10) * Real.exp (-(Real.cos θ - 10) ^ 2) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)) fun θ _ ↦ by
        have hcos_lo := Real.neg_one_le_cos θ; have hcos_hi := Real.cos_le_one θ
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (by linarith)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
  exact neg_ne_zero.mpr (lt_of_lt_of_le
    (mul_pos (inv_pos.mpr Real.two_pi_pos)
      (mul_pos Real.two_pi_pos (mul_pos (by norm_num) (Real.exp_pos (-121)))))
    (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr Real.two_pi_pos.le))).ne'

/-- **Joint summary theorem for the aperiodic Gaussian gravitational pulse wave**
`(WeylCylindricalSpace, gaussianPulseMetric)`, establishing Lorentzian `(3, 1)` signature, exact
vacuum Einstein equations `Ric = 0`, commuting spacelike Killing vector fields `∂_φ` and `∂_z`,
timelike `∂_t`, round-trip monodromy extraction, non-`2π`-periodicity (both of `ψ` and of the
metric `gaussianPulseMetric` on `WeylCylindricalSpace`), and strict non-stationarity
(`¬ IsKillingField _ weylDt`). -/
theorem gaussianPulse_summary :
    IsLorentzianMetric 3 gaussianPulseMetric ∧
      (∀ x : WeylCylindricalSpace, gaussianPulseMetric.leviCivitaConnection.ricciTensor x = 0) ∧
      gaussianPulseMetric.IsKillingField gaussianPulseMetric.leviCivitaConnection weylDphi ∧
      gaussianPulseMetric.IsKillingField gaussianPulseMetric.leviCivitaConnection weylDz ∧
      (∀ x : WeylCylindricalSpace, mlieBracket weylModel weylDphi weylDz x = 0) ∧
      (∀ x : WeylCylindricalSpace,
        IsSpacelikeVector gaussianPulseMetric x (weylDphi x) ∧
          IsSpacelikeVector gaussianPulseMetric x (weylDz x) ∧
          IsTimelikeVector gaussianPulseMetric x (weylDt x)) ∧
      (∀ τ : ℂ, diagonalMonodromy gaussianPulseMetric τ = gaussianPulseMonodromy τ) ∧
      (¬ ∀ t ρ : ℝ,
        recoveredPsiReal gaussianPulseMonodromy (t + 2 * Real.pi) ρ =
          recoveredPsiReal gaussianPulseMonodromy t ρ) ∧
      (¬ ∀ (x : WeylCylindricalSpace) (v w : TangentSpace weylModel x),
        gaussianPulseMetric (x.1 + 2 * Real.pi, x.2) v w = gaussianPulseMetric x v w) ∧
      ¬ gaussianPulseMetric.IsKillingField gaussianPulseMetric.leviCivitaConnection weylDt :=
  ⟨by rw [gaussianPulseMetric_def]; exact isLorentzianMetric_monodromyWeylMetric _ _ _,
    fun x ↦ by rw [gaussianPulseMetric_def]; exact ricciTensor_monodromyWeylMetric_eq_zero _ _ _ x,
    by rw [gaussianPulseMetric_def]; exact isKillingField_monodromyWeylMetric_weylDphi _ _ _,
    by rw [gaussianPulseMetric_def]; exact isKillingField_monodromyWeylMetric_weylDz _ _ _,
    mlieBracket_weylDphi_weylDz,
    fun x ↦ ⟨by rw [gaussianPulseMetric_def]
                exact isSpacelikeVector_weylDphi_monodromyWeylMetric _ _ _ x,
      by rw [gaussianPulseMetric_def]; exact isSpacelikeVector_weylDz_monodromyWeylMetric _ _ _ x,
      by rw [gaussianPulseMetric_def]; exact isTimelikeVector_weylDt_monodromyWeylMetric _ _ _ x⟩,
    diagonalMonodromy_gaussianPulseMetric,
    gaussianPulse_not_periodic, gaussianPulseMetric_not_periodic_t,
    not_isKillingField_weylDt_gaussianPulseMetric⟩

end Papers.arxiv_2106_13252

end
