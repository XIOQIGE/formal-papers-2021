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

public import Papers.arxiv_2106_13252.DiagonalMonodromy
public import Papers.arxiv_2106_13252.SpectralPDERecovery

/-!
# Universal Monodromy Metric Recovery and Gravitational Pulse Waves

This module formalizes the universal diagonal monodromy metric recovery procedure and its extension
to finite gravitational pulse-wave superpositions in Robert F. Penna's *Einstein–Rosen waves and the
Geroch group* (`arXiv:2106.13252v1`). All results hold unconditionally under standard Lean axioms.

For any entire monodromy function `m : ℂ → ℂ` taking real values on the real axis (`∀ x : ℝ,
(m x).im = 0`), substituting the universal twistor/Weyl spectral parameter
$$\tau = \frac{\rho}{2}(\zeta + \zeta^{-1}) - t$$
and extracting the `n = 0` unit-circle Laurent coefficient `ψ(t, ρ) = m_0` together with the
Breitenlohner–Maison loop-cocycle residue
$$\gamma(t, \rho) = 2\,\mathrm{Res}_{\zeta = 0}\!\left(m_- \frac{d}{d\zeta} m_+\right)$$
produces globally smooth real metric potentials `recoveredPsiReal m` and `recoveredGammaReal m` on
`ℝ × ℝ` whose associated four-dimensional Weyl cylindrical spacetime
`(WeylCylindricalSpace, monodromyWeylMetric m hm hm_real)` is a genuine smooth Lorentzian `(3, 1)`
solution of the vacuum Einstein equations `Ric = 0` with commuting spacelike Killing vector fields
`∂_φ` and `∂_z`, and round-trip extraction `diagonalMonodromy` recovers `m` identically on `ℂ`.

Specializing to finite linear combinations of cosine modes
$$m(\tau) = \sum_{j \in s} c_j \cos(k_j \tau)$$
recovers gravitational **pulse waves** (`pulseWaveMetric s c k`), in which `ψ(t, ρ)` is the exact
linear superposition `∑ j ∈ s, c_j ψ_{k_j}(t, ρ)` of Einstein–Rosen waves with different wave
numbers while `γ(t, ρ)` incorporates all quadratic cross-mode Laurent couplings. Concrete harmonic
and Gaussian pulse-wave spacetimes are constructed in `PulseWaveExamples`.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `recoveredPsiReal`, `recoveredPsiReal_def`, `recoveredGammaReal`, `recoveredGammaReal_def`,
  `contDiff_recoveredPsiReal`, `contDiff_recoveredGammaReal`, `contDiffOn_recoveredPsiReal`,
  `contDiffOn_recoveredGammaReal`: real metric potentials recovered from an entire monodromy
  function `m : ℂ → ℂ` and their global `C^∞` smoothness on `ℝ × ℝ` and `ℝ × (0, ∞)`.
* `recoveredPsiReal_zero_right`, `recoveredPsiReal_zero_right_even`,
  `not_forall_recoveredPsiReal_zero_right_eq`, `recoveredGammaReal_zero_right`,
  `recoveredPsiReal_eq_integral`, `hasDerivAt_recoveredPsiReal_t`, `deriv_recoveredPsiReal_t`,
  `recoveredGammaReal_eq_tsum`, `wave_recoveredPsiReal`, `deriv_recoveredGammaReal_t`,
  `deriv_recoveredGammaReal_rho`: axis boundary values (`ψ(t, 0) = Re m(-t)`, `γ(t, 0) = 0`, and
  the `sin τ` counterexample to `ψ(t, 0) = Re m(t)`), integral and quadratic series
  representations, and universal cylindrical wave / quadrature PDEs.
* `monodromyWeylMetric`, `monodromyWeylMetric_def`, `monodromyWeylMetric_apply`,
  `monodromyWeylMetric_basis`, `signature_monodromyWeylMetric`,
  `isLorentzianMetric_monodromyWeylMetric`, `ricciTensor_monodromyWeylMetric_eq_zero`,
  `scalarCurvature_monodromyWeylMetric_eq_zero`, `isDiagonalWeylMonodromy_monodromyWeylMetric`,
  `diagonalMonodromy_monodromyWeylMetric`, `weylMonodromyMatrix_monodromyWeylMetric`: universal
  Lorentzian `(3, 1)` vacuum (`Ric = 0`, `R = 0`) Weyl spacetime recovered from any real-on-`ℝ`
  entire monodromy function and round-trip monodromy extraction.
* `isKillingField_monodromyWeylMetric_weylDphi`, `isKillingField_monodromyWeylMetric_weylDz`,
  `isSpacelikeVector_weylDphi_monodromyWeylMetric`, `isSpacelikeVector_weylDz_monodromyWeylMetric`,
  `isTimelikeVector_weylDt_monodromyWeylMetric`, `isKillingField_weylDt_monodromyWeylMetric_iff`,
  `not_isKillingField_weylDt_monodromyWeylMetric_of_deriv_ne_zero`: Killing symmetries, causal
  character, and exact stationarity characterization along `∂_t`.
* `pulseWaveMonodromy`, `pulseWaveMonodromy_def`, `differentiable_pulseWaveMonodromy`,
  `pulseWaveMonodromy_ofReal`, `pulseWaveMonodromy_im_eq_zero`, `pulseWaveMonodromy_even`,
  `spectralLaurentCoeff_pulseWaveMonodromy`, `spectralRecoveredPsi_cos_mul`,
  `recoveredPsiReal_pulseWaveMonodromy`, `recoveredPsiReal_pulseWaveMonodromy_zero_right`,
  `recoveredGammaReal_pulseWaveMonodromy_eq_tsum`: finite multi-mode pulse-wave monodromy, exact
  mode superposition for `ψ`, and quadratic residue coupling series for `γ`.
* `pulseWaveMetric`, `pulseWaveMetric_def`, `pulseWaveMetric_apply`,
  `isLorentzianMetric_pulseWaveMetric`, `ricciTensor_pulseWaveMetric_eq_zero`,
  `scalarCurvature_pulseWaveMetric_eq_zero`, `isKillingField_pulseWaveMetric_weylDphi`,
  `isKillingField_pulseWaveMetric_weylDz`, `diagonalMonodromy_pulseWaveMetric`,
  `weylMonodromyMatrix_pulseWaveMetric`: four-dimensional Lorentzian vacuum metric of an arbitrary
  finite gravitational pulse-wave superposition and its extracted monodromy.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Abstract (line 71) and Section 2 (lines 127–128): extension of the algebraic Geroch-group
    derivation to gravitational pulse waves obtained by superposing Einstein–Rosen waves with
    different wave numbers.
  - Section 3 (lines 134–145): characterization of diagonal Weyl vacuum metrics by a single
    monodromy function `m(τ)` obtained from the complexified symmetry-axis value `ψ(t, 0)` (noting
    the universal spectral sign `ψ(t, 0) = m(-t)`, which equals `m(t)` whenever `m` is even, as for
    `cos(k τ)` and `exp(-τ²)`).
  - Section 3 (`\eqref{eq:tau}`, line 151; line 190; `\eqref{eq:res}`, lines 201–206): universal
    spectral-parameter relation `τ = (ρ / 2)(ζ + ζ⁻¹) - t`, recovery `ψ(t, ρ) = m_0` for all
    diagonal metrics including pulse waves, and the Breitenlohner–Maison loop-cocycle residue
    formula `γ(t, ρ) = 2 Res_{ζ = 0}(m_- d m_+ / dζ)`.

## Formalization Notes

* `einsteinrosen.tex` (`arXiv:2106.13252v1`, line 143) claims
  that complexifying `ψ(t, 0)` gives `m(τ)` for any diagonal vacuum metric of the form
  `\eqref{eq:metric}` (`ds² = e^{2γ - 2ψ}(-dt² + dρ²) + e^{-2ψ} ρ² dφ² + e^{2ψ} dz²`). Under
  `\eqref{eq:tau}` (`τ = -t` at `ρ = 0`), this fails for `m(τ) = sin τ`
  (`not_forall_recoveredPsiReal_zero_right_eq`, a `(3, 1)` Lorentzian Ricci-flat metric with
  `ψ(π / 2, 0) = -1 ≠ 1 = sin(π / 2)`). The sharp axis identity is `ψ(t, 0) = Re m(-t)`
  (`recoveredPsiReal_zero_right`), matching `(m t).re` when `m` is even
  (`recoveredPsiReal_zero_right_even`), including `cos τ` and cosine pulse waves.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Bundle CovariantDerivative Function Lorentzian Manifold MeasureTheory Set
  TauCeti.Manifold VectorField
open scoped ContDiff Lorentzian Manifold Topology

/-! ### 1. Universal Real Monodromy Recovery and Vacuum Weyl Metrics -/

/-- The real metric potential `ψ(t, ρ)` recovered from an entire monodromy function `m : ℂ → ℂ`
as the real part of the `n = 0` spectral Laurent coefficient `spectralRecoveredPsi`. -/
def recoveredPsiReal (m : ℂ → ℂ) (t ρ : ℝ) : ℝ := (spectralRecoveredPsi m t ρ).re

/-- Unfolding equation for `recoveredPsiReal`. -/
theorem recoveredPsiReal_def (m : ℂ → ℂ) (t ρ : ℝ) :
    recoveredPsiReal m t ρ = (spectralRecoveredPsi m t ρ).re := by rfl

/-- The real metric function `γ(t, ρ)` recovered from an entire monodromy function `m : ℂ → ℂ`
as the real part of the Breitenlohner–Maison loop-cocycle residue
`spectralRecoveredGamma`. -/
def recoveredGammaReal (m : ℂ → ℂ) (t ρ : ℝ) : ℝ := (spectralRecoveredGamma m t ρ).re

/-- Unfolding equation for `recoveredGammaReal`. -/
theorem recoveredGammaReal_def (m : ℂ → ℂ) (t ρ : ℝ) :
    recoveredGammaReal m t ρ = (spectralRecoveredGamma m t ρ).re := by rfl

/-- Global `C^∞` smoothness of `(t, ρ) ↦ recoveredPsiReal m t ρ` on `ℝ × ℝ` for any entire
monodromy function `m : ℂ → ℂ`. -/
theorem contDiff_recoveredPsiReal {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiff ℝ ∞ (Function.uncurry (recoveredPsiReal m)) :=
  Complex.reCLM.contDiff.comp (contDiff_spectralRecoveredPsi hm)

/-- Global `C^∞` smoothness of `(t, ρ) ↦ recoveredGammaReal m t ρ` on `ℝ × ℝ` for any entire
monodromy function `m : ℂ → ℂ`. -/
theorem contDiff_recoveredGammaReal {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiff ℝ ∞ (Function.uncurry (recoveredGammaReal m)) :=
  Complex.reCLM.contDiff.comp (contDiff_spectralRecoveredGamma hm)

/-- Smoothness of `recoveredPsiReal m` on the open radial half-plane `ℝ × (0, ∞)`. -/
theorem contDiffOn_recoveredPsiReal {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiffOn ℝ ∞ (Function.uncurry (recoveredPsiReal m)) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiff_recoveredPsiReal hm).contDiffOn

/-- Smoothness of `recoveredGammaReal m` on the open radial half-plane `ℝ × (0, ∞)`. -/
theorem contDiffOn_recoveredGammaReal {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiffOn ℝ ∞ (Function.uncurry (recoveredGammaReal m)) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiff_recoveredGammaReal hm).contDiffOn

/-- Axis boundary value `recoveredPsiReal m t 0 = (m (-t)).re` on the symmetry axis `ρ = 0`. -/
@[simp, grind =] theorem recoveredPsiReal_zero_right (m : ℂ → ℂ) (t : ℝ) :
    recoveredPsiReal m t 0 = (m (-t)).re := by
  rw [recoveredPsiReal_def, spectralRecoveredPsi_zero_right]

/-- For an even monodromy function (`∀ z, m (-z) = m z`), the symmetry-axis value simplifies to
`recoveredPsiReal m t 0 = (m t).re`. -/
theorem recoveredPsiReal_zero_right_even {m : ℂ → ℂ} (heven : ∀ z : ℂ, m (-z) = m z) (t : ℝ) :
    recoveredPsiReal m t 0 = (m t).re := by rw [recoveredPsiReal_zero_right, heven]

/-- Axis boundary value `recoveredGammaReal m t 0 = 0` on the symmetry axis `ρ = 0`, ensuring
elementary flatness along the axis. -/
@[simp, grind =] theorem recoveredGammaReal_zero_right (m : ℂ → ℂ) (t : ℝ) :
    recoveredGammaReal m t 0 = 0 := by
  rw [recoveredGammaReal_def, spectralRecoveredGamma_zero_right, Complex.zero_re]

/-- Integral representation
`recoveredPsiReal m t ρ = (2π)⁻¹ ∫₀^{2π} Re m(ρ cos θ - t) dθ`
for any function `m : ℂ → ℂ` whose restriction to `ℝ` is continuous. -/
theorem recoveredPsiReal_eq_integral {m : ℂ → ℂ} (hm_cont : Continuous fun x : ℝ ↦ m x)
    (t ρ : ℝ) :
    recoveredPsiReal m t ρ =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (m (((ρ * Real.cos θ - t : ℝ) : ℂ))).re := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ m (((ρ * Real.cos θ - t : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) :=
    (hm_cont.comp ((continuous_const.mul Real.continuous_cos).sub
      continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  rw [recoveredPsiReal_def, spectralRecoveredPsi_eq_integral,
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (Complex.reCLM.intervalIntegral_comp_comm hint).symm

/-- Time derivative `HasDerivAt` of `recoveredPsiReal m`:
`∂_t (recoveredPsiReal m t ρ) = -recoveredPsiReal (deriv m) t ρ`. -/
theorem hasDerivAt_recoveredPsiReal_t {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    HasDerivAt (fun s ↦ recoveredPsiReal m s ρ) (-recoveredPsiReal (deriv m) t ρ) t := by
  have hc : HasDerivAt (fun s ↦ spectralRecoveredPsi m s ρ)
      (-spectralRecoveredPsi (deriv m) t ρ) t := by
    simp_rw [spectralRecoveredPsi_def]
    exact hasDerivAt_spectralLaurentCoeff_t hm t ρ 0
  simpa [Function.comp_def, recoveredPsiReal_def] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc

/-- Pointwise time derivative `∂_t (recoveredPsiReal m t ρ) = -recoveredPsiReal (deriv m) t ρ`. -/
theorem deriv_recoveredPsiReal_t {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    deriv (fun s ↦ recoveredPsiReal m s ρ) t = -recoveredPsiReal (deriv m) t ρ :=
  (hasDerivAt_recoveredPsiReal_t hm t ρ).deriv

/-- Quadratic Laurent-series representation
`recoveredGammaReal m t ρ = 2 ∑' n : ℕ, (n + 1) * (Re a_{n+1}(t, ρ))²`
for any real-on-`ℝ` entire monodromy function `m`. -/
theorem recoveredGammaReal_eq_tsum {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t ρ : ℝ) :
    recoveredGammaReal m t ρ =
      2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (spectralLaurentCoeff m t ρ (n + 1)).re ^ 2 := by
  have hs : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) ^ 2) :=
    ((hasLaurentSeriesOnAnnulus_comp_spectralParam hm t
      ρ).hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self one_pos
      ENNReal.ofReal_lt_top).summable.congr fun n ↦ by
        rw [spectralLaurentCoeff_neg hm t ρ (n + 1), mul_assoc, ← sq]
  have hm_cont : Continuous fun x : ℝ ↦ m x := hm.continuous.comp Complex.continuous_ofReal
  have hre := Complex.reCLM.map_tsum hs
  simp only [Complex.reCLM_apply] at hre
  rw [recoveredGammaReal_def, spectralRecoveredGamma_eq_tsum hm,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, hre]
  refine congrArg (2 * ·) (tsum_congr fun n ↦ ?_)
  have him := spectralLaurentCoeff_im_eq_zero hm_cont hm_real t ρ (n + 1)
  simp only [sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, him]

/-- Universal `(1 + 1)`-dimensional cylindrical wave equation
`∂_t² ψ - ∂_ρ² ψ - ρ⁻¹ ∂_ρ ψ = 0` for `recoveredPsiReal m` on `ℝ × (ℝ \ {0})`. -/
theorem wave_recoveredPsiReal {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (fun s ↦ deriv (fun u ↦ recoveredPsiReal m u ρ) s) t -
        deriv (fun s ↦ deriv (fun u ↦ recoveredPsiReal m t u) s) ρ -
        ρ⁻¹ * deriv (fun s ↦ recoveredPsiReal m t s) ρ = 0 := by
  have hw := (spectralRecovery_real_pde hm hm_real).2.2.2.2.1 t ρ hρ
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at hw
  simpa only [recoveredPsiReal_def] using hw

/-- Universal time-quadrature PDE `∂_t γ = 2 ρ (∂_t ψ)(∂_ρ ψ)` for `recoveredPsiReal m` and
`recoveredGammaReal m`. -/
theorem deriv_recoveredGammaReal_t {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t ρ : ℝ) :
    deriv (fun s ↦ recoveredGammaReal m s ρ) t =
      2 * ρ * deriv (fun s ↦ recoveredPsiReal m s ρ) t *
        deriv (fun r ↦ recoveredPsiReal m t r) ρ := by
  simpa only [recoveredPsiReal_def, recoveredGammaReal_def] using
    ((spectralRecovery_real_pde hm hm_real).2.2.2.2.2 t ρ).1

/-- Universal radial-quadrature PDE `∂_ρ γ = ρ ((∂_t ψ)² + (∂_ρ ψ)²)` for `recoveredPsiReal m` and
`recoveredGammaReal m`. -/
theorem deriv_recoveredGammaReal_rho {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t ρ : ℝ) :
    deriv (fun r ↦ recoveredGammaReal m t r) ρ =
      ρ * (deriv (fun s ↦ recoveredPsiReal m s ρ) t ^ 2 +
        deriv (fun r ↦ recoveredPsiReal m t r) ρ ^ 2) := by
  simpa only [recoveredPsiReal_def, recoveredGammaReal_def] using
    ((spectralRecovery_real_pde hm hm_real).2.2.2.2.2 t ρ).2

/-- The four-dimensional **Weyl cylindrical metric recovered from a real-on-`ℝ` entire monodromy
function** `m : ℂ → ℂ` on `WeylCylindricalSpace = ℝ × (0, ∞) × (ℝ ⧸ 2πℤ) × ℝ`. -/
def monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  weylCylindricalMetric (recoveredPsiReal m) (recoveredGammaReal m)
    (spectralRecovery_real_pde hm hm_real).1.contDiffOn
    (spectralRecovery_real_pde hm hm_real).2.1.contDiffOn

/-- Unfolding equation expressing `monodromyWeylMetric` as a `weylCylindricalMetric`. -/
theorem monodromyWeylMetric_def (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    monodromyWeylMetric m hm hm_real =
      weylCylindricalMetric (recoveredPsiReal m) (recoveredGammaReal m)
        (contDiffOn_recoveredPsiReal hm) (contDiffOn_recoveredGammaReal hm) := by rfl

@[simp, grind =] theorem monodromyWeylMetric_apply (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    monodromyWeylMetric m hm hm_real x v w =
      Real.exp (2 * (recoveredGammaReal m x.1 (x.2.1 : ℝ) -
          recoveredPsiReal m x.1 (x.2.1 : ℝ))) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * recoveredPsiReal m x.1 (x.2.1 : ℝ)) *
          v.2.2.1 * w.2.2.1 +
        Real.exp (2 * recoveredPsiReal m x.1 (x.2.1 : ℝ)) * v.2.2.2 * w.2.2.2 := by
  rw [monodromyWeylMetric_def, weylCylindricalMetric_apply]

/-- Diagonal coordinate Gram matrix of `monodromyWeylMetric m hm hm_real` in `weylCoordBasis`. -/
@[grind =] theorem monodromyWeylMetric_basis (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) (i j : Fin 4) :
    monodromyWeylMetric m hm hm_real x (weylCoordBasis i) (weylCoordBasis j) =
      if i = j then match i with
        | 0 => -Real.exp (2 * (recoveredGammaReal m x.1 (x.2.1 : ℝ) -
            recoveredPsiReal m x.1 (x.2.1 : ℝ)))
        | 1 => Real.exp (2 * (recoveredGammaReal m x.1 (x.2.1 : ℝ) -
            recoveredPsiReal m x.1 (x.2.1 : ℝ)))
        | 2 => (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * recoveredPsiReal m x.1 (x.2.1 : ℝ))
        | 3 => Real.exp (2 * recoveredPsiReal m x.1 (x.2.1 : ℝ))
      else 0 := by
  rw [monodromyWeylMetric_def, weylCylindricalMetric_basis]
  split_ifs <;> fin_cases i <;> rfl

/-- At every point `x : WeylCylindricalSpace`, `monodromyWeylMetric m hm hm_real` has Lorentzian
signature `(3, 1)`. -/
theorem signature_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    (monodromyWeylMetric m hm hm_real).signature x = (3, 1) := by
  rw [monodromyWeylMetric_def]; exact signature_weylCylindricalMetric _ _ _ _ x

/-- Every `monodromyWeylMetric m hm hm_real` is a Lorentzian metric of spatial dimension `3`
(signature `(3, 1)` everywhere on `WeylCylindricalSpace`). -/
theorem isLorentzianMetric_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    IsLorentzianMetric 3 (monodromyWeylMetric m hm hm_real) := by
  rw [monodromyWeylMetric_def]; exact isLorentzianMetric_weylCylindricalMetric _ _ _ _

/-- **Universal Vacuum Einstein Theorem for Diagonal Monodromy Recovery**: for every entire
monodromy function `m : ℂ → ℂ` taking real values on `ℝ`, `monodromyWeylMetric m hm hm_real` has
identically vanishing Ricci tensor (`Ric = 0`) everywhere on `WeylCylindricalSpace`. -/
theorem ricciTensor_monodromyWeylMetric_eq_zero (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    (monodromyWeylMetric m hm hm_real).leviCivitaConnection.ricciTensor x = 0 := by
  rw [monodromyWeylMetric_def]
  exact ricciTensor_weylCylindricalMetric_eq_zero (recoveredPsiReal m) (recoveredGammaReal m)
    (contDiffOn_recoveredPsiReal hm) (contDiffOn_recoveredGammaReal hm)
    (fun t r hr ↦ wave_recoveredPsiReal hm hm_real t hr.ne')
    (fun t r _ ↦ deriv_recoveredGammaReal_rho hm hm_real t r)
    (fun t r _ ↦ deriv_recoveredGammaReal_t hm hm_real t r) x

/-- Counterexample to the unqualified symmetry-axis identity `ψ(t, 0) = (m t).re` under the
spectral-parameter substitution `τ = (ρ / 2)(ζ + ζ⁻¹) - t`: `m(τ) = sin τ` is entire and
real on `ℝ` and generates a `(3, 1)` Lorentzian Ricci-flat Weyl metric via
`monodromyWeylMetric`, yet `recoveredPsiReal Complex.sin (π / 2) 0 = -1 ≠ 1 = sin(π / 2)`. -/
theorem not_forall_recoveredPsiReal_zero_right_eq :
    ¬ ∀ (m : ℂ → ℂ) (hm : Differentiable ℂ m) (hm_real : ∀ x : ℝ, (m x).im = 0),
      IsLorentzianMetric 3 (monodromyWeylMetric m hm hm_real) →
      (∀ x : WeylCylindricalSpace,
        (monodromyWeylMetric m hm hm_real).leviCivitaConnection.ricciTensor x = 0) →
      ∀ t : ℝ, recoveredPsiReal m t 0 = (m t).re := by
  intro h
  have hsin_real : ∀ x : ℝ, (Complex.sin x).im = 0 := fun x ↦ by
    rw [← Complex.ofReal_sin, Complex.ofReal_im]
  have hpi2 := h Complex.sin Complex.differentiable_sin hsin_real
    (isLorentzianMetric_monodromyWeylMetric Complex.sin Complex.differentiable_sin hsin_real)
    (ricciTensor_monodromyWeylMetric_eq_zero Complex.sin Complex.differentiable_sin hsin_real)
    (Real.pi / 2)
  rw [recoveredPsiReal_zero_right, Complex.sin_neg, ← Complex.ofReal_sin,
    Real.sin_pi_div_two, Complex.neg_re, Complex.ofReal_re] at hpi2
  norm_num at hpi2

/-- Every `monodromyWeylMetric m hm hm_real` has vanishing scalar curvature (`R = 0`) everywhere on
`WeylCylindricalSpace`. -/
theorem scalarCurvature_monodromyWeylMetric_eq_zero (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    (monodromyWeylMetric m hm hm_real).scalarCurvature
      (monodromyWeylMetric m hm hm_real).leviCivitaConnection x = 0 := by
  rw [monodromyWeylMetric_def]
  exact scalarCurvature_weylCylindricalMetric_eq_zero (recoveredPsiReal m) (recoveredGammaReal m)
    (contDiffOn_recoveredPsiReal hm) (contDiffOn_recoveredGammaReal hm)
    (fun t r hr ↦ wave_recoveredPsiReal hm hm_real t hr.ne')
    (fun t r _ ↦ deriv_recoveredGammaReal_rho hm hm_real t r)
    (fun t r _ ↦ deriv_recoveredGammaReal_t hm hm_real t r) x

/-- Any real-on-`ℝ` entire function `m` satisfies `IsDiagonalWeylMonodromy` for the four-dimensional
metric `monodromyWeylMetric m hm hm_real` recovered from `m`. -/
theorem isDiagonalWeylMonodromy_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    IsDiagonalWeylMonodromy (monodromyWeylMetric m hm hm_real) m := by
  rw [isDiagonalWeylMonodromy_iff]
  refine ⟨hm, fun t ↦ ?_⟩
  rw [monodromyWeylMetric_def, weylMetricAxisPsi_weylCylindricalMetric _ _
      (contDiffOn_recoveredPsiReal hm) (contDiffOn_recoveredGammaReal hm)
      (((contDiff_recoveredPsiReal hm).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt),
    recoveredPsiReal_zero_right, Complex.ofReal_neg, neg_neg]
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hm_real t)

/-- **Universal round-trip monodromy extraction**: applying `diagonalMonodromy` to
`monodromyWeylMetric m hm hm_real` recovers the input entire monodromy `m` identically on `ℂ`. -/
@[simp] theorem diagonalMonodromy_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (τ : ℂ) :
    diagonalMonodromy (monodromyWeylMetric m hm hm_real) τ = m τ :=
  congrFun (isDiagonalWeylMonodromy_monodromyWeylMetric m hm hm_real).eq_diagonalMonodromy.symm τ

/-- Round-trip `SL(2, ℂ)` monodromy matrix:
`weylMonodromyMatrix (monodromyWeylMetric m hm hm_real) τ = diagSL2C (m τ)`. -/
theorem weylMonodromyMatrix_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (τ : ℂ) :
    weylMonodromyMatrix (monodromyWeylMetric m hm hm_real) τ = diagSL2C (m τ) := by
  rw [weylMonodromyMatrix_def, diagonalMonodromy_monodromyWeylMetric]

/-- The angular coordinate vector field `∂_φ` is a Killing vector field of
`monodromyWeylMetric m hm hm_real`. -/
theorem isKillingField_monodromyWeylMetric_weylDphi (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    (monodromyWeylMetric m hm hm_real).IsKillingField
      (monodromyWeylMetric m hm hm_real).leviCivitaConnection weylDphi := by
  rw [monodromyWeylMetric_def]; exact isKillingField_weylDphi _ _ _ _

/-- The axial coordinate vector field `∂_z` is a Killing vector field of
`monodromyWeylMetric m hm hm_real`. -/
theorem isKillingField_monodromyWeylMetric_weylDz (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    (monodromyWeylMetric m hm hm_real).IsKillingField
      (monodromyWeylMetric m hm hm_real).leviCivitaConnection weylDz := by
  rw [monodromyWeylMetric_def]; exact isKillingField_weylDz _ _ _ _

/-- `∂_φ` is spacelike everywhere on `WeylCylindricalSpace` with respect to
`monodromyWeylMetric m hm hm_real`. -/
theorem isSpacelikeVector_weylDphi_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    IsSpacelikeVector (monodromyWeylMetric m hm hm_real) x (weylDphi x) := by
  rw [monodromyWeylMetric_def]; exact isSpacelikeVector_weylDphi _ _ _ _ x

/-- `∂_z` is spacelike everywhere on `WeylCylindricalSpace` with respect to
`monodromyWeylMetric m hm hm_real`. -/
theorem isSpacelikeVector_weylDz_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    IsSpacelikeVector (monodromyWeylMetric m hm hm_real) x (weylDz x) := by
  rw [monodromyWeylMetric_def]; exact isSpacelikeVector_weylDz _ _ _ _ x

/-- `∂_t` is timelike everywhere on `WeylCylindricalSpace` with respect to
`monodromyWeylMetric m hm hm_real`. -/
theorem isTimelikeVector_weylDt_monodromyWeylMetric (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (x : WeylCylindricalSpace) :
    IsTimelikeVector (monodromyWeylMetric m hm hm_real) x (weylDt x) := by
  rw [monodromyWeylMetric_def]; exact isTimelikeVector_weylDt _ _ _ _ x

/-- Exact stationarity characterization along `∂_t` for `monodromyWeylMetric`: because
`∂_t γ = 2 ρ (∂_t ψ)(∂_ρ ψ)`, `weylDt` is a Killing vector field of
`monodromyWeylMetric m hm hm_real` if and only if `∂_t (recoveredPsiReal m) = 0` everywhere on
`ℝ × (0, ∞)`. -/
theorem isKillingField_weylDt_monodromyWeylMetric_iff (m : ℂ → ℂ) (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    (monodromyWeylMetric m hm hm_real).IsKillingField
        (monodromyWeylMetric m hm hm_real).leviCivitaConnection weylDt ↔
      ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ), deriv (fun s ↦ recoveredPsiReal m s r) t = 0 := by
  rw [monodromyWeylMetric_def, isKillingField_weylDt_iff]
  refine ⟨fun h t r hr ↦ (h t r hr).1, fun h t r hr ↦ ⟨h t r hr, ?_⟩⟩
  rw [deriv_recoveredGammaReal_t hm hm_real, h t r hr]
  ring

/-- Non-stationarity criterion for `monodromyWeylMetric`: if `∂_t (recoveredPsiReal m) ≠ 0` at some
point `(t, r)` with `r > 0`, then `weylDt` is not a Killing vector field. -/
theorem not_isKillingField_weylDt_monodromyWeylMetric_of_deriv_ne_zero
    {m : ℂ → ℂ} (hm : Differentiable ℂ m) (hm_real : ∀ x : ℝ, (m x).im = 0)
    {t r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ))
    (hdt : deriv (fun s ↦ recoveredPsiReal m s r) t ≠ 0) :
    ¬ (monodromyWeylMetric m hm hm_real).IsKillingField
      (monodromyWeylMetric m hm hm_real).leviCivitaConnection weylDt :=
  fun hK ↦ hdt ((isKillingField_weylDt_monodromyWeylMetric_iff m hm hm_real).1 hK t r hr)

/-! ### 2. Finite Gravitational Pulse-Wave Superpositions -/

/-- The monodromy function `m(τ) = ∑ j ∈ s, c_j cos(k_j τ)` of a finite gravitational pulse-wave
superposition with amplitudes `c : ι → ℝ` and wave numbers `k : ι → ℝ` over `s : Finset ι`. -/
def pulseWaveMonodromy {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (τ : ℂ) : ℂ :=
  ∑ j ∈ s, (c j : ℂ) * Complex.cos (k j * τ)

/-- Unfolding equation for `pulseWaveMonodromy`. -/
theorem pulseWaveMonodromy_def {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (τ : ℂ) :
    pulseWaveMonodromy s c k τ = ∑ j ∈ s, (c j : ℂ) * Complex.cos (k j * τ) := by rfl

/-- `pulseWaveMonodromy s c k` is an entire (`Differentiable ℂ`) function on `ℂ`. -/
theorem differentiable_pulseWaveMonodromy {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    Differentiable ℂ (pulseWaveMonodromy s c k) := fun τ ↦ by
  rw [funext (pulseWaveMonodromy_def s c k)]
  exact DifferentiableAt.fun_sum fun j _ ↦ ((Complex.differentiableAt_cos.comp τ
    (differentiableAt_id.const_mul (k j : ℂ))).const_mul (c j : ℂ))

/-- On the real axis `τ = (x : ℂ)`, `pulseWaveMonodromy s c k x` coincides with the real cosine sum
`∑ j ∈ s, c j * cos(k j * x)`. -/
theorem pulseWaveMonodromy_ofReal {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (x : ℝ) :
    pulseWaveMonodromy s c k x = ((∑ j ∈ s, c j * Real.cos (k j * x) : ℝ) : ℂ) := by
  rw [pulseWaveMonodromy_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_cos]

/-- `pulseWaveMonodromy s c k` takes purely real values along the real axis. -/
theorem pulseWaveMonodromy_im_eq_zero {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (x : ℝ) :
    (pulseWaveMonodromy s c k x).im = 0 := by rw [pulseWaveMonodromy_ofReal, Complex.ofReal_im]

/-- Evenness `pulseWaveMonodromy s c k (-τ) = pulseWaveMonodromy s c k τ` on `ℂ`. -/
theorem pulseWaveMonodromy_even {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (τ : ℂ) :
    pulseWaveMonodromy s c k (-τ) = pulseWaveMonodromy s c k τ := by
  rw [pulseWaveMonodromy_def, pulseWaveMonodromy_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_neg, Complex.cos_neg]

/-- Exact linearity of `spectralLaurentCoeff` over `pulseWaveMonodromy s c k`. -/
theorem spectralLaurentCoeff_pulseWaveMonodromy {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (t ρ : ℝ) (n : ℤ) :
    spectralLaurentCoeff (pulseWaveMonodromy s c k) t ρ n =
      ∑ j ∈ s, (c j : ℂ) *
        spectralLaurentCoeff (fun τ : ℂ ↦ Complex.cos (k j * τ)) t ρ n := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, spectralLaurentCoeff_eq_integral]
    have hz : (fun θ : ℝ ↦ pulseWaveMonodromy ∅ c k (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * n * θ)) = fun _ ↦ 0 := by
      funext θ; simp [pulseWaveMonodromy_def]
    rw [hz, intervalIntegral.integral_zero, mul_zero]
  | insert j₀ s hj₀ ih =>
    rw [Finset.sum_insert hj₀, ← ih, spectralLaurentCoeff_eq_integral,
      spectralLaurentCoeff_eq_integral, spectralLaurentCoeff_eq_integral]
    let g₁ : ℝ → ℂ := fun θ ↦ (c j₀ : ℂ) *
      (Complex.cos ((k j₀ : ℂ) * ((ρ * Real.cos θ - t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * n * θ))
    let g₂ : ℝ → ℂ := fun θ ↦
      pulseWaveMonodromy s c k (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * n * θ)
    have hsplit : (fun θ : ℝ ↦
        pulseWaveMonodromy (insert j₀ s) c k (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * n * θ)) = fun θ ↦ g₁ θ + g₂ θ := by
      funext θ
      rw [pulseWaveMonodromy_def, Finset.sum_insert hj₀, ← pulseWaveMonodromy_def]
      dsimp [g₁, g₂]; ring
    have hg₂_cont : Continuous g₂ :=
      ((differentiable_pulseWaveMonodromy s c k).continuous.comp
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul Real.continuous_cos).sub continuous_const))).mul (by fun_prop)
    rw [hsplit, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by dsimp [g₁]; fun_prop) 0 (2 * Real.pi))
      (hg₂_cont.intervalIntegrable 0 (2 * Real.pi))]
    dsimp [g₁, g₂]
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Single-mode Jacobi–Anger recovery: for any real wave number `k : ℝ`, the `n = 0` spectral
Laurent coefficient of `τ ↦ cos(k τ)` equals `einsteinRosenPsi k t ρ = J_0(k ρ) cos(k t)`. -/
theorem spectralRecoveredPsi_cos_mul (k t ρ : ℝ) :
    spectralRecoveredPsi (fun τ : ℂ ↦ Complex.cos (k * τ)) t ρ =
      (einsteinRosenPsi k t ρ : ℂ) := by
  rw [spectralRecoveredPsi_eq_integral]
  have hcos_exp (u : ℂ) :
      Complex.cos u = (2 : ℂ)⁻¹ * (Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) := by
    have h1 := Complex.exp_mul_I u
    have h2 := Complex.exp_mul_I (-u)
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    calc
      Complex.cos u = (2 : ℂ)⁻¹ * (2 * Complex.cos u) := by
        rw [inv_mul_cancel_left₀ two_ne_zero]
      _ = (2 : ℂ)⁻¹ * (Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) := by
        linear_combination (2 : ℂ)⁻¹ * (-h1 - h2)
  let f₁ : ℝ → ℂ := fun θ ↦
    Complex.exp (-Complex.I * (k : ℂ) * t) *
      Complex.exp (Complex.I * ((k * ρ : ℝ) : ℂ) * Real.cos θ)
  let f₂ : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (k : ℂ) * t) *
      Complex.exp (Complex.I * ((-(k * ρ) : ℝ) : ℂ) * Real.cos θ)
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.cos ((k : ℂ) * ((ρ * Real.cos θ - t : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f₁ θ + f₂ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _hθ ↦ ?_
    rw [hcos_exp]
    congr 1
    dsimp [f₁, f₂]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hint₁ : IntervalIntegrable f₁ volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [f₁]; fun_prop) 0 (2 * Real.pi)
  have hint₂ : IntervalIntegrable f₂ volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by dsimp [f₂]; fun_prop) 0 (2 * Real.pi)
  have hj₁ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k * ρ : ℝ) : ℂ) * Real.cos θ) =
      2 * Real.pi * (Real.besselJ 0 (k * ρ) : ℂ) := by
    simpa [sub_zero] using Real.integral_exp_I_mul_cos_sub (k * ρ) 0
  have hj₂ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((-(k * ρ) : ℝ) : ℂ) * Real.cos θ) =
      2 * Real.pi * (Real.besselJ 0 (k * ρ) : ℂ) := by
    simpa [sub_zero, Real.even_besselJ_zero (k * ρ)] using
      Real.integral_exp_I_mul_cos_sub (-(k * ρ)) 0
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hexp_cos :
      (2 : ℂ)⁻¹ * (Complex.exp (-Complex.I * (k : ℂ) * t) +
        Complex.exp (Complex.I * (k : ℂ) * t)) = (Real.cos (k * t) : ℂ) := by
    rw [Complex.ofReal_cos, hcos_exp]
    congr 1
    rw [show ((k * t : ℝ) : ℂ) * Complex.I = Complex.I * (k : ℂ) * t by push_cast; ring,
      show -((k * t : ℝ) : ℂ) * Complex.I = -Complex.I * (k : ℂ) * t by push_cast; ring,
      add_comm]
  rw [hcongr, intervalIntegral.integral_add hint₁ hint₂]
  dsimp [f₁, f₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hj₁, hj₂,
    einsteinRosenPsi_def, Complex.ofReal_mul]
  calc
    (2 * Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
        (Complex.exp (-Complex.I * (k : ℂ) * t) * (2 * Real.pi * (Real.besselJ 0 (k * ρ) : ℂ)) +
          Complex.exp (Complex.I * (k : ℂ) * t) * (2 * Real.pi * (Real.besselJ 0 (k * ρ) : ℂ))))
      = ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)) * ((Real.besselJ 0 (k * ρ) : ℂ) *
          ((2 : ℂ)⁻¹ * (Complex.exp (-Complex.I * (k : ℂ) * t) +
            Complex.exp (Complex.I * (k : ℂ) * t)))) := by ring
    _ = (Real.besselJ 0 (k * ρ) : ℂ) * (Real.cos (k * t) : ℂ) := by
      rw [inv_mul_cancel₀ h2pi_ne, one_mul, hexp_cos]

/-- **Linear Superposition of `ψ` for Gravitational Pulse Waves**: recovering `ψ` from
`pulseWaveMonodromy s c k` yields the exact linear superposition
`∑ j ∈ s, c_j ψ_{k_j}(t, ρ)` of Einstein–Rosen waves with wave numbers `k_j`. -/
theorem recoveredPsiReal_pulseWaveMonodromy {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (t ρ : ℝ) :
    recoveredPsiReal (pulseWaveMonodromy s c k) t ρ =
      ∑ j ∈ s, c j * einsteinRosenPsi (k j) t ρ := by
  rw [recoveredPsiReal_def, spectralRecoveredPsi_def,
    spectralLaurentCoeff_pulseWaveMonodromy]
  have hsum :
      (∑ j ∈ s, (c j : ℂ) *
        spectralLaurentCoeff (fun τ : ℂ ↦ Complex.cos (k j * τ)) t ρ 0) =
      ((∑ j ∈ s, c j * einsteinRosenPsi (k j) t ρ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [← spectralRecoveredPsi_def, spectralRecoveredPsi_cos_mul, Complex.ofReal_mul]
  rw [hsum, Complex.ofReal_re]

/-- Axis boundary value `recoveredPsiReal (pulseWaveMonodromy s c k) t 0 =
∑ j ∈ s, c_j cos(k_j t)`. -/
theorem recoveredPsiReal_pulseWaveMonodromy_zero_right {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (t : ℝ) :
    recoveredPsiReal (pulseWaveMonodromy s c k) t 0 =
      ∑ j ∈ s, c j * Real.cos (k j * t) := by
  rw [recoveredPsiReal_pulseWaveMonodromy]
  simp

/-- **Quadratic Mode-Coupling Series for `γ` in Gravitational Pulse Waves**: `recoveredGammaReal`
evaluates to `2 ∑' n : ℕ, (n + 1) * (∑ j ∈ s, c_j Re a^{(j)}_{n+1}(t, ρ))²`, exhibiting the
nonlinear cross-mode gravitational interaction in `γ`. -/
theorem recoveredGammaReal_pulseWaveMonodromy_eq_tsum {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (t ρ : ℝ) :
    recoveredGammaReal (pulseWaveMonodromy s c k) t ρ =
      2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        (∑ j ∈ s, c j *
          (spectralLaurentCoeff (fun τ : ℂ ↦ Complex.cos (k j * τ)) t ρ (n + 1)).re) ^
          2 := by
  rw [recoveredGammaReal_eq_tsum (differentiable_pulseWaveMonodromy s c k)
    (pulseWaveMonodromy_im_eq_zero s c k)]
  refine congrArg (2 * ·) (tsum_congr fun n ↦ ?_)
  rw [spectralLaurentCoeff_pulseWaveMonodromy, Complex.re_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _hj ↦ Complex.re_ofReal_mul (c j) _

/-- The four-dimensional **gravitational pulse-wave metric** on `WeylCylindricalSpace` recovered
from `pulseWaveMonodromy s c k`. -/
def pulseWaveMetric {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  monodromyWeylMetric (pulseWaveMonodromy s c k)
    (differentiable_pulseWaveMonodromy s c k) (pulseWaveMonodromy_im_eq_zero s c k)

/-- Unfolding equation for `pulseWaveMetric`. -/
theorem pulseWaveMetric_def {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    pulseWaveMetric s c k =
      monodromyWeylMetric (pulseWaveMonodromy s c k)
        (differentiable_pulseWaveMonodromy s c k) (pulseWaveMonodromy_im_eq_zero s c k) := by rfl

@[simp, grind =] theorem pulseWaveMetric_apply {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (x : WeylCylindricalSpace) (v w : TangentSpace weylModel x) :
    pulseWaveMetric s c k x v w =
      Real.exp (2 * (recoveredGammaReal (pulseWaveMonodromy s c k) x.1 (x.2.1 : ℝ) -
          recoveredPsiReal (pulseWaveMonodromy s c k) x.1 (x.2.1 : ℝ))) *
          (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 *
          Real.exp (-2 * recoveredPsiReal (pulseWaveMonodromy s c k) x.1 (x.2.1 : ℝ)) *
          v.2.2.1 * w.2.2.1 +
        Real.exp (2 * recoveredPsiReal (pulseWaveMonodromy s c k) x.1 (x.2.1 : ℝ)) *
          v.2.2.2 * w.2.2.2 := by
  rw [pulseWaveMetric_def, monodromyWeylMetric_apply]

/-- Every `pulseWaveMetric s c k` is a Lorentzian metric of signature `(3, 1)` everywhere on
`WeylCylindricalSpace`. -/
theorem isLorentzianMetric_pulseWaveMetric {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    IsLorentzianMetric 3 (pulseWaveMetric s c k) := by
  rw [pulseWaveMetric_def]; exact isLorentzianMetric_monodromyWeylMetric _ _ _

/-- **Vacuum Einstein Equations for Gravitational Pulse Waves**: every finite pulse-wave
superposition `pulseWaveMetric s c k` is Ricci-flat (`Ric = 0`) everywhere on
`WeylCylindricalSpace`. -/
theorem ricciTensor_pulseWaveMetric_eq_zero {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (x : WeylCylindricalSpace) :
    (pulseWaveMetric s c k).leviCivitaConnection.ricciTensor x = 0 := by
  rw [pulseWaveMetric_def]; exact ricciTensor_monodromyWeylMetric_eq_zero _ _ _ x

/-- Every `pulseWaveMetric s c k` has vanishing scalar curvature (`R = 0`) everywhere on
`WeylCylindricalSpace`. -/
theorem scalarCurvature_pulseWaveMetric_eq_zero {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (x : WeylCylindricalSpace) :
    (pulseWaveMetric s c k).scalarCurvature (pulseWaveMetric s c k).leviCivitaConnection x = 0 := by
  rw [pulseWaveMetric_def]; exact scalarCurvature_monodromyWeylMetric_eq_zero _ _ _ x

/-- `∂_φ` is a Killing vector field of `pulseWaveMetric s c k`. -/
theorem isKillingField_pulseWaveMetric_weylDphi {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    (pulseWaveMetric s c k).IsKillingField
      (pulseWaveMetric s c k).leviCivitaConnection weylDphi := by
  rw [pulseWaveMetric_def]; exact isKillingField_monodromyWeylMetric_weylDphi _ _ _

/-- `∂_z` is a Killing vector field of `pulseWaveMetric s c k`. -/
theorem isKillingField_pulseWaveMetric_weylDz {ι : Type*} (s : Finset ι) (c k : ι → ℝ) :
    (pulseWaveMetric s c k).IsKillingField
      (pulseWaveMetric s c k).leviCivitaConnection weylDz := by
  rw [pulseWaveMetric_def]; exact isKillingField_monodromyWeylMetric_weylDz _ _ _

/-- Round-trip extraction: `diagonalMonodromy (pulseWaveMetric s c k)` recovers
`pulseWaveMonodromy s c k` identically on `ℂ`. -/
@[simp] theorem diagonalMonodromy_pulseWaveMetric {ι : Type*} (s : Finset ι) (c k : ι → ℝ)
    (τ : ℂ) :
    diagonalMonodromy (pulseWaveMetric s c k) τ = pulseWaveMonodromy s c k τ := by
  rw [pulseWaveMetric_def, diagonalMonodromy_monodromyWeylMetric]

/-- Round-trip monodromy matrix: `weylMonodromyMatrix (pulseWaveMetric s c k) τ =
diagSL2C (pulseWaveMonodromy s c k τ)`. -/
theorem weylMonodromyMatrix_pulseWaveMetric {ι : Type*} (s : Finset ι) (c k : ι → ℝ) (τ : ℂ) :
    weylMonodromyMatrix (pulseWaveMetric s c k) τ = diagSL2C (pulseWaveMonodromy s c k τ) := by
  rw [weylMonodromyMatrix_def, diagonalMonodromy_pulseWaveMetric]

end Papers.arxiv_2106_13252

end
