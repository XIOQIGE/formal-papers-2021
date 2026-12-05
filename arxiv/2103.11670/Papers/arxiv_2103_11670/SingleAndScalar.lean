module
/- Source paper attribution (adapted work):
   Authors: Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Title: "Absolute stability and absolute hyperbolicity in systems with discrete time-delays".
   Source: arXiv:2103.11670 (arXiv:2103.11670v1), https://arxiv.org/abs/2103.11670
   (published in Journal of Differential Equations, https://doi.org/10.1016/j.jde.2022.02.026).
   Copyright (c) 2021-2022 Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code (including Section 5 Disclaimer of Warranties, provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
   paper; the original authors do not endorse this adaptation (no endorsement implied). -/

public import Papers.arxiv_2103_11670.Defs

import Papers.arxiv_2103_11670.GeneralCriteria
import Papers.arxiv_2103_11670.PhasePerturbation
import Papers.arxiv_2103_11670.Resonance

/-!
# Single-Delay Criteria, Extended Singular Map, and Scalar DDEs

This module formalizes the single-delay spectral-radius, asymptotic continuous spectrum, and
extended singular map criteria for absolute stability, together with multi-delay and single-delay
scalar DDE criteria, asymptotic decay curves, and numerical benchmarks from Serhiy Yanchuk, Matthias
Wolfrum, Tiago Pereira, and Dmitry Turaev, *Absolute stability and absolute hyperbolicity in
systems with discrete time-delays* (`arXiv:2103.11670v1`):

1. **Single-delay spectral-radius and asymptotic spectrum criteria** (`ODE`): characterizations of
   `ODE.IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁)` via `Matrix.IsHurwitz A₀`, `IsUnit (A₀ + A₁)`,
   and either $\rho((i\omega I - A_0)^{-1} A_1) < 1$ for $\omega \neq 0$
   (`ODE.isAbsolutelyStable_singleDelay_iff_spectralRadius`) or `z.re < 0` on nonzero elements of
   `ODE.asymptoticContinuousSpectrum A₀ A₁ τ`
   (`ODE.isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum`), together with
   real-matrix equivalences on `_root_.ODE.IsDelayIndepStable A₀ A₁`
   (`ODE.isDelayIndepStable_iff_spectralRadius`,
   `ODE.isDelayIndepStable_iff_asymptoticContinuousSpectrum`,
   `ODE.isDelayIndepStable_iff_exists_gt`).
2. **Extended singular map criteria** (`ODE`): closed-unit-disk multiplier dichotomy
   (`ODE.norm_le_one_and_ne_one_iff_lt_one_or_angle`) and equivalence of single-delay absolute
   stability with `Matrix.IsHurwitz A₀`, discrete exponential stability of
   `ODE.extendedSingularMatrix A₀ A₁ ω φ` for $\omega \neq 0$, and multipliers $\mu$ of
   `ODE.extendedSingularMatrix A₀ A₁ 0 0` satisfying `‖μ‖ ≤ 1 ∧ μ ≠ 1`
   (`ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix`,
   `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix_zero_angle`, and the real-matrix
   criterion `ODE.isDelayIndepStable_iff_extendedSingularMatrix`).
3. **Scalar DDEs with multiple delays** (`ODE`): real-part phase bound
   (`ODE.re_scalar_feedback_le`), phase attainment (`ODE.exists_angle_scalar_feedback_eq`),
   supremum identity (`ODE.sSup_re_scalar_feedback`), absolute stability
   (`ODE.isScalarAbsolutelyStable_iff_re_add_sum_norm`), and absolute hyperbolicity
   (`ODE.isScalarAbsolutelyHyperbolic_iff`).
4. **Scalar DDEs with one delay and asymptotic decay curve** (`ODE`): single-delay scalar criterion
   (`ODE.isScalarAbsolutelyStable_singleDelay_iff`), asymptotic decay curve
   `ODE.scalarAsymptoticDecay`, `1 × 1` asymptotic continuous spectrum
   (`ODE.asymptoticContinuousSpectrum_scalarMatrix`), unique global maximum at $\omega = \Im(a_0)$
   (`ODE.scalarAsymptoticDecay_im_eq`, `ODE.scalarAsymptoticDecay_lt_at_im`,
   `ODE.sSup_range_scalarAsymptoticDecay`), imaginary-axis crossing frequency characterization
   (`ODE.scalarAsymptoticDecay_eq_zero_iff`), and origin-touching witness
   (`ODE.scalar_boundary_touching_example`).
5. **Non-commuting `Fin 2` single-delay witnesses & numerical benchmarks** (`ODE`):
   `ODE.exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable`,
   `ODE.exists_fin_two_noncommuting_isDelayIndepStable`, and single-delay / two-delay stability and
   instability witnesses (`ODE.isScalarAbsolutelyStable_fig4_stable`,
   `ODE.not_isScalarAbsolutelyStable_fig4_unstable`, `ODE.isScalarAbsolutelyStable_fig5_stable`,
   `ODE.not_isScalarAbsolutelyStable_fig5_unstable`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_11670`:

* `ODE.isAbsolutelyStable_singleDelay_iff_spectralRadius`,
  `ODE.isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum`,
  `ODE.isDelayIndepStable_iff_spectralRadius`,
  `ODE.isDelayIndepStable_iff_asymptoticContinuousSpectrum`.
* `ODE.norm_le_one_and_ne_one_iff_lt_one_or_angle`,
  `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix`,
  `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix_zero_angle`,
  `ODE.isDelayIndepStable_iff_extendedSingularMatrix`,
  `ODE.isDelayIndepStable_iff_exists_gt`.
* `ODE.re_scalar_feedback_le`, `ODE.exists_angle_scalar_feedback_eq`,
  `ODE.sSup_re_scalar_feedback`, `ODE.isScalarAbsolutelyStable_iff_re_add_sum_norm`,
  `ODE.isScalarAbsolutelyHyperbolic_iff`.
* `ODE.isScalarAbsolutelyStable_singleDelay_iff`, `ODE.scalarAsymptoticDecay`,
  `ODE.scalarAsymptoticDecay_def`, `ODE.scalarAsymptoticDecay_apply`,
  `ODE.asymptoticContinuousSpectrum_scalarMatrix`, `ODE.scalarAsymptoticDecay_im_eq`,
  `ODE.scalarAsymptoticDecay_lt_at_im`, `ODE.sSup_range_scalarAsymptoticDecay`,
  `ODE.scalarAsymptoticDecay_eq_zero_iff`, `ODE.scalar_boundary_touching_example`.
* `ODE.exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable`,
  `ODE.exists_fin_two_noncommuting_isDelayIndepStable`,
  `ODE.isScalarAbsolutelyStable_fig4_stable`, `ODE.not_isScalarAbsolutelyStable_fig4_unstable`,
  `ODE.isScalarAbsolutelyStable_fig5_stable`, `ODE.not_isScalarAbsolutelyStable_fig5_unstable`.

## Source correspondence

- Source file: `as-v15.tex` (`arXiv:2103.11670v1`).
- Section 2 single-delay large-delay corollary `` (`as-v15.tex`,
  lines 263–268): `ODE.isDelayIndepStable_iff_exists_gt`.
- Section 2 extended singular map criterion `` (`as-v15.tex`, lines 306–318
  and 557): `ODE.norm_le_one_and_ne_one_iff_lt_one_or_angle`,
  `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix`,
  `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix_zero_angle`,
  `ODE.isDelayIndepStable_iff_extendedSingularMatrix`.
- Section 3 scalar DDEs ``–`` and ``
  (`as-v15.tex`, lines 330–374): `ODE.re_scalar_feedback_le`,
  `ODE.exists_angle_scalar_feedback_eq`, `ODE.sSup_re_scalar_feedback`,
  `ODE.isScalarAbsolutelyStable_iff_re_add_sum_norm`, `ODE.isScalarAbsolutelyHyperbolic_iff`.
- Section 4.2 single-delay spectral radius criterion `` (`as-v15.tex`,
  lines 542–555): `ODE.isAbsolutelyStable_singleDelay_iff_spectralRadius`,
  `ODE.isDelayIndepStable_iff_spectralRadius`.
- Section 4.3 asymptotic continuous spectrum criterion (`as-v15.tex`, lines 597–619):
  `ODE.isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum`,
  `ODE.isDelayIndepStable_iff_asymptoticContinuousSpectrum`.
- Section 4.4 one-delay scalar DDEs ``–``,
  ``, ``, imaginary-axis crossing frequency formula
  (`as-v15.tex:664`, where `a₁, a₂` — and `a₀ + a₂ ≠ 0` at line 658 — are written by a 1-index
  typographical shift for the single-delay coefficients `a₀, a₁` of `` at
  `as-v15.tex:624`), and boundary-touching remark (`as-v15.tex`, lines 620–668):
  `ODE.isScalarAbsolutelyStable_singleDelay_iff`, `ODE.scalarAsymptoticDecay`,
  `ODE.asymptoticContinuousSpectrum_scalarMatrix`, `ODE.scalarAsymptoticDecay_im_eq`,
  `ODE.scalarAsymptoticDecay_lt_at_im`, `ODE.sSup_range_scalarAsymptoticDecay`,
  `ODE.scalarAsymptoticDecay_eq_zero_iff`, `ODE.scalar_boundary_touching_example`.
- Non-commuting `Fin 2` single-delay witnesses & Figures 4.1 and 5.1 parameter examples
  (`as-v15.tex`, lines 670–679 and 1016–1025):
  `ODE.exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable`,
  `ODE.exists_fin_two_noncommuting_isDelayIndepStable`,
  `ODE.isScalarAbsolutelyStable_fig4_stable`, `ODE.not_isScalarAbsolutelyStable_fig4_unstable`,
  `ODE.isScalarAbsolutelyStable_fig5_stable`, `ODE.not_isScalarAbsolutelyStable_fig5_unstable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_11670

open Set
open scoped _root_.Matrix

namespace ODE

/-! ### Single-Delay Spectral Radius, Asymptotic Spectrum, and Extended Singular Map Criteria -/

private lemma feedbackMatrix_fin_one_zero {ι : Type*} (A₀ A₁ : Matrix ι ι ℂ) :
    feedbackMatrix A₀ (fun _ : Fin 1 ↦ A₁) 0 = A₀ + A₁ := by
  rw [feedbackMatrix_zero, Fin.sum_univ_one]

private lemma isDiscreteExpStable_angle_smul_iff {ι : Type*} [Fintype ι]
    (φ : Real.Angle) (M : Matrix ι ι ℂ) :
    Matrix.IsDiscreteExpStable ((φ.toCircle : ℂ) • M) ↔ Matrix.IsDiscreteExpStable M := by
  classical
  rw [Matrix.isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one,
    Matrix.isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one]
  have hmem_iff : ∀ μ : ℂ, μ ∈ spectrum ℂ ((φ.toCircle : ℂ) • M) ↔
      (((-φ).toCircle : ℂ) * μ) ∈ spectrum ℂ M := by
    intro μ
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.mem_spectrum_complex_iff_det_eq_zero]
    have hmul : μ • (1 : Matrix ι ι ℂ) - (φ.toCircle : ℂ) • M =
        (φ.toCircle : ℂ) • ((((-φ).toCircle : ℂ) * μ) • (1 : Matrix ι ι ℂ) - M) := by
      have hinv : (φ.toCircle : ℂ) * ((-φ).toCircle : ℂ) = 1 := by
        rw [Real.Angle.toCircle_neg, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(μ * (1 : Matrix ι ι ℂ) i j) * hinv
    rw [hmul, Matrix.det_smul, mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ (Circle.coe_ne_zero _))
  constructor
  · intro h ν hν
    have hmem : ((φ.toCircle : ℂ) * ν) ∈ spectrum ℂ ((φ.toCircle : ℂ) • M) := by
      rw [hmem_iff, ← mul_assoc, Real.Angle.toCircle_neg, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
      exact hν
    simpa [norm_mul, Circle.norm_coe] using h _ hmem
  · intro h μ hμ
    simpa [norm_mul, Circle.norm_coe] using h _ ((hmem_iff μ).1 hμ)

section SingleDelayCriteria

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Single-delay spectral-radius criterion for absolute stability.** A single-delay linear system
`(A₀, fun _ : Fin 1 ↦ A₁)` is absolutely stable if and only if `A₀` is Hurwitz, `A₀ + A₁` is
nonsingular (`IsUnit`), and `spectralRadius ℂ (((Complex.I * ω) • 1 - A₀)⁻¹ * A₁) < 1` for every
nonzero real frequency `ω ≠ 0`. -/
theorem isAbsolutelyStable_singleDelay_iff_spectralRadius (A₀ A₁ : Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁) ↔
      Matrix.IsHurwitz A₀ ∧ IsUnit (A₀ + A₁) ∧
        ∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1 := by
  rw [isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance, feedbackMatrix_fin_one_zero]
  refine and_congr_right fun hA₀ ↦ and_congr_right fun _ ↦ ?_
  have h1 : (∀ (Φ : Fin 1 → Real.Angle) (ω : ℝ),
      ω ≠ 0 → Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ (fun _ : Fin 1 ↦ A₁) Φ)) ↔
      ∀ Φ : Fin 1 → Real.Angle,
        Matrix.IsAlmostHurwitz (feedbackMatrix A₀ (fun _ : Fin 1 ↦ A₁) Φ) :=
    (forall_isAlmostHurwitz_feedbackMatrix_iff hA₀ (fun _ : Fin 1 ↦ A₁)).symm
  have h2 : (∀ Φ : Fin 1 → Real.Angle,
      Matrix.IsAlmostHurwitz (feedbackMatrix A₀ (fun _ : Fin 1 ↦ A₁) Φ)) ↔
      ∀ φ : Real.Angle, Matrix.IsAlmostHurwitz (A₀ + (φ.toCircle : ℂ) • A₁) := by
    constructor
    · intro h φ
      simpa only [feedbackMatrix_fin_one] using h (fun _ ↦ φ)
    · intro h Φ
      rw [feedbackMatrix_fin_one]
      exact h (Φ 0)
  exact h1.trans
    (h2.trans (forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff hA₀ A₁).symm)

/-- **Asymptotic continuous spectrum criterion for single-delay absolute stability.** For any
delay scale `τ > 0`, a single-delay linear system `(A₀, fun _ : Fin 1 ↦ A₁)` is absolutely stable
if and only if `A₀` is Hurwitz, `A₀ + A₁` is nonsingular (`IsUnit`), and every nonzero point `z`
of `ODE.asymptoticContinuousSpectrum A₀ A₁ τ` has strictly negative real part (`z.re < 0`). -/
theorem isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum
    (A₀ A₁ : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 < τ) :
    IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁) ↔
      Matrix.IsHurwitz A₀ ∧ IsUnit (A₀ + A₁) ∧
        ∀ z ∈ asymptoticContinuousSpectrum A₀ A₁ τ, z ≠ 0 → z.re < 0 := by
  rw [isAbsolutelyStable_singleDelay_iff_spectralRadius]
  exact and_congr_right fun hA₀ ↦ and_congr_right fun _ ↦
    forall_mem_asymptoticContinuousSpectrum_re_neg_iff hA₀ A₁ hτ


private lemma one_mem_spectrum_neg_inv_mul_iff {A₀ : Matrix ι ι ℂ} (hA₀ : Matrix.IsHurwitz A₀)
    (A₁ : Matrix ι ι ℂ) :
    (1 : ℂ) ∈ spectrum ℂ ((-A₀)⁻¹ * A₁) ↔ ¬ IsUnit (A₀ + A₁) := by
  have hdet_unit : IsUnit (-A₀).det :=
    (Matrix.isUnit_iff_isUnit_det (-A₀)).1 (Matrix.IsHurwitz.isUnit hA₀).neg
  have hdet_ne : (-A₀).det ≠ 0 := isUnit_iff_ne_zero.1 hdet_unit
  have hmul : (-A₀) * ((1 : ℂ) • (1 : Matrix ι ι ℂ) - (-A₀)⁻¹ * A₁) = -(A₀ + A₁) := by
    rw [one_smul, mul_sub, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (-A₀) hdet_unit,
      one_mul]
    abel
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul] at hdet
  have hneg_iff : IsUnit (-(A₀ + A₁)) ↔ IsUnit (A₀ + A₁) := IsUnit.neg_iff (A₀ + A₁)
  rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, ← hneg_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero] at hdet; exact hdet.symm,
    fun h0 ↦ by rw [h0, mul_eq_zero] at hdet; exact hdet.resolve_left hdet_ne⟩

private lemma isUnit_add_iff_forall_mem_spectrum_extendedSingular {A₀ : Matrix ι ι ℂ}
    (hA₀ : Matrix.IsHurwitz A₀) {A₁ : Matrix ι ι ℂ}
    (hsr : ∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1) :
    IsUnit (A₀ + A₁) ↔
      ∀ μ ∈ spectrum ℂ (extendedSingularMatrix A₀ A₁ 0 0), ‖μ‖ ≤ 1 ∧ μ ≠ 1 := by
  have hmat : extendedSingularMatrix A₀ A₁ 0 0 = (-A₀)⁻¹ * A₁ := by
    rw [extendedSingularMatrix_zero_freq]; simp
  rw [hmat]
  refine ⟨fun hunit μ hμ ↦ ⟨norm_le_one_of_mem_spectrum_neg_inv_mul hA₀ hsr hμ, fun h1 ↦
    (one_mem_spectrum_neg_inv_mul_iff hA₀ A₁).1 (h1 ▸ hμ) hunit⟩, fun hmem ↦ by_contra fun hnu ↦
    (hmem 1 ((one_mem_spectrum_neg_inv_mul_iff hA₀ A₁).2 hnu)).2 rfl⟩

/-- **Extended singular map criterion for single-delay absolute stability (arbitrary angle).** A
single-delay linear system `(A₀, fun _ : Fin 1 ↦ A₁)` is absolutely stable if and only if:
1. `A₀` is Hurwitz;
2. for every nonzero real frequency `ω ≠ 0` and phase `φ : Real.Angle`, the extended singular map
   matrix `ODE.extendedSingularMatrix A₀ A₁ ω φ` is exponentially asymptotically stable in discrete
   time; and
3. every multiplier `μ ∈ spectrum ℂ (ODE.extendedSingularMatrix A₀ A₁ 0 0)` satisfies `‖μ‖ ≤ 1`
   and `μ ≠ 1` (either strictly contractive `‖μ‖ < 1` or neutral `μ = e^{iφ}` with nonzero phase
   `φ ≠ 0`).

Here at zero frequency `ω = 0` (`φ = ω / ε = 0`), `extendedSingularMatrix A₀ A₁ 0 0 = (-A₀)⁻¹ * A₁`
is the classical singular map $x(T) = -A_0^{-1} A_1 x(T - 1)$, whereas `φ` in the neutral
multiplier $\mu = e^{i\varphi}$ denotes the multiplier's own nonzero phase. -/
theorem isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix (A₀ A₁ : Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁) ↔
      Matrix.IsHurwitz A₀ ∧
        (∀ (ω : ℝ) (φ : Real.Angle), ω ≠ 0 →
          Matrix.IsDiscreteExpStable (extendedSingularMatrix A₀ A₁ ω φ)) ∧
        (∀ μ ∈ spectrum ℂ (extendedSingularMatrix A₀ A₁ 0 0), ‖μ‖ ≤ 1 ∧ μ ≠ 1) := by
  rw [isAbsolutelyStable_singleDelay_iff_spectralRadius]
  refine and_congr_right fun hA₀ ↦ ?_
  have hfreq : (∀ ω : ℝ, ω ≠ 0 → spectralRadius ℂ (((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁) < 1) ↔
      (∀ (ω : ℝ) (φ : Real.Angle), ω ≠ 0 →
        Matrix.IsDiscreteExpStable (extendedSingularMatrix A₀ A₁ ω φ)) := by
    refine ⟨fun hsr ω φ hω ↦ ?_, fun hdes ω hω ↦ ?_⟩
    · rw [extendedSingularMatrix_eq_smul_zero_angle, isDiscreteExpStable_angle_smul_iff,
        extendedSingularMatrix_zero_angle, Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one]
      exact hsr ω hω
    · have h0 := hdes ω 0 hω
      rwa [extendedSingularMatrix_zero_angle, Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one]
        at h0
  exact ⟨fun ⟨hunit, hsr⟩ ↦
      ⟨hfreq.1 hsr, (isUnit_add_iff_forall_mem_spectrum_extendedSingular hA₀ hsr).1 hunit⟩,
    fun ⟨hdes, hspec⟩ ↦
      ⟨(isUnit_add_iff_forall_mem_spectrum_extendedSingular hA₀ (hfreq.2 hdes)).2 hspec,
        hfreq.2 hdes⟩⟩

/-- **Extended singular map criterion for single-delay absolute stability (zero angle).** Equivalent
formulation of `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix` checking discrete
exponential stability of `ODE.extendedSingularMatrix A₀ A₁ ω 0` for all `ω ≠ 0`. -/
theorem isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix_zero_angle
    (A₀ A₁ : Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ (fun _ : Fin 1 ↦ A₁) ↔
      Matrix.IsHurwitz A₀ ∧
        (∀ ω : ℝ, ω ≠ 0 → Matrix.IsDiscreteExpStable (extendedSingularMatrix A₀ A₁ ω 0)) ∧
        (∀ μ ∈ spectrum ℂ (extendedSingularMatrix A₀ A₁ 0 0), ‖μ‖ ≤ 1 ∧ μ ≠ 1) := by
  rw [isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ω hω ↦ h ω 0 hω, fun h ω φ hω ↦ ?_⟩
  rw [extendedSingularMatrix_eq_smul_zero_angle, isDiscreteExpStable_angle_smul_iff]
  exact h ω hω

private lemma isUnit_map_ofReal_iff (M : Matrix ι ι ℝ) :
    IsUnit (M.map (algebraMap ℝ ℂ)) ↔ IsUnit M := by
  have hdet : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det :=
    (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, hdet, map_ne_zero]

private lemma isUnit_map_ofReal_add_iff (A₀ A₁ : Matrix ι ι ℝ) :
    IsUnit (A₀.map (algebraMap ℝ ℂ) + A₁.map (algebraMap ℝ ℂ)) ↔ IsUnit (A₀ + A₁) := by
  have hadd : (A₀ + A₁).map (algebraMap ℝ ℂ) =
      A₀.map (algebraMap ℝ ℂ) + A₁.map (algebraMap ℝ ℂ) :=
    Matrix.map_add (algebraMap ℝ ℂ) (map_add (algebraMap ℝ ℂ)) A₀ A₁
  rw [← hadd]
  exact isUnit_map_ofReal_iff (A₀ + A₁)

/-- **Single-delay spectral-radius criterion for real delay-independent stability.** A real
single-delay linear system `x'(t) = A₀ x(t) + A₁ x(t - τ)` is delay-independent stable
(`_root_.ODE.IsDelayIndepStable A₀ A₁`) if and only if `A₀` is Hurwitz stable, `A₀ + A₁` is
nonsingular (`IsUnit`), and the complexified resolvent product has spectral radius strictly
below `1` for every nonzero real frequency `ω ≠ 0`. -/
theorem isDelayIndepStable_iff_spectralRadius (A₀ A₁ : Matrix ι ι ℝ) :
    _root_.ODE.IsDelayIndepStable A₀ A₁ ↔
      _root_.Matrix.IsHurwitzStable A₀ ∧ IsUnit (A₀ + A₁) ∧
        ∀ ω : ℝ, ω ≠ 0 →
          spectralRadius ℂ
            (((Complex.I * (ω : ℂ)) • 1 - A₀.map (algebraMap ℝ ℂ))⁻¹ *
              A₁.map (algebraMap ℝ ℂ)) < 1 := by
  rw [← isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable,
    isAbsolutelyStable_singleDelay_iff_spectralRadius, Matrix.isHurwitz_map_ofReal_iff,
    isUnit_map_ofReal_add_iff]

/-- **Asymptotic continuous spectrum criterion for real delay-independent stability.** For any
delay scale `τ > 0`, a real single-delay linear system `(A₀, A₁)` is delay-independent stable
(`_root_.ODE.IsDelayIndepStable A₀ A₁`) if and only if `A₀` is Hurwitz stable, `A₀ + A₁` is
nonsingular (`IsUnit`), and every nonzero point `z` of the complexified asymptotic continuous
spectrum has strictly negative real part (`z.re < 0`). -/
theorem isDelayIndepStable_iff_asymptoticContinuousSpectrum
    (A₀ A₁ : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 < τ) :
    _root_.ODE.IsDelayIndepStable A₀ A₁ ↔
      _root_.Matrix.IsHurwitzStable A₀ ∧ IsUnit (A₀ + A₁) ∧
        ∀ z ∈ asymptoticContinuousSpectrum
          (A₀.map (algebraMap ℝ ℂ)) (A₁.map (algebraMap ℝ ℂ)) τ, z ≠ 0 → z.re < 0 := by
  rw [← isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable,
    isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum _ _ hτ,
    Matrix.isHurwitz_map_ofReal_iff, isUnit_map_ofReal_add_iff]

/-- **Extended singular map criterion for real delay-independent stability.** A real single-delay
linear system `(A₀, A₁)` is delay-independent stable (`_root_.ODE.IsDelayIndepStable A₀ A₁`) if
and only if `A₀` is Hurwitz stable, the complexified extended singular matrix is discrete
exponentially stable for every `ω ≠ 0` and `φ : Real.Angle`, and every multiplier
`μ ∈ spectrum ℂ (extendedSingularMatrix (A₀.map (algebraMap ℝ ℂ)) (A₁.map (algebraMap ℝ ℂ)) 0 0)`
satisfies `‖μ‖ ≤ 1 ∧ μ ≠ 1`. -/
theorem isDelayIndepStable_iff_extendedSingularMatrix (A₀ A₁ : Matrix ι ι ℝ) :
    _root_.ODE.IsDelayIndepStable A₀ A₁ ↔
      _root_.Matrix.IsHurwitzStable A₀ ∧
        (∀ (ω : ℝ) (φ : Real.Angle), ω ≠ 0 →
          Matrix.IsDiscreteExpStable
            (extendedSingularMatrix (A₀.map (algebraMap ℝ ℂ)) (A₁.map (algebraMap ℝ ℂ)) ω φ)) ∧
        (∀ μ ∈ spectrum ℂ
          (extendedSingularMatrix (A₀.map (algebraMap ℝ ℂ)) (A₁.map (algebraMap ℝ ℂ)) 0 0),
          ‖μ‖ ≤ 1 ∧ μ ≠ 1) := by
  rw [← isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable,
    isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix,
    Matrix.isHurwitz_map_ofReal_iff]

/-- **Large-delay threshold equivalence for real delay-independent stability.** A real single-delay
linear system `(A₀, A₁)` is delay-independent stable (`_root_.ODE.IsDelayIndepStable A₀ A₁`) if
and only if there exists `τ_L : ℝ` such that `(A₀, A₁)` is asymptotically stable
(`_root_.ODE.IsDelayAsympStable A₀ A₁ τ`) for all delays `τ > τ_L`. -/
theorem isDelayIndepStable_iff_exists_gt (A₀ A₁ : Matrix ι ι ℝ) :
    _root_.ODE.IsDelayIndepStable A₀ A₁ ↔
      ∃ τ_L : ℝ, ∀ τ : ℝ, τ_L < τ → _root_.ODE.IsDelayAsympStable A₀ A₁ τ := by
  rw [← isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable,
    isAbsolutelyStable_singleDelay_iff_exists_gt]
  simp only [_root_.ODE.isDelayAsympStable_iff,
    delayCharQuasipoly_map_ofReal_singleDelay_eq_zero_iff]

end SingleDelayCriteria

/-! ### Multiplier Dichotomy on the Closed Unit Disk -/

section MultiplierDichotomy

/-- **Unit-disk multiplier dichotomy.** A complex multiplier `μ` satisfies `‖μ‖ ≤ 1 ∧ μ ≠ 1` if and
only if either it is strictly contractive (`‖μ‖ < 1`) or it lies on the unit circle with a nonzero
phase (`∃ φ : Real.Angle, φ ≠ 0 ∧ μ = (φ.toCircle : ℂ)`). -/
theorem norm_le_one_and_ne_one_iff_lt_one_or_angle {μ : ℂ} :
    (‖μ‖ ≤ 1 ∧ μ ≠ 1) ↔
      (‖μ‖ < 1 ∨ ∃ φ : Real.Angle, φ ≠ 0 ∧ μ = (φ.toCircle : ℂ)) := by
  constructor
  · rintro ⟨hle, hne⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · have hμ : (((Complex.arg μ : Real.Angle).toCircle : ℂ)) = μ := by
        simpa [heq, Real.Angle.toCircle_coe, Circle.coe_exp] using
          Complex.norm_mul_exp_arg_mul_I μ
      refine Or.inr ⟨(Complex.arg μ : Real.Angle), fun h0 ↦ hne ?_, hμ.symm⟩
      simpa [h0] using hμ.symm
  · rintro (hlt | ⟨φ, hφ, rfl⟩)
    · exact ⟨hlt.le, fun h1 ↦ by subst h1; norm_num at hlt⟩
    · refine ⟨by rw [Circle.norm_coe], fun h1 ↦ hφ ?_⟩
      have harg := congrArg (fun z : ℂ ↦ (Complex.arg z : Real.Angle)) h1
      simpa only [Real.Angle.arg_toCircle, Complex.arg_one, Real.Angle.coe_zero] using harg

end MultiplierDichotomy

/-! ### Scalar DDEs with Multiple Delays -/

section ScalarMultiDelay

/-- **Upper bound on the real part of the scalar torus feedback function.** For any coefficients
`a₀ : ℂ`, `a : Fin m → ℂ` and phase vector `Φ : Fin m → Real.Angle`, the real part of
$a_0 + \sum_{k=1}^m a_k e^{i\varphi_k}$ is bounded above by $\Re(a_0) + \sum_{k=1}^m |a_k|$. -/
theorem re_scalar_feedback_le {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) (Φ : Fin m → Real.Angle) :
    (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re ≤ a₀.re + ∑ k : Fin m, ‖a k‖ := by
  rw [Complex.add_re, Complex.re_sum]
  refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) a₀.re
  calc
    (a k * ((Φ k).toCircle : ℂ)).re ≤ ‖a k * ((Φ k).toCircle : ℂ)‖ := Complex.re_le_norm _
    _ = ‖a k‖ := by rw [norm_mul, Circle.norm_coe, mul_one]

/-- **Attainment of the scalar feedback real-part maximum.** Taking $\varphi_k = -\arg(a_k)$
makes every term $a_k e^{i\varphi_k}$ equal $|a_k|$, so $a_0 + \sum_{k=1}^m a_k e^{i\varphi_k} =
(\Re(a_0) + \sum_{k=1}^m |a_k|) + i\,\Im(a_0)$. -/
theorem exists_angle_scalar_feedback_eq {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) :
    ∃ Φ : Fin m → Real.Angle,
      a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ) =
        ((a₀.re + ∑ k : Fin m, ‖a k‖ : ℝ) : ℂ) + Complex.I * (a₀.im : ℂ) := by
  refine ⟨fun k ↦ -(Complex.arg (a k) : Real.Angle), ?_⟩
  have hterm : ∀ k : Fin m,
      a k * (((-(Complex.arg (a k) : Real.Angle)).toCircle : ℂ)) = (‖a k‖ : ℂ) := fun k ↦ by
    rw [← Real.Angle.coe_neg, Real.Angle.toCircle_coe, Circle.coe_exp]
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I (a k)]
    rw [mul_assoc, ← Complex.exp_add]
    have harg : (Complex.arg (a k) : ℂ) * Complex.I +
        ((-Complex.arg (a k) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [harg, Complex.exp_zero, mul_one]
  simp only [hterm, Complex.ofReal_add, Complex.ofReal_sum]
  have ha₀ : a₀ = (a₀.re : ℂ) + Complex.I * (a₀.im : ℂ) := by
    rw [mul_comm Complex.I (a₀.im : ℂ), Complex.re_add_im]
  conv_lhs => rw [ha₀]
  ring

/-- **Supremum identity for the real part of the scalar torus feedback function.** The supremum over
all phase vectors `Φ : Fin m → Real.Angle` of $\Re\bigl(a_0 + \sum_{k=1}^m a_k e^{i\varphi_k}
\bigr)$ equals $\Re(a_0) + \sum_{k=1}^m |a_k|$. -/
theorem sSup_re_scalar_feedback {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) :
    sSup (Set.range fun Φ : Fin m → Real.Angle ↦
      (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re) =
      a₀.re + ∑ k : Fin m, ‖a k‖ := by
  apply le_antisymm
  · refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨Φ, rfl⟩
    exact re_scalar_feedback_le a₀ a Φ
  · have hbdd : BddAbove (Set.range fun Φ : Fin m → Real.Angle ↦
        (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re) :=
      ⟨a₀.re + ∑ k : Fin m, ‖a k‖, by rintro _ ⟨Φ, rfl⟩; exact re_scalar_feedback_le a₀ a Φ⟩
    obtain ⟨Φ, hΦ⟩ := exists_angle_scalar_feedback_eq a₀ a
    exact le_csSup hbdd ⟨Φ, by dsimp only; rw [hΦ]; simp⟩

private lemma im_eq_zero_of_re_eq_norm {w : ℂ} (hw : w.re = ‖w‖) : w.im = 0 := by
  have hsq : w.re ^ 2 = ‖w‖ ^ 2 := by rw [hw]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  nlinarith

private lemma scalar_feedback_eq_zero_of_re_eq_zero {m : ℕ} {a₀ : ℂ} (him : a₀.im = 0)
    {a : Fin m → ℂ} (hle : a₀.re + ∑ k : Fin m, ‖a k‖ ≤ 0) {Φ : Fin m → Real.Angle}
    (hre : (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re = 0) :
    a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ) = 0 := by
  have hsum_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ‖a k‖ - (a k * ((Φ k).toCircle : ℂ)).re := fun k _ ↦ by
    have hnorm : ‖a k * ((Φ k).toCircle : ℂ)‖ = ‖a k‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one]
    exact sub_nonneg.2 ((Complex.re_le_norm _).trans_eq hnorm)
  have hre_eq : a₀.re + ∑ k : Fin m, (a k * ((Φ k).toCircle : ℂ)).re = 0 := by
    simpa [Complex.add_re, Complex.re_sum] using hre
  have hsum_le : ∑ k : Fin m, (‖a k‖ - (a k * ((Φ k).toCircle : ℂ)).re) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hsum_zero : ∑ k : Fin m, (‖a k‖ - (a k * ((Φ k).toCircle : ℂ)).re) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hsum_nonneg)
  have hterm_re := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).1 hsum_zero
  have him_zero : (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).im = 0 := by
    rw [Complex.add_im, him, zero_add, Complex.im_sum]
    refine Finset.sum_eq_zero fun k hk ↦ im_eq_zero_of_re_eq_norm ?_
    have hdiff := hterm_re k hk
    rw [norm_mul, Circle.norm_coe, mul_one]
    linarith
  exact Complex.ext hre him_zero

/-- **Absolute stability criterion for scalar linear DDEs with multiple delays.** A scalar DDE
$\dot{x}(t) = a_0 x(t) + \sum_{k=1}^m a_k x(t - \tau_k)$ is absolutely stable if and only if:
- when $\Im(a_0) \neq 0$, $\Re(a_0) + \sum_{k=1}^m |a_k| < 0$; and
- when $\Im(a_0) = 0$, $\Re(a_0) + \sum_{k=1}^m |a_k| \le 0$ and $a_0 + \sum_{k=1}^m a_k \neq 0$.
-/
theorem isScalarAbsolutelyStable_iff_re_add_sum_norm {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) :
    IsScalarAbsolutelyStable a₀ a ↔
      (a₀.im ≠ 0 → a₀.re + ∑ k : Fin m, ‖a k‖ < 0) ∧
        (a₀.im = 0 → a₀.re + ∑ k : Fin m, ‖a k‖ ≤ 0 ∧ a₀ + ∑ k : Fin m, a k ≠ 0) := by
  rw [isScalarAbsolutelyStable_iff, isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz]
  simp only [feedbackMatrix_scalarMatrix, isUnit_scalarMatrix_iff,
    isAlmostHurwitz_scalarMatrix_iff, Pi.zero_apply, Real.Angle.toCircle_zero, Circle.coe_one,
    one_mul]
  have hcomm : ∀ Φ : Fin m → Real.Angle,
      a₀ + ∑ k : Fin m, ((Φ k).toCircle : ℂ) * a k =
        a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ) := fun Φ ↦
    congrArg (a₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp_rw [hcomm]
  constructor
  · rintro ⟨hunit, hAH⟩
    obtain ⟨Φ_max, hΦ_max⟩ := exists_angle_scalar_feedback_eq a₀ a
    have hre_max : (a₀ + ∑ k : Fin m, a k * ((Φ_max k).toCircle : ℂ)).re =
        a₀.re + ∑ k : Fin m, ‖a k‖ := by rw [hΦ_max]; simp
    have him_max : (a₀ + ∑ k : Fin m, a k * ((Φ_max k).toCircle : ℂ)).im = a₀.im := by
      rw [hΦ_max]; simp
    refine ⟨fun him ↦ ?_, fun him ↦ ⟨?_, hunit⟩⟩
    · have hne : a₀ + ∑ k : Fin m, a k * ((Φ_max k).toCircle : ℂ) ≠ 0 := fun h0 ↦
        him (by simpa [h0] using him_max.symm)
      simpa only [hre_max] using hAH Φ_max hne
    · by_contra! hpos
      have hne : a₀ + ∑ k : Fin m, a k * ((Φ_max k).toCircle : ℂ) ≠ 0 := fun h0 ↦ by
        have hre0 : (a₀ + ∑ k : Fin m, a k * ((Φ_max k).toCircle : ℂ)).re = 0 := by simp [h0]
        linarith
      linarith [hAH Φ_max hne]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun Φ hz_ne ↦ ?_⟩
    · by_cases him : a₀.im = 0
      · exact (h2 him).2
      · have hle : (a₀ + ∑ k : Fin m, a k).re ≤ a₀.re + ∑ k : Fin m, ‖a k‖ := by
          simpa using re_scalar_feedback_le a₀ a 0
        intro h0
        have hre0 : (a₀ + ∑ k : Fin m, a k).re = 0 := by simp [h0]
        linarith [h1 him]
    · have hle := re_scalar_feedback_le a₀ a Φ
      by_cases him : a₀.im = 0
      · have hz_le : (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re ≤ 0 := hle.trans (h2 him).1
        exact lt_of_le_of_ne hz_le fun hre0 ↦
          hz_ne (scalar_feedback_eq_zero_of_re_eq_zero him (h2 him).1 hre0)
      · exact hle.trans_lt (h1 him)

/-- **Absolute hyperbolicity criterion for scalar linear DDEs with multiple delays.** The
`1 × 1` scalar system associated with `(a₀, a)` is absolutely hyperbolic if and only if
$a_0 + \sum_{k=1}^m a_k \neq 0$ and for every phase vector `Φ : Fin m → Real.Angle`, whenever
$\Re(a_0 + \sum_{k=1}^m a_k e^{i\varphi_k}) = 0$, the entire sum $a_0 + \sum_{k=1}^m a_k
e^{i\varphi_k}$ vanishes. -/
theorem isScalarAbsolutelyHyperbolic_iff {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) :
    IsAbsolutelyHyperbolic (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) ↔
      a₀ + ∑ k : Fin m, a k ≠ 0 ∧
        ∀ Φ : Fin m → Real.Angle,
          (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re = 0 →
            a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ) = 0 := by
  rw [isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance]
  simp only [feedbackMatrix_scalarMatrix, isUnit_scalarMatrix_iff, spectrum_scalarMatrix,
    Set.mem_singleton_iff, Pi.zero_apply, Real.Angle.toCircle_zero, Circle.coe_one, one_mul]
  refine and_congr_right fun _ ↦ ?_
  have hcomm : ∀ Φ : Fin m → Real.Angle,
      a₀ + ∑ k : Fin m, ((Φ k).toCircle : ℂ) * a k =
        a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ) := fun Φ ↦
    congrArg (a₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  constructor
  · intro hno Φ hre
    by_contra hz_ne
    have hω : (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).im ≠ 0 := fun him ↦
      hz_ne (Complex.ext hre him)
    refine hno Φ (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).im hω ?_
    rw [hcomm]
    exact Complex.ext (by simp [hre]) (by simp)
  · intro hzero Φ ω hω heq
    rw [hcomm] at heq
    have hre : (a₀ + ∑ k : Fin m, a k * ((Φ k).toCircle : ℂ)).re = 0 := by simp [← heq]
    rw [hzero Φ hre] at heq
    exact hω (by simpa using congrArg Complex.im heq)

end ScalarMultiDelay

/-! ### Scalar DDEs with One Delay and Asymptotic Decay Curve -/

section ScalarSingleDelay

/-- **Absolute stability criterion for scalar linear DDEs with one delay.** A scalar DDE
$\dot{x}(t) = a_0 x(t) + a_1 x(t - \tau)$ is absolutely stable if and only if $\Re(a_0) + |a_1| < 0$
when $\Im(a_0) \neq 0$, and $a_0 + |a_1| \le 0$ together with $a_0 + a_1 \neq 0$ when
$\Im(a_0) = 0$. -/
theorem isScalarAbsolutelyStable_singleDelay_iff (a₀ a₁ : ℂ) :
    IsScalarAbsolutelyStable a₀ (fun _ : Fin 1 ↦ a₁) ↔
      (a₀.im ≠ 0 → a₀.re + ‖a₁‖ < 0) ∧
        (a₀.im = 0 → a₀.re + ‖a₁‖ ≤ 0 ∧ a₀ + a₁ ≠ 0) := by
  simpa only [Fin.sum_univ_one] using
    isScalarAbsolutelyStable_iff_re_add_sum_norm a₀ (fun _ : Fin 1 ↦ a₁)

/-- The unscaled **asymptotic decay curve**
$\gamma(\omega) = -\frac{1}{2}\ln\bigl((\omega - \Im(a_0))^2 + (\Re(a_0))^2\bigr) + \ln |a_1|$
for a single-delay scalar DDE $\dot{x}(t) = a_0 x(t) + a_1 x(t - \tau)$. -/
noncomputable def scalarAsymptoticDecay (a₀ a₁ : ℂ) (ω : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) + Real.log ‖a₁‖

/-- Definitional unfolding of `ODE.scalarAsymptoticDecay`. -/
theorem scalarAsymptoticDecay_def (a₀ a₁ : ℂ) :
    scalarAsymptoticDecay a₀ a₁ =
      fun ω : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) + Real.log ‖a₁‖ := by
  rfl

/-- Evaluation of `ODE.scalarAsymptoticDecay` at frequency `ω : ℝ`. -/
@[simp, grind =]
theorem scalarAsymptoticDecay_apply (a₀ a₁ : ℂ) (ω : ℝ) :
    scalarAsymptoticDecay a₀ a₁ ω =
      -(1 / 2 : ℝ) * Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) + Real.log ‖a₁‖ := by rfl

/-- **Explicit parametrization of the scalar asymptotic continuous spectrum.** Whenever
`a₀.re < 0`, `a₁ ≠ 0`, and `τ > 0`, `ODE.asymptoticContinuousSpectrum (scalarMatrix a₀)
(scalarMatrix a₁) τ` coincides with the curve `ω ↦ (scalarAsymptoticDecay a₀ a₁ ω / τ) + i ω`. -/
theorem asymptoticContinuousSpectrum_scalarMatrix {a₀ a₁ : ℂ}
    (ha₀ : a₀.re < 0) (ha₁ : a₁ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    asymptoticContinuousSpectrum (scalarMatrix a₀) (scalarMatrix a₁) τ =
      Set.range fun ω : ℝ ↦
        (((scalarAsymptoticDecay a₀ a₁ ω / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ)) := by
  have hw_ne : ∀ ω : ℝ, Complex.I * (ω : ℂ) - a₀ ≠ 0 := fun ω h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub, Complex.zero_re] at hre
    linarith
  have hdecay_eq : ∀ ω : ℝ,
      (-Real.log ‖(Complex.I * (ω : ℂ) - a₀) / a₁‖) / τ =
        scalarAsymptoticDecay a₀ a₁ ω / τ := by
    intro ω
    rw [div_eq_div_iff hτ.ne' hτ.ne']
    congr 1
    have hnorm_pos : 0 < ‖Complex.I * (ω : ℂ) - a₀‖ := norm_pos_iff.2 (hw_ne ω)
    have hsq : ‖Complex.I * (ω : ℂ) - a₀‖ ^ 2 = (ω - a₀.im) ^ 2 + a₀.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub, Complex.sub_im,
        Complex.mul_im, one_mul]
      ring
    have hlog_sq : Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) =
        2 * Real.log ‖Complex.I * (ω : ℂ) - a₀‖ := by
      rw [← hsq, Real.log_pow]; norm_num
    rw [norm_div, Real.log_div hnorm_pos.ne' (norm_ne_zero_iff.2 ha₁), scalarAsymptoticDecay_apply,
      hlog_sq]
    ring
  ext z
  rw [mem_asymptoticContinuousSpectrum_iff, Set.mem_range]
  have hdet_iff : ∀ (ω : ℝ) (Y : ℂ),
      ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        scalarMatrix a₀ - Y • scalarMatrix a₁).det = 0 ↔
        Y = (Complex.I * (ω : ℂ) - a₀) / a₁ := by
    intro ω Y
    have hmat : (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        scalarMatrix a₀ - Y • scalarMatrix a₁ =
        scalarMatrix (Complex.I * (ω : ℂ) - a₀ - Y * a₁) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hmat, det_scalarMatrix, sub_eq_zero, eq_div_iff ha₁, eq_comm]
  constructor
  · rintro ⟨ω, Y, _, hdet, rfl⟩
    rw [(hdet_iff ω Y).1 hdet, hdecay_eq ω]
    exact ⟨ω, rfl⟩
  · rintro ⟨ω, rfl⟩
    let Y : ℂ := (Complex.I * (ω : ℂ) - a₀) / a₁
    refine ⟨ω, Y, div_ne_zero (hw_ne ω) ha₁, (hdet_iff ω Y).2 rfl, ?_⟩
    rw [hdecay_eq ω]

/-- **Peak value of the scalar asymptotic decay curve.** When `a₀.re ≠ 0` and `a₁ ≠ 0`,
evaluating `ODE.scalarAsymptoticDecay a₀ a₁` at `ω = a₀.im` yields `-Real.log (|a₀.re| / ‖a₁‖)`.
-/
theorem scalarAsymptoticDecay_im_eq {a₀ a₁ : ℂ} (hre : a₀.re ≠ 0) (ha₁ : a₁ ≠ 0) :
    scalarAsymptoticDecay a₀ a₁ a₀.im = -Real.log (|a₀.re| / ‖a₁‖) := by
  rw [scalarAsymptoticDecay_apply, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add,
    ← sq_abs a₀.re, Real.log_pow,
    Real.log_div (abs_ne_zero.2 hre) (norm_ne_zero_iff.2 ha₁)]
  push_cast
  ring

/-- **Strict unique global maximum at `ω = a₀.im`.** When `a₀.re ≠ 0` and `a₁ ≠ 0`, every
frequency `ω ≠ a₀.im` satisfies `ODE.scalarAsymptoticDecay a₀ a₁ ω < ODE.scalarAsymptoticDecay
a₀ a₁ a₀.im`. -/
theorem scalarAsymptoticDecay_lt_at_im {a₀ a₁ : ℂ} (hre : a₀.re ≠ 0) (ha₁ : a₁ ≠ 0)
    {ω : ℝ} (hω : ω ≠ a₀.im) :
    scalarAsymptoticDecay a₀ a₁ ω < scalarAsymptoticDecay a₀ a₁ a₀.im := by
  rw [scalarAsymptoticDecay_im_eq hre ha₁,
    Real.log_div (abs_ne_zero.2 hre) (norm_ne_zero_iff.2 ha₁), scalarAsymptoticDecay_apply]
  have hre_sq : 0 < a₀.re ^ 2 := sq_pos_of_ne_zero hre
  have hdiff_sq : 0 < (ω - a₀.im) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hω)
  have hlog_abs : 2 * Real.log |a₀.re| = Real.log (a₀.re ^ 2) := by
    rw [← sq_abs a₀.re, Real.log_pow]
    norm_num
  have hlog : Real.log (a₀.re ^ 2) < Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) :=
    Real.log_lt_log hre_sq (by linarith)
  linarith

/-- **Supremum of the scalar asymptotic decay curve.** When `a₀.re ≠ 0` and `a₁ ≠ 0`,
`sSup (Set.range (ODE.scalarAsymptoticDecay a₀ a₁)) = -Real.log (|a₀.re| / ‖a₁‖)`. -/
theorem sSup_range_scalarAsymptoticDecay {a₀ a₁ : ℂ} (hre : a₀.re ≠ 0) (ha₁ : a₁ ≠ 0) :
    sSup (Set.range (scalarAsymptoticDecay a₀ a₁)) = -Real.log (|a₀.re| / ‖a₁‖) := by
  have hle : ∀ ω : ℝ, scalarAsymptoticDecay a₀ a₁ ω ≤ -Real.log (|a₀.re| / ‖a₁‖) := by
    intro ω
    rw [← scalarAsymptoticDecay_im_eq hre ha₁]
    by_cases hω : ω = a₀.im
    · rw [hω]
    · exact (scalarAsymptoticDecay_lt_at_im hre ha₁ hω).le
  apply le_antisymm
  · refine csSup_le ⟨scalarAsymptoticDecay a₀ a₁ a₀.im, a₀.im, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    exact hle ω
  · have hbdd : BddAbove (Set.range (scalarAsymptoticDecay a₀ a₁)) := by
      refine ⟨-Real.log (|a₀.re| / ‖a₁‖), ?_⟩
      rintro _ ⟨ω, rfl⟩
      exact hle ω
    exact le_csSup hbdd ⟨a₀.im, scalarAsymptoticDecay_im_eq hre ha₁⟩

/-- **Imaginary-axis crossing frequencies of the scalar asymptotic decay curve.** When `a₀.re ≠ 0`,
`a₁ ≠ 0`, and `|a₀.re| ≤ ‖a₁‖`, the asymptotic decay curve `ODE.scalarAsymptoticDecay a₀ a₁`
vanishes (`scalarAsymptoticDecay a₀ a₁ ω = 0`) if and only if
`ω = a₀.im + Real.sqrt (‖a₁‖ ^ 2 - a₀.re ^ 2)` or
`ω = a₀.im - Real.sqrt (‖a₁‖ ^ 2 - a₀.re ^ 2)`.

Note: `as-v15.tex:664` (and `a₀ + a₂ ≠ 0` at line 658) writes `a₁, a₂` by a 1-index typographical
shift for the single-delay coefficients `a₀, a₁` of `` (`as-v15.tex:624`). -/
theorem scalarAsymptoticDecay_eq_zero_iff {a₀ a₁ : ℂ} (hre : a₀.re ≠ 0) (ha₁ : a₁ ≠ 0)
    (hle : |a₀.re| ≤ ‖a₁‖) (ω : ℝ) :
    scalarAsymptoticDecay a₀ a₁ ω = 0 ↔
      ω = a₀.im + Real.sqrt (‖a₁‖ ^ 2 - a₀.re ^ 2) ∨
        ω = a₀.im - Real.sqrt (‖a₁‖ ^ 2 - a₀.re ^ 2) := by
  have hsum_pos : 0 < (ω - a₀.im) ^ 2 + a₀.re ^ 2 := by positivity
  have hnorm_pos : 0 < ‖a₁‖ := norm_pos_iff.2 ha₁
  have hnorm_sq_pos : 0 < ‖a₁‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hlog_iff : scalarAsymptoticDecay a₀ a₁ ω = 0 ↔
      (ω - a₀.im) ^ 2 + a₀.re ^ 2 = ‖a₁‖ ^ 2 := by
    rw [scalarAsymptoticDecay_apply]
    have h2 : -(1 / 2 : ℝ) * Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) + Real.log ‖a₁‖ = 0 ↔
        Real.log ((ω - a₀.im) ^ 2 + a₀.re ^ 2) = Real.log (‖a₁‖ ^ 2) := by
      rw [Real.log_pow]
      push_cast
      constructor <;> intro h <;> linarith
    rw [h2]
    exact Real.log_injOn_pos.eq_iff hsum_pos hnorm_sq_pos
  have hnonneg : 0 ≤ ‖a₁‖ ^ 2 - a₀.re ^ 2 := by
    have hsq : a₀.re ^ 2 ≤ ‖a₁‖ ^ 2 := by
      rw [← sq_abs a₀.re]
      exact sq_le_sq' (by linarith [abs_nonneg a₀.re]) hle
    linarith
  let r : ℝ := Real.sqrt (‖a₁‖ ^ 2 - a₀.re ^ 2)
  have hr_sq : r ^ 2 = ‖a₁‖ ^ 2 - a₀.re ^ 2 := Real.sq_sqrt hnonneg
  rw [hlog_iff]
  have hdiff : (ω - a₀.im) ^ 2 + a₀.re ^ 2 = ‖a₁‖ ^ 2 ↔ (ω - a₀.im) ^ 2 = r ^ 2 := by
    rw [hr_sq]
    constructor <;> intro h <;> linarith
  rw [hdiff, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- **Boundary-touching witness for the scalar asymptotic continuous spectrum.** For `a₀ = -1` and
`a₁ = -1`, the single-delay scalar DDE $\dot{x}(t) = -x(t) - x(t - \tau)$ is absolutely stable, its
asymptotic continuous spectrum at delay scale `τ = 1` touches the origin `(0 : ℂ)`, and `0` is
never a characteristic root for any `τ ≥ 0`. -/
theorem scalar_boundary_touching_example :
    IsScalarAbsolutelyStable (-1) (fun _ : Fin 1 ↦ (-1 : ℂ)) ∧
      (0 : ℂ) ∈ asymptoticContinuousSpectrum (scalarMatrix (-1)) (scalarMatrix (-1)) 1 ∧
      ∀ τ : Fin 1 → ℝ, (∀ k, 0 ≤ τ k) →
        delayCharQuasipoly (scalarMatrix (-1)) (fun _ : Fin 1 ↦ scalarMatrix (-1)) τ 0 ≠ 0 := by
  refine ⟨?_, ?_, fun τ _ ↦ ?_⟩
  · rw [isScalarAbsolutelyStable_singleDelay_iff]
    exact ⟨fun him ↦ absurd (by simp : (-1 : ℂ).im = 0) him, fun _ ↦ by norm_num⟩
  · rw [mem_asymptoticContinuousSpectrum_iff]
    refine ⟨0, -1, by norm_num, ?_, by simp⟩
    have hmat : (Complex.I * ((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        scalarMatrix (-1) - (-1 : ℂ) • scalarMatrix (-1) = scalarMatrix 0 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hmat, det_scalarMatrix]
  · rw [delayCharQuasipoly_scalarMatrix]; norm_num

end ScalarSingleDelay

/-! ### Numerical Benchmark Examples -/

section NumericalBenchmarks

/-- **Single-delay stable benchmark.** The scalar DDE $\dot{x}(t) = (-1 + i) x(t) + \frac{1}{2}
x(t - \tau)$ is absolutely stable. -/
theorem isScalarAbsolutelyStable_fig4_stable :
    IsScalarAbsolutelyStable (-1 + Complex.I) (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) := by
  rw [isScalarAbsolutelyStable_singleDelay_iff]
  refine ⟨fun _ ↦ ?_, fun him ↦ by simp at him⟩
  have hre : (-1 + Complex.I).re = -1 := by simp
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hre, hnorm]; norm_num

/-- **Single-delay unstable benchmark.** The scalar DDE $\dot{x}(t) = -x(t) - \frac{3}{2}
x(t - \tau)$ is not absolutely stable. -/
theorem not_isScalarAbsolutelyStable_fig4_unstable :
    ¬ IsScalarAbsolutelyStable (-1) (fun _ : Fin 1 ↦ (-3 / 2 : ℂ)) := by
  rw [isScalarAbsolutelyStable_singleDelay_iff]
  rintro ⟨_, h2⟩
  have hle := (h2 (by simp)).1
  have hre : (-1 : ℂ).re = -1 := by simp
  have hnorm : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rw [hre, hnorm] at hle; norm_num at hle

/-- **Two-delay stable benchmark.** The scalar DDE $\dot{x}(t) = (-1 + i) x(t) + \frac{1}{2}
x(t - \tau_1) + \frac{3}{10} x(t - \tau_2)$ is absolutely stable. -/
theorem isScalarAbsolutelyStable_fig5_stable :
    IsScalarAbsolutelyStable (-1 + Complex.I) ![(1 / 2 : ℂ), (3 / 10 : ℂ)] := by
  rw [isScalarAbsolutelyStable_iff_re_add_sum_norm]
  refine ⟨fun _ ↦ ?_, fun him ↦ by simp at him⟩
  rw [Fin.sum_univ_two]
  have hre : (-1 + Complex.I).re = -1 := by simp
  have h0 : ‖(![(1 / 2 : ℂ), (3 / 10 : ℂ)] : Fin 2 → ℂ) 0‖ = 1 / 2 := by simp
  have h1 : ‖(![(1 / 2 : ℂ), (3 / 10 : ℂ)] : Fin 2 → ℂ) 1‖ = 3 / 10 := by simp
  rw [hre, h0, h1]; norm_num

/-- **Two-delay unstable benchmark.** The scalar DDE $\dot{x}(t) = -x(t) - \frac{7}{10}
x(t - \tau_1) + \left(\frac{1}{2} + \frac{i}{10}\right) x(t - \tau_2)$ is not absolutely stable.
-/
theorem not_isScalarAbsolutelyStable_fig5_unstable :
    ¬ IsScalarAbsolutelyStable (-1) ![(-7 / 10 : ℂ), (1 / 2 : ℂ) + Complex.I / 10] := by
  rw [isScalarAbsolutelyStable_iff_re_add_sum_norm]
  rintro ⟨_, h2⟩
  have hle := (h2 (by simp)).1
  rw [Fin.sum_univ_two] at hle
  have hre : (-1 : ℂ).re = -1 := by simp
  have h0 : ‖(![(-7 / 10 : ℂ), (1 / 2 : ℂ) + Complex.I / 10] : Fin 2 → ℂ) 0‖ = 7 / 10 := by simp
  have h1 : (1 / 2 : ℝ) ≤
      ‖(![(-7 / 10 : ℂ), (1 / 2 : ℂ) + Complex.I / 10] : Fin 2 → ℂ) 1‖ := by
    simpa using Complex.abs_re_le_norm ((1 / 2 : ℂ) + Complex.I / 10)
  rw [hre, h0] at hle; linarith

/-- **Intended-domain non-vacuity witness for single-delay absolute stability on `Fin 2`.**
There exist non-commuting, non-diagonal `2 × 2` real (and complexified) matrices `A₀, A₁` such that
`A₀ * A₁ ≠ A₁ * A₀`, `_root_.Matrix.IsHurwitzStable A₀` holds, and the complexified single-delay
system `(A₀.map (algebraMap ℝ ℂ), fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ))` is both absolutely
stable and absolutely hyperbolic. -/
theorem exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable :
    ∃ A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ,
      A₀ * A₁ ≠ A₁ * A₀ ∧
      _root_.Matrix.IsHurwitzStable A₀ ∧
      Matrix.IsHurwitz (A₀.map (algebraMap ℝ ℂ)) ∧
      IsUnit (A₀.map (algebraMap ℝ ℂ) + A₁.map (algebraMap ℝ ℂ)) ∧
      IsAbsolutelyStable (A₀.map (algebraMap ℝ ℂ))
        (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ)) ∧
      IsAbsolutelyHyperbolic (A₀.map (algebraMap ℝ ℂ))
        (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ)) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -2
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2
      else 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 / 4 else 0
  let A₀C : Matrix (Fin 2) (Fin 2) ℂ := A₀.map (algebraMap ℝ ℂ)
  let A₁C : Matrix (Fin 2) (Fin 2) ℂ := A₁.map (algebraMap ℝ ℂ)
  have hnc : A₀ * A₁ ≠ A₁ * A₀ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [A₀, A₁, Matrix.mul_apply] at h00
  have hA₀C : Matrix.IsHurwitz A₀C := by
    rw [Matrix.isHurwitz_iff]
    intro s hs
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two] at hs
    have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀C) 0 0 *
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀C) 1 1 -
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀C) 0 1 *
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀C) 1 0 = (s + 2) * (s + 2) := by
      simp [A₀C, A₀]
    rw [hdet, mul_self_eq_zero] at hs
    have hs_eq : s = -2 := eq_neg_of_add_eq_zero_left hs
    rw [hs_eq]
    norm_num
  have hA₀R : _root_.Matrix.IsHurwitzStable A₀ :=
    (Matrix.isHurwitz_map_ofReal_iff A₀).1 hA₀C
  have hH : ∀ φ : Real.Angle, Matrix.IsHurwitz (A₀C + (φ.toCircle : ℂ) • A₁C) := by
    intro φ
    rw [Matrix.isHurwitz_iff]
    intro s hs
    by_contra! hs_re
    rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Matrix.det_fin_two] at hs
    let M : Matrix (Fin 2) (Fin 2) ℂ := s • 1 - (A₀C + (φ.toCircle : ℂ) • A₁C)
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        (s + 2) * (s + 2) - (φ.toCircle : ℂ) / 4 := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
        Complex.coe_algebraMap, A₀C, A₁C, A₀, A₁]
      norm_num
      ring
    have heq : (s + 2) * (s + 2) = (φ.toCircle : ℂ) / 4 := sub_eq_zero.1 (hdet ▸ hs)
    have hre2 : 2 ≤ (s + 2).re := by simp; linarith
    have hnorm2 : (2 : ℝ) ≤ ‖s + 2‖ := hre2.trans (Complex.re_le_norm (s + 2))
    have hnorm_lhs : (4 : ℝ) ≤ ‖(s + 2) * (s + 2)‖ := by
      rw [norm_mul]
      nlinarith
    have hnorm_rhs : ‖(φ.toCircle : ℂ) / 4‖ = 1 / 4 := by
      rw [norm_div, Circle.norm_coe]
      norm_num
    rw [heq, hnorm_rhs] at hnorm_lhs
    linarith
  have h0_unit : IsUnit (A₀C + A₁C) := by
    simpa using (hH 0).isUnit
  have hAS : IsAbsolutelyStable A₀C (fun _ : Fin 1 ↦ A₁C) := by
    rw [isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz, feedbackMatrix_fin_one_zero]
    exact ⟨h0_unit, fun Φ ↦ by rw [feedbackMatrix_fin_one]; exact (hH (Φ 0)).isAlmostHurwitz⟩
  exact ⟨A₀, A₁, hnc, hA₀R, hA₀C, h0_unit, hAS, hAS.isAbsolutelyHyperbolic⟩

/-- **Intended-domain non-vacuity witness for real single-delay delay-independent stability on
`Fin 2`.** There exist non-commuting, non-diagonal `2 × 2` real matrices `A₀, A₁` such that
`A₀ * A₁ ≠ A₁ * A₀`, `_root_.Matrix.IsHurwitzStable A₀`, and
`_root_.ODE.IsDelayIndepStable A₀ A₁`. -/
theorem exists_fin_two_noncommuting_isDelayIndepStable :
    ∃ A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ,
      A₀ * A₁ ≠ A₁ * A₀ ∧
      _root_.Matrix.IsHurwitzStable A₀ ∧
      _root_.ODE.IsDelayIndepStable A₀ A₁ := by
  obtain ⟨A₀, A₁, hnc, hA₀, _, _, hAS, _⟩ :=
    exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable
  exact ⟨A₀, A₁, hnc, hA₀,
    (isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable A₀ A₁).1 hAS⟩

end NumericalBenchmarks

end ODE

end Papers.arxiv_2103_11670
