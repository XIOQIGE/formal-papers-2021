module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Complex.Order
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared Definitions for Gatto (2021)

Core definitions and basic API for Riccardo Gatto, *Information theoretic results for stationary
time series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529`):

- Spectral densities of total mass `σ ^ 2`, associated finite measures on `(-π, π]`, uniform
  (white-noise) spectral densities, spectral Kullback-Leibler information via
  `InformationTheory.klDiv`, and spectral Shannon entropy.
- Autocovariance functions of spectral densities, constraints `C_r`, Toeplitz matrices, and
  sample autocovariance functions with positive semidefiniteness.
- Generalized von Mises (`GvM_k`) phase differences `δ_j`, integral functions `G_r^{(k)}`,
  `H_r^{(k)}`, `A_r^{(k)}`, `B_r^{(k)}`, circular/spectral densities, exponential tilts,
  and bridges to `Real.besselI` and `TauCeti.Probability.vonMisesPDFReal`.

## Main declarations

- `Papers.«arxiv-2101.08529».IsSpectralDensity`
- `Papers.«arxiv-2101.08529».spectralMeasure`
- `Papers.«arxiv-2101.08529».spectralKL`
- `Papers.«arxiv-2101.08529».spectralEntropy`
- `Papers.«arxiv-2101.08529».acvfOfSpectral`
- `Papers.«arxiv-2101.08529».sampleACVF`
- `Papers.«arxiv-2101.08529».gvmG`, `gvmH`, `gvmA`, `gvmB`
- `Papers.«arxiv-2101.08529».gvmCircularDensity`, `gvmSpectralDensity`, `gvmSpectralDF`
- `Papers.«arxiv-2101.08529».expTiltDensity`
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix

/-! ### Spectral densities, measures, KL information, and entropy -/

/-- A `2π`-periodic nonnegative measurable spectral density with total mass `σ ^ 2` (`σ > 0`)
on `(-π, π]`, matching `arxiv.tex:225-244, 353-355`. -/
def IsSpectralDensity (σ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < σ ∧ Function.Periodic f (2 * π) ∧ Measurable f ∧ (∀ θ, 0 ≤ f θ) ∧
    ∫ θ in -π..π, f θ = σ ^ 2

/-- Unfolding lemma for `IsSpectralDensity`. -/
theorem isSpectralDensity_def (σ : ℝ) (f : ℝ → ℝ) :
    IsSpectralDensity σ f =
      (0 < σ ∧ Function.Periodic f (2 * π) ∧ Measurable f ∧ (∀ θ, 0 ≤ f θ) ∧
        ∫ θ in -π..π, f θ = σ ^ 2) := by
  rfl

/-- Characterization of `IsSpectralDensity`. -/
@[simp]
theorem isSpectralDensity_iff (σ : ℝ) (f : ℝ → ℝ) :
    IsSpectralDensity σ f ↔
      0 < σ ∧ Function.Periodic f (2 * π) ∧ Measurable f ∧ (∀ θ, 0 ≤ f θ) ∧
        ∫ θ in -π..π, f θ = σ ^ 2 := by
  rfl

/-- A circular probability density (`σ = 1`) on `(-π, π]`. -/
abbrev IsCircularDensity (f : ℝ → ℝ) : Prop := IsSpectralDensity 1 f

theorem IsSpectralDensity.sigma_pos {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    0 < σ := hf.1

theorem IsSpectralDensity.periodic {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    Function.Periodic f (2 * π) := hf.2.1

theorem IsSpectralDensity.measurable {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    Measurable f := hf.2.2.1

theorem IsSpectralDensity.nonneg {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (θ : ℝ) :
    0 ≤ f θ := hf.2.2.2.1 θ

theorem IsSpectralDensity.integral_eq {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    ∫ θ in -π..π, f θ = σ ^ 2 := hf.2.2.2.2

theorem IsSpectralDensity.integral_Ioc_eq {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    ∫ θ in Ioc (-π) π, f θ = σ ^ 2 := by
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  exact hf.integral_eq

theorem IsSpectralDensity.integrableOn_Ioc {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    IntegrableOn f (Ioc (-π) π) volume := by
  have hne : ∫ θ in Ioc (-π) π, f θ ≠ 0 := by
    rw [hf.integral_Ioc_eq]
    exact pow_ne_zero 2 (ne_of_gt hf.sigma_pos)
  exact MeasureTheory.Integrable.of_integral_ne_zero hne

theorem IsSpectralDensity.intervalIntegrable {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    IntervalIntegrable f volume (-π) π :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).2 hf.integrableOn_Ioc

theorem IsSpectralDensity.intervalIntegrable_zero_two_pi {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) : IntervalIntegrable f volume 0 (2 * π) := by
  have h1 : IntervalIntegrable f volume 0 π :=
    hf.intervalIntegrable.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_of_lt pi_pos⟩)
      Set.right_mem_uIcc)
  have h0 : IntervalIntegrable f volume (-π) 0 :=
    hf.intervalIntegrable.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_of_lt pi_pos⟩))
  have h2 : IntervalIntegrable f volume π (2 * π) := by
    have hcomp := h0.comp_sub_right (2 * π)
    have heq : (fun x => f (x - 2 * π)) = f := funext fun x => by
      simpa [sub_add_cancel] using (hf.periodic (x - 2 * π)).symm
    rw [heq] at hcomp
    have hπ1 : (-π + 2 * π : ℝ) = π := by ring
    have hπ2 : (0 + 2 * π : ℝ) = 2 * π := by ring
    simpa [hπ1, hπ2] using hcomp
  exact h1.trans h2

theorem IsSpectralDensity.integral_zero_two_pi {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) :
    ∫ θ in (0 : ℝ)..2 * π, f θ = σ ^ 2 := by
  have h := hf.periodic.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at h
  rw [h, hf.integral_eq]

theorem IsSpectralDensity.scale {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : IsCircularDensity f) :
    IsSpectralDensity σ (fun θ => σ ^ 2 * f θ) := by
  refine ⟨hσ, fun θ => by simp [hf.periodic θ], hf.measurable.const_mul _,
    fun θ => mul_nonneg (sq_nonneg σ) (hf.nonneg θ), ?_⟩
  rw [intervalIntegral.integral_const_mul, hf.integral_eq]
  ring

theorem IsSpectralDensity.normalize {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    IsCircularDensity (fun θ => (σ ^ 2)⁻¹ * f θ) := by
  refine ⟨zero_lt_one, fun θ => by simp [hf.periodic θ], hf.measurable.const_mul _,
    fun θ => mul_nonneg (inv_nonneg.2 (sq_nonneg σ)) (hf.nonneg θ), ?_⟩
  rw [intervalIntegral.integral_const_mul, hf.integral_eq,
    inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hf.sigma_pos)), one_pow]

/-- The finite measure on `(-π, π]` with Lebesgue density `f`. -/
noncomputable def spectralMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (-π) π)).withDensity (fun θ => ENNReal.ofReal (f θ))

/-- Unfolding lemma for `spectralMeasure`. -/
theorem spectralMeasure_def (f : ℝ → ℝ) :
    spectralMeasure f =
      (volume.restrict (Ioc (-π) π)).withDensity (fun θ => ENNReal.ofReal (f θ)) := by
  rfl

theorem spectralMeasure_univ {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    spectralMeasure f univ = ENNReal.ofReal (σ ^ 2) := by
  rw [spectralMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc
    (Filter.Eventually.of_forall hf.nonneg), hf.integral_Ioc_eq]

theorem isFiniteMeasure_spectralMeasure {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    IsFiniteMeasure (spectralMeasure f) :=
  ⟨by rw [spectralMeasure_univ hf]; exact ENNReal.ofReal_lt_top⟩

theorem isProbabilityMeasure_spectralMeasure {f : ℝ → ℝ} (hf : IsCircularDensity f) :
    IsProbabilityMeasure (spectralMeasure f) :=
  ⟨by rw [spectralMeasure_univ hf]; simp⟩

theorem spectralMeasure_smul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    spectralMeasure (fun θ => c * f θ) = ENNReal.ofReal c • spectralMeasure f := by
  ext s hs
  rw [spectralMeasure_def, spectralMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul']
  · congr 1 with θ
    rw [ENNReal.ofReal_mul hc]
  · exact ENNReal.ofReal_ne_top

/-- Uniform spectral density `u_σ(θ) = σ ^ 2 / (2π)` of total mass `σ ^ 2`
(`arxiv.tex:244, 386`). -/
noncomputable def uniformSpectralDensity (σ : ℝ) (_θ : ℝ) : ℝ :=
  σ ^ 2 / (2 * π)

/-- Unfolding lemma for `uniformSpectralDensity`. -/
theorem uniformSpectralDensity_def (σ : ℝ) :
    uniformSpectralDensity σ = fun _ => σ ^ 2 / (2 * π) := by
  rfl

@[simp]
theorem uniformSpectralDensity_apply (σ θ : ℝ) :
    uniformSpectralDensity σ θ = σ ^ 2 / (2 * π) := by
  rfl

theorem isSpectralDensity_uniform {σ : ℝ} (hσ : 0 < σ) :
    IsSpectralDensity σ (uniformSpectralDensity σ) := by
  refine ⟨hσ, fun _ => rfl, measurable_const,
    fun _ => div_nonneg (sq_nonneg σ) (by positivity), ?_⟩
  rw [uniformSpectralDensity_def, intervalIntegral.integral_const, smul_eq_mul]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

theorem uniformSpectralDensity_scale (σ θ : ℝ) :
    uniformSpectralDensity σ θ = σ ^ 2 * uniformSpectralDensity 1 θ := by
  simp only [uniformSpectralDensity_apply, one_pow]
  ring

/-- Spectral Kullback-Leibler information `I(f | g)` (`arxiv.tex:358-363`, eq. `e80`), defined
canonically via `InformationTheory.klDiv` on `spectralMeasure`. -/
noncomputable def spectralKL (f g : ℝ → ℝ) : ℝ≥0∞ :=
  InformationTheory.klDiv (spectralMeasure f) (spectralMeasure g)

/-- Unfolding lemma for `spectralKL`. -/
theorem spectralKL_def (f g : ℝ → ℝ) :
    spectralKL f g = InformationTheory.klDiv (spectralMeasure f) (spectralMeasure g) := by
  rfl

/-- Shannon's spectral entropy `S(f_σ) = -∫_{-π}^π log(f_σ(θ) / (σ^2/(2π))) f_σ(θ) dθ`
(`arxiv.tex:382`, eq. `e92`). -/
noncomputable def spectralEntropy (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  -∫ θ in -π..π, Real.log (f θ / (σ ^ 2 / (2 * π))) * f θ

/-- Unfolding lemma for `spectralEntropy`. -/
theorem spectralEntropy_def (σ : ℝ) (f : ℝ → ℝ) :
    spectralEntropy σ f = -∫ θ in -π..π, Real.log (f θ / (σ ^ 2 / (2 * π))) * f θ := by
  rfl

/-! ### Autocovariance function, constraints `C_r`, Toeplitz matrix, and sample a.c.v.f. -/

/-- The autocovariance function (a.c.v.f.) `ψ(r) = ∫_{-π}^π e^{i r θ} f(θ) dθ` associated with a
spectral density `f` (`arxiv.tex:230, 547`). -/
noncomputable def acvfOfSpectral (f : ℝ → ℝ) (r : ℤ) : ℂ :=
  ∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ)

/-- Unfolding lemma for `acvfOfSpectral`. -/
theorem acvfOfSpectral_def (f : ℝ → ℝ) (r : ℤ) :
    acvfOfSpectral f r =
      ∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ) := by
  rfl

theorem acvfOfSpectral_integrable {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (r : ℤ) :
    IntervalIntegrable (fun θ => Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ))
      volume (-π) π := by
  have h1 : IntervalIntegrable (fun θ : ℝ => (f θ : ℂ)) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).2 <|
      hf.integrableOn_Ioc.norm.mono'
        (Complex.continuous_ofReal.measurable.comp hf.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by simp)
  have hcont : Continuous (fun θ : ℝ => Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I)) := by
    fun_prop
  exact h1.continuousOn_mul hcont.continuousOn

theorem acvfOfSpectral_re {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (r : ℤ) :
    (acvfOfSpectral f r).re = ∫ θ in -π..π, Real.cos ((r : ℝ) * θ) * f θ := by
  rw [acvfOfSpectral_def]
  have hint := acvfOfSpectral_integrable hf r
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have harg : (r : ℂ) * (θ : ℂ) * Complex.I = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]

theorem acvfOfSpectral_im {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (r : ℤ) :
    (acvfOfSpectral f r).im = ∫ θ in -π..π, Real.sin ((r : ℝ) * θ) * f θ := by
  rw [acvfOfSpectral_def]
  have hint := acvfOfSpectral_integrable hf r
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have harg : (r : ℂ) * (θ : ℂ) * Complex.I = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]

theorem acvfOfSpectral_zero {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    acvfOfSpectral f 0 = (σ ^ 2 : ℂ) := by
  rw [acvfOfSpectral_def]
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal, hf.integral_eq]
  norm_cast

theorem acvfOfSpectral_neg {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (r : ℤ) :
    acvfOfSpectral f (-r) = conj (acvfOfSpectral f r) := by
  apply Complex.ext
  · rw [acvfOfSpectral_re hf, Complex.conj_re, acvfOfSpectral_re hf]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [Real.cos_neg]
  · rw [acvfOfSpectral_im hf, Complex.conj_im, acvfOfSpectral_im hf,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [Real.sin_neg]

theorem norm_acvfOfSpectral_le {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) (r : ℤ) :
    ‖acvfOfSpectral f r‖ ≤ σ ^ 2 := by
  rw [acvfOfSpectral_def]
  have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
  calc
    ‖∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ)‖
        ≤ ∫ θ in -π..π, ‖Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ θ in -π..π, f θ := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [norm_mul]
      have harg : (r : ℂ) * (θ : ℂ) * Complex.I = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hf.nonneg θ)]
    _ = σ ^ 2 := hf.integral_eq

theorem acvfOfSpectral_scale (c : ℝ) (f : ℝ → ℝ) (r : ℤ) :
    acvfOfSpectral (fun θ => c * f θ) r = (c : ℂ) * acvfOfSpectral f r := by
  rw [acvfOfSpectral_def, acvfOfSpectral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  push_cast
  ring

/-- White noise a.c.v.f. (`arxiv.tex:233-244`): the uniform spectral density `u_σ` has
`ψ(0) = σ ^ 2` and `ψ(r) = 0` for `r ≠ 0`. -/
theorem acvfOfSpectral_uniform {σ : ℝ} (hσ : 0 < σ) (r : ℤ) :
    acvfOfSpectral (uniformSpectralDensity σ) r = if r = 0 then (σ ^ 2 : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    exact acvfOfSpectral_zero (isSpectralDensity_uniform hσ)
  · rw [acvfOfSpectral_def]
    simp only [uniformSpectralDensity_apply]
    have hmul :
        (∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) * ((σ ^ 2 / (2 * π) : ℝ) : ℂ)) =
          ((σ ^ 2 / (2 * π) : ℝ) : ℂ) *
            ∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hmul]
    have hzero : ∫ θ in -π..π, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
      have hne : (r : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.2 hr) Complex.I_ne_zero
      have hderiv : ∀ θ ∈ uIcc (-π) π,
          HasDerivAt (fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) /
            ((r : ℂ) * Complex.I))
            (Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => (r : ℂ) * (x : ℂ) * Complex.I)
            ((r : ℂ) * Complex.I) θ := by
          have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (r : ℂ)
          simpa [mul_comm, mul_left_comm, mul_assoc] using this.mul_const Complex.I
        have h2 := (h1.cexp).div_const ((r : ℂ) * Complex.I)
        simpa [mul_div_cancel_right₀ _ hne] using h2
      have hcont : Continuous fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (-π) π)]
      have hpi_eq : Complex.exp ((r : ℂ) * (π : ℂ) * Complex.I) =
          Complex.exp ((r : ℂ) * (-π : ℂ) * Complex.I) := by
        rw [show (r : ℂ) * (π : ℂ) * Complex.I =
            (r : ℂ) * (-π : ℂ) * Complex.I + (r : ℂ) * (2 * π * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp [hpi_eq]
    rw [hzero, mul_zero]

/-- The a.c.v.f. of any spectral density is nonnegative definite in the canonical sense
`TauCeti.IsPositiveDefiniteSub`. -/
theorem isPositiveDefiniteSub_acvfOfSpectral {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    TauCeti.IsPositiveDefiniteSub (acvfOfSpectral f) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * acvfOfSpectral f (v i - v j) =
        ∫ θ in -π..π,
          ((‖∑ i : Fin n, c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 * f θ : ℝ) :
            ℂ) := by
    have hterm : ∀ i j : Fin n,
        c i * conj (c j) * acvfOfSpectral f (v i - v j) =
          ∫ θ in Ioc (-π) π,
            (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
              conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) := by
      intro i j
      rw [acvfOfSpectral_def, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : conj ((v j : ℂ) * (θ : ℂ) * Complex.I) =
          -((v j : ℂ) * (θ : ℂ) * Complex.I) := by
        simp [mul_comm]
      rw [hconj]
      have hexp :
          Complex.exp (((v i - v j : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
            Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-((v j : ℂ) * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    simp_rw [hterm]
    have hint_ij : ∀ i j : Fin n,
        IntegrableOn
          (fun θ : ℝ => (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ))
          (Ioc (-π) π) volume := fun i j => by
      have hcont : Continuous (fun θ : ℝ =>
          (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I))) := by
        fun_prop
      have h1 : IntervalIntegrable (fun θ : ℝ => (f θ : ℂ)) volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 <|
          hf.integrableOn_Ioc.norm.mono'
            (Complex.continuous_ofReal.measurable.comp hf.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun θ => by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1
        (h1.continuousOn_mul hcont.continuousOn)
    have hsum_int : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℂ),
        (∀ a ∈ s, IntegrableOn (F a) (Ioc (-π) π) volume) →
        IntegrableOn (fun θ => ∑ a ∈ s, F a θ) (Ioc (-π) π) volume ∧
          ∑ a ∈ s, ∫ θ in Ioc (-π) π, F a θ =
            ∫ θ in Ioc (-π) π, ∑ a ∈ s, F a θ := by
      intro ι s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have haF := hF a (Finset.mem_insert_self a s)
        obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
        refine ⟨?_, ?_⟩
        · exact (Integrable.add haF hs_int).congr
            (Filter.Eventually.of_forall fun θ => by simp [Finset.sum_insert ha])
        · rw [Finset.sum_insert ha, hs_eq]
          simpa only [Finset.sum_insert ha] using (integral_add haF hs_int).symm
    have hinner : ∀ i : Fin n,
        IntegrableOn (fun θ : ℝ => ∑ j : Fin n,
            (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
              conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ))
          (Ioc (-π) π) volume ∧
        ∑ j : Fin n, ∫ θ in Ioc (-π) π,
            (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
              conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) =
          ∫ θ in Ioc (-π) π, ∑ j : Fin n,
            (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
              conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) :=
      fun i => hsum_int Finset.univ _ fun j _ => hint_ij i j
    simp_rw [(hinner _).2]
    rw [(hsum_int Finset.univ _ fun i _ => (hinner i).1).2, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    set S : ℂ := ∑ i : Fin n, c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)
    have hmul_conj : S * conj S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexpand :
        ∑ i : Fin n, ∑ j : Fin n,
          (c i * Complex.exp ((v i : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c j * Complex.exp ((v j : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) =
          S * conj S * (f θ : ℂ) := by
      simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hexpand, hmul_conj]
    push_cast
    ring
  rw [hsum, intervalIntegral.integral_ofReal]
  exact Complex.zero_le_real.2 <|
    intervalIntegral.integral_nonneg hle fun θ _ =>
      mul_nonneg (sq_nonneg _) (hf.nonneg θ)

/-- The `r`-th autocovariance constraint `C_r` (`arxiv.tex:547`, eq. `e199`). -/
def SatisfiesConstraint (f : ℝ → ℝ) (r : ℕ) (ψ_r : ℂ) : Prop :=
  acvfOfSpectral f r = ψ_r

/-- Unfolding lemma for `SatisfiesConstraint`. -/
theorem satisfiesConstraint_def (f : ℝ → ℝ) (r : ℕ) (ψ_r : ℂ) :
    SatisfiesConstraint f r ψ_r = (acvfOfSpectral f r = ψ_r) := by
  rfl

/-- Equivalence of the complex constraint `e199` and the real cosine/sine constraints `e201`
(`arxiv.tex:564-567`). -/
theorem satisfiesConstraint_iff_re_im {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f)
    (r : ℕ) (ψ_r : ℂ) :
    SatisfiesConstraint f r ψ_r ↔
      (∫ θ in -π..π, Real.cos ((r : ℝ) * θ) * f θ = ψ_r.re) ∧
        (∫ θ in -π..π, Real.sin ((r : ℝ) * θ) * f θ = ψ_r.im) := by
  rw [satisfiesConstraint_def, Complex.ext_iff, acvfOfSpectral_re hf, acvfOfSpectral_im hf]
  simp

/-- The `(k + 1) × (k + 1)` autocovariance Toeplitz matrix (`arxiv.tex:551-560`, eq. `e206`) with
`(i, j)`-entry `ψ(j - i)` (so the top row is `ψ(0), ψ(1), ..., ψ(k)`). -/
def acvfToeplitzMatrix (ψ : ℤ → ℂ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun (i j : Fin (k + 1)) => ψ ((j : ℤ) - (i : ℤ))

/-- Unfolding lemma for `acvfToeplitzMatrix`. -/
theorem acvfToeplitzMatrix_def (ψ : ℤ → ℂ) (k : ℕ) :
    acvfToeplitzMatrix ψ k = Matrix.of fun (i j : Fin (k + 1)) => ψ ((j : ℤ) - (i : ℤ)) := by
  rfl

@[simp]
theorem acvfToeplitzMatrix_apply (ψ : ℤ → ℂ) (k : ℕ) (i j : Fin (k + 1)) :
    acvfToeplitzMatrix ψ k i j = ψ ((j : ℤ) - (i : ℤ)) := by
  rfl

theorem acvfToeplitzMatrix_eq_transpose_principalToeplitz (ψ : ℤ → ℂ) (k : ℕ) :
    acvfToeplitzMatrix ψ k = (TauCeti.principalToeplitz ψ (k + 1))ᵀ := by
  ext i j
  simp [TauCeti.principalToeplitz_apply]

theorem posSemidef_acvfToeplitzMatrix_of_isPositiveDefiniteSub {ψ : ℤ → ℂ}
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) (k : ℕ) :
    (acvfToeplitzMatrix ψ k).PosSemidef := by
  rw [acvfToeplitzMatrix_eq_transpose_principalToeplitz]
  have hT : (TauCeti.principalToeplitz ψ (k + 1))ᵀ =
      TauCeti.principalToeplitz (fun r => ψ (-r)) (k + 1) := by
    ext i j
    simp [TauCeti.principalToeplitz_apply]
  rw [hT]
  exact (TauCeti.isPositiveDefiniteSub_iff_forall_posSemidef_principalToeplitz _).1
    hψ.comp_neg (k + 1)

theorem posSemidef_acvfToeplitzMatrix_acvfOfSpectral {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (k : ℕ) :
    (acvfToeplitzMatrix (acvfOfSpectral f) k).PosSemidef :=
  posSemidef_acvfToeplitzMatrix_of_isPositiveDefiniteSub
    (isPositiveDefiniteSub_acvfOfSpectral hf) k

/-- Sample mean `M_n = n⁻¹ ∑_{j=1}^n X_j` (`arxiv.tex:596`). -/
noncomputable def sampleMean {n : ℕ} (X : Fin n → ℂ) : ℂ :=
  ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, X j

/-- Unfolding lemma for `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (X : Fin n → ℂ) :
    sampleMean X = ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, X j := by
  rfl

/-- Sample autocovariance function `ψ̂_n(r)` (`arxiv.tex:587-595`, eq. `e187`). For `0 ≤ r < n`,
`ψ̂_n(r) = n⁻¹ ∑_{j=0}^{n-1-r} (X_{j+r} - M_n) conj(X_j - M_n)`; for `r < 0`,
`ψ̂_n(r) = conj(ψ̂_n(-r))`; and `0` for `|r| ≥ n`. -/
noncomputable def sampleACVF {n : ℕ} (X : Fin n → ℂ) (r : ℤ) : ℂ :=
  let y : ℤ → ℂ := fun t => if h : 0 ≤ t ∧ t < n then X ⟨t.toNat, by omega⟩ - sampleMean X else 0
  ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, y ((j : ℤ) + r) * conj (y (j : ℤ))

/-- Unfolding lemma for `sampleACVF`. -/
theorem sampleACVF_def {n : ℕ} (X : Fin n → ℂ) (r : ℤ) :
    sampleACVF X r =
      let y : ℤ → ℂ := fun t =>
        if h : 0 ≤ t ∧ t < n then X ⟨t.toNat, by omega⟩ - sampleMean X else 0
      ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin n, y ((j : ℤ) + r) * conj (y (j : ℤ)) := by
  rfl

theorem sampleACVF_natCast {n : ℕ} (X : Fin n → ℂ) (r : ℕ) :
    sampleACVF X r =
      ((n : ℝ)⁻¹ : ℂ) *
        ∑ j : Fin (n - r), (X ⟨j.1 + r, by omega⟩ - sampleMean X) *
          conj (X ⟨j.1, by omega⟩ - sampleMean X) := by
  rw [sampleACVF_def]
  dsimp only
  congr 1
  have hlt : ∀ j : Fin n,
      (if h : 0 ≤ (j : ℤ) + (r : ℤ) ∧ (j : ℤ) + (r : ℤ) < n then
        X ⟨((j : ℤ) + (r : ℤ)).toNat, by omega⟩ - sampleMean X else 0) *
        conj (if h : 0 ≤ (j : ℤ) ∧ (j : ℤ) < n then
          X ⟨(j : ℤ).toNat, by omega⟩ - sampleMean X else 0) =
      if h : j.1 < n - r then
        (X ⟨j.1 + r, by omega⟩ - sampleMean X) * conj (X ⟨j.1, by omega⟩ - sampleMean X)
      else 0 := by
    intro j
    have hj0 : 0 ≤ (j : ℤ) ∧ (j : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 j.isLt⟩
    simp only [hj0, and_self, ↓reduceDIte]
    by_cases h : j.1 < n - r
    · have h1 : 0 ≤ (j : ℤ) + (r : ℤ) ∧ (j : ℤ) + (r : ℤ) < n := ⟨by omega, by omega⟩
      simp only [h1, and_self, ↓reduceDIte, h]
      congr 2
    · have h1 : ¬ (0 ≤ (j : ℤ) + (r : ℤ) ∧ (j : ℤ) + (r : ℤ) < n) := by omega
      simp [h1, h]
  simp_rw [hlt]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin n => j.1 < n - r))
    (Finset.filter_subset _ _)]
  · symm
    refine Finset.sum_nbij (fun a : Fin (n - r) => (⟨a.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro a _
      simp [a.isLt]
    · intro a₁ _ a₂ _ heq
      dsimp only at heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    · intro a _
      simp [a.isLt]
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]

theorem sampleACVF_neg {n : ℕ} (X : Fin n → ℂ) (r : ℤ) :
    sampleACVF X (-r) = conj (sampleACVF X r) := by
  rw [sampleACVF_def, sampleACVF_def]
  dsimp only
  set y : ℤ → ℂ := fun t =>
    if h : 0 ≤ t ∧ t < n then X ⟨t.toNat, by omega⟩ - sampleMean X else 0
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  have hy_zero : ∀ t : ℤ, ¬ (0 ≤ t ∧ t < n) → y t = 0 := fun t ht => by simp [y, ht]
  have hsum_eq : ∀ s : ℤ,
      ∑ j : Fin n, y ((j : ℤ) + s) * conj (y (j : ℤ)) =
        ∑ t ∈ Finset.Ico (0 : ℤ) (n : ℤ), y (t + s) * conj (y t) := by
    intro s
    refine Finset.sum_nbij (fun j : Fin n => (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Ico.2 ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 j.isLt⟩
    · intro a _ b _ h; exact Fin.ext (Int.ofNat.inj h)
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht
      exact ⟨⟨t.toNat, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), by dsimp only; omega⟩
    · intro j _; rfl
  change ∑ j : Fin n, y ((j : ℤ) + -r) * conj (y (j : ℤ)) =
      conj (∑ j : Fin n, y ((j : ℤ) + r) * conj (y (j : ℤ)))
  rw [hsum_eq (-r), hsum_eq r, map_sum]
  simp_rw [map_mul, Complex.conj_conj]
  have h1 :
      ∑ t ∈ Finset.Ico (0 : ℤ) (n : ℤ), y (t + -r) * conj (y t) =
        ∑ t ∈ Finset.Ico (min 0 r) (max (n : ℤ) ((n : ℤ) + r)), y (t - r) * conj (y t) := by
    have hsub : ∑ t ∈ Finset.Ico (0 : ℤ) (n : ℤ), y (t - r) * conj (y t) =
        ∑ t ∈ Finset.Ico (min 0 r) (max (n : ℤ) ((n : ℤ) + r)), y (t - r) * conj (y t) := by
      refine Finset.sum_subset (fun t ht => ?_) (fun t _ ht => ?_)
      · rw [Finset.mem_Ico] at ht ⊢
        exact ⟨le_trans (min_le_left _ _) ht.1, lt_of_lt_of_le ht.2 (le_max_left _ _)⟩
      · rw [Finset.mem_Ico] at ht
        simp [hy_zero t ht]
    simpa [sub_eq_add_neg] using hsub
  have h2 :
      ∑ t ∈ Finset.Ico (0 : ℤ) (n : ℤ), conj (y (t + r)) * y t =
        ∑ t ∈ Finset.Ico (min 0 (-r)) (max (n : ℤ) ((n : ℤ) - r)),
          conj (y (t + r)) * y t := by
    refine Finset.sum_subset (fun t ht => ?_) (fun t _ ht => ?_)
    · rw [Finset.mem_Ico] at ht ⊢
      exact ⟨le_trans (min_le_left _ _) ht.1, lt_of_lt_of_le ht.2 (le_max_left _ _)⟩
    · rw [Finset.mem_Ico] at ht
      simp [hy_zero t ht]
  rw [h1, h2]
  refine Finset.sum_nbij (fun t => t - r) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Ico] at ht ⊢
    constructor <;> omega
  · intro a _ b _ h; dsimp only at h; omega
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_Ico] at hu
    refine ⟨u + r, Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro t _
    rw [sub_add_cancel, mul_comm]

/-- The sample a.c.v.f. `ψ̂_n` is nonnegative definite (`arxiv.tex:598`). -/
theorem isPositiveDefiniteSub_sampleACVF {n : ℕ} (X : Fin n → ℂ) :
    TauCeti.IsPositiveDefiniteSub (sampleACVF X) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  set y : ℤ → ℂ := fun t =>
    if h : 0 ≤ t ∧ t < n then X ⟨t.toNat, by omega⟩ - sampleMean X else 0
  have hy_zero : ∀ t : ℤ, ¬ (0 ≤ t ∧ t < n) → y t = 0 := fun t ht => by simp [y, ht]
  set M : ℤ := ↑(Finset.univ.sup (fun i : Fin m => (v i).natAbs))
  set S : Finset ℤ := Finset.Ico (-M) ((n : ℤ) + M + 1)
  have hterm : ∀ i j : Fin m,
      sampleACVF X (v i - v j) =
        ((n : ℝ)⁻¹ : ℂ) * ∑ t ∈ S, y (t + v i) * conj (y (t + v j)) := by
    intro i j
    rw [sampleACVF_def]
    dsimp only
    congr 1
    have hIco :
        ∑ a : Fin n, y ((a : ℤ) + (v i - v j)) * conj (y (a : ℤ)) =
          ∑ a ∈ Finset.Ico (0 : ℤ) (n : ℤ), y (a + (v i - v j)) * conj (y a) := by
      refine Finset.sum_nbij (fun a : Fin n => (a : ℤ)) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_Ico.2 ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 a.isLt⟩
      · intro a _ b _ h; exact Fin.ext (Int.ofNat.inj h)
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha
        exact ⟨⟨a.toNat, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), by dsimp only; omega⟩
      · intro a _; rfl
    rw [hIco]
    have hM_j : ((v j).natAbs : ℤ) ≤ M :=
      Int.ofNat_le.2 (Finset.le_sup (f := fun k : Fin m => (v k).natAbs) (Finset.mem_univ j))
    have hbij :
        ∑ a ∈ Finset.Ico (0 : ℤ) (n : ℤ), y (a + (v i - v j)) * conj (y a) =
          ∑ t ∈ Finset.Ico (-v j) ((n : ℤ) - v j), y (t + v i) * conj (y (t + v j)) := by
      refine Finset.sum_nbij (fun a => a - v j) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht
        exact ⟨t + v j, Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro a _
        have h1 : a - v j + v i = a + (v i - v j) := by ring
        have h2 : a - v j + v j = a := by ring
        rw [h1, h2]
    rw [hbij]
    refine Finset.sum_subset (fun t ht => ?_) (fun t _ ht => ?_)
    · rw [Finset.mem_Ico] at ht ⊢
      have hvj : -M ≤ v j ∧ v j ≤ M := by
        have h1 : -(v j).natAbs ≤ v j ∧ v j ≤ (v j).natAbs := by
          cases Int.natAbs_eq (v j) with
          | inl h => omega
          | inr h => omega
        omega
      exact ⟨by omega, by omega⟩
    · rw [Finset.mem_Ico] at ht
      have hnot : ¬ (0 ≤ t + v j ∧ t + v j < n) := by omega
      simp [hy_zero _ hnot]
  have hsum :
      ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) * sampleACVF X (v i - v j) =
        (((n : ℝ)⁻¹ * ∑ t ∈ S, ‖∑ i : Fin m, c i * y (t + v i)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hterm]
    have hpull :
        ∑ i : Fin m, ∑ j : Fin m,
            c i * conj (c j) * (((n : ℝ)⁻¹ : ℂ) * ∑ t ∈ S, y (t + v i) * conj (y (t + v j))) =
          ((n : ℝ)⁻¹ : ℂ) * ∑ t ∈ S,
            (∑ i : Fin m, c i * y (t + v i)) * conj (∑ j : Fin m, c j * y (t + v j)) := by
      rw [Finset.mul_sum]
      calc
        ∑ i : Fin m, ∑ j : Fin m,
            c i * conj (c j) * (((n : ℝ)⁻¹ : ℂ) * ∑ t ∈ S, y (t + v i) * conj (y (t + v j)))
            = ∑ i : Fin m, ∑ j : Fin m, ∑ t ∈ S,
                ((n : ℝ)⁻¹ : ℂ) * (c i * y (t + v i)) * conj (c j * y (t + v j)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_mul]; ring
        _ = ∑ t ∈ S, ∑ i : Fin m, ∑ j : Fin m,
              ((n : ℝ)⁻¹ : ℂ) * (c i * y (t + v i)) * conj (c j * y (t + v j)) := by
              trans ∑ i : Fin m, ∑ t ∈ S, ∑ j : Fin m,
                  ((n : ℝ)⁻¹ : ℂ) * (c i * y (t + v i)) * conj (c j * y (t + v j))
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
        _ = ∑ t ∈ S, ((n : ℝ)⁻¹ : ℂ) *
              ((∑ i : Fin m, c i * y (t + v i)) * conj (∑ j : Fin m, c j * y (t + v j))) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hsum]
  exact Complex.zero_le_real.2 <|
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun t _ => sq_nonneg _)

/-- The `(k + 1) × (k + 1)` Toeplitz matrix built from the sample a.c.v.f. is positive semidefinite
(`arxiv.tex:598`). -/
theorem posSemidef_acvfToeplitzMatrix_sampleACVF {n : ℕ} (X : Fin n → ℂ) (k : ℕ) :
    (acvfToeplitzMatrix (sampleACVF X) k).PosSemidef :=
  posSemidef_acvfToeplitzMatrix_of_isPositiveDefiniteSub
    (isPositiveDefiniteSub_sampleACVF X) k

/-! ### Counter-clockwise rotation matrix `R(α)` -/

/-- Counter-clockwise rotation matrix `R(α)` (`arxiv.tex:664-669`, eq. `e109`). -/
noncomputable def rotMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α]

/-- Unfolding lemma for `rotMatrix`. -/
theorem rotMatrix_def (α : ℝ) :
    rotMatrix α = !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] := by
  rfl

@[simp]
theorem rotMatrix_apply_00 (α : ℝ) : rotMatrix α 0 0 = Real.cos α := by rfl

@[simp]
theorem rotMatrix_apply_01 (α : ℝ) : rotMatrix α 0 1 = -Real.sin α := by rfl

@[simp]
theorem rotMatrix_apply_10 (α : ℝ) : rotMatrix α 1 0 = Real.sin α := by rfl

@[simp]
theorem rotMatrix_apply_11 (α : ℝ) : rotMatrix α 1 1 = Real.cos α := by rfl

@[simp]
theorem rotMatrix_mulVec_0 (α a b : ℝ) :
    (rotMatrix α).mulVec ![a, b] 0 = Real.cos α * a - Real.sin α * b := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

@[simp]
theorem rotMatrix_mulVec_1 (α a b : ℝ) :
    (rotMatrix α).mulVec ![a, b] 1 = Real.sin α * a + Real.cos α * b := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_rotMatrix (α : ℝ) : (rotMatrix α).det = 1 := by
  rw [rotMatrix_def, Matrix.det_fin_two_of]
  have h := Real.cos_sq_add_sin_sq α
  nlinarith

/-! ### `GvM_k` parameters, integral functions `G_r, H_r, A_r, B_r`, and densities -/

/-- Phase shifts `δ_j = (μ_1 - μ_{j+1}) mod (2π / (j+1))` (`arxiv.tex:283, 655`), indexed by
`j : Fin (k - 1)` (0-based, so `j.1 = 0` corresponds to `δ_1 = (μ_1 - μ_2) mod π`). -/
noncomputable def gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) : ℝ :=
  toIcoMod (by positivity : (0 : ℝ) < 2 * π / ((j.1 : ℝ) + 2)) 0
    (μ ⟨0, by have := j.isLt; omega⟩ - μ ⟨j.1 + 1, by have := j.isLt; omega⟩)

/-- Unfolding lemma for `gvmDelta`. -/
theorem gvmDelta_def {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) :
    gvmDelta μ j =
      toIcoMod (by positivity : (0 : ℝ) < 2 * π / ((j.1 : ℝ) + 2)) 0
        (μ ⟨0, by have := j.isLt; omega⟩ - μ ⟨j.1 + 1, by have := j.isLt; omega⟩) := by
  rfl

theorem gvmDelta_mem_Ico {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) :
    gvmDelta μ j ∈ Ico 0 (2 * π / ((j.1 : ℝ) + 2)) := by
  have h := toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π / ((j.1 : ℝ) + 2)) 0
    (μ ⟨0, by have := j.isLt; omega⟩ - μ ⟨j.1 + 1, by have := j.isLt; omega⟩)
  simpa [gvmDelta_def] using h

theorem exists_int_gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) :
    ∃ m : ℤ, gvmDelta μ j = (μ ⟨0, by have := j.isLt; omega⟩ -
      μ ⟨j.1 + 1, by have := j.isLt; omega⟩) - (m : ℝ) * (2 * π / ((j.1 : ℝ) + 2)) := by
  have hp : (0 : ℝ) < 2 * π / ((j.1 : ℝ) + 2) := by positivity
  obtain ⟨_, m, hm⟩ := (toIcoMod_eq_iff (hp := hp)).1 (rfl : gvmDelta μ j = _)
  refine ⟨m, ?_⟩
  rw [zsmul_eq_mul] at hm
  linarith

theorem cos_mul_add_gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) (θ : ℝ) :
    Real.cos (((j.1 : ℝ) + 2) * (θ + gvmDelta μ j)) =
      Real.cos (((j.1 : ℝ) + 2) * (θ + (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩))) := by
  obtain ⟨m, hm⟩ := exists_int_gvmDelta μ j
  have hne : ((j.1 : ℝ) + 2) ≠ 0 := by positivity
  have harg : ((j.1 : ℝ) + 2) * (θ + gvmDelta μ j) =
      ((j.1 : ℝ) + 2) * (θ + (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩)) - m * (2 * π) := by
    rw [hm]
    field_simp [hne]
    ring
  rw [harg, sub_eq_add_neg, show -(m * (2 * π)) = ((-m : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

theorem sin_mul_add_gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) (θ : ℝ) :
    Real.sin (((j.1 : ℝ) + 2) * (θ + gvmDelta μ j)) =
      Real.sin (((j.1 : ℝ) + 2) * (θ + (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩))) := by
  obtain ⟨m, hm⟩ := exists_int_gvmDelta μ j
  have hne : ((j.1 : ℝ) + 2) ≠ 0 := by positivity
  have harg : ((j.1 : ℝ) + 2) * (θ + gvmDelta μ j) =
      ((j.1 : ℝ) + 2) * (θ + (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩)) - m * (2 * π) := by
    rw [hm]
    field_simp [hne]
    ring
  rw [harg, sub_eq_add_neg, show -(m * (2 * π)) = ((-m : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

theorem cos_mul_gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) :
    Real.cos (((j.1 : ℝ) + 2) * gvmDelta μ j) =
      Real.cos (((j.1 : ℝ) + 2) * (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩)) := by
  simpa using cos_mul_add_gvmDelta μ j 0

theorem sin_mul_gvmDelta {k : ℕ} (μ : Fin k → ℝ) (j : Fin (k - 1)) :
    Real.sin (((j.1 : ℝ) + 2) * gvmDelta μ j) =
      Real.sin (((j.1 : ℝ) + 2) * (μ ⟨0, by have := j.isLt; omega⟩ -
        μ ⟨j.1 + 1, by have := j.isLt; omega⟩)) := by
  simpa using sin_mul_add_gvmDelta μ j 0

/-- The centered trigonometric polynomial exponent
`κ_1 cos θ + κ_2 cos 2(θ + δ_1) + ... + κ_k cos k(θ + δ_{k-1})` (`arxiv.tex:278-280`). -/
noncomputable def gvmExponent {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (θ : ℝ) : ℝ :=
  ∑ j : Fin k,
    κ j * Real.cos (((j.1 : ℝ) + 1) * (θ + if h : j.1 = 0 then 0 else δ ⟨j.1 - 1, by omega⟩))

/-- Unfolding lemma for `gvmExponent`. -/
theorem gvmExponent_def {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (θ : ℝ) :
    gvmExponent δ κ θ =
      ∑ j : Fin k,
        κ j *
          Real.cos (((j.1 : ℝ) + 1) * (θ + if h : j.1 = 0 then 0 else δ ⟨j.1 - 1, by omega⟩)) := by
  rfl

theorem periodic_gvmExponent {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    Function.Periodic (gvmExponent δ κ) (2 * π) := fun θ => by
  rw [gvmExponent_def, gvmExponent_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  set s : ℝ := if h : j.1 = 0 then 0 else δ ⟨j.1 - 1, by omega⟩
  have harg : ((j.1 : ℝ) + 1) * (θ + 2 * π + s) =
      ((j.1 : ℝ) + 1) * (θ + s) + ((j.1 + 1 : ℕ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

theorem continuous_gvmExponent {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    Continuous (gvmExponent δ κ) := by
  unfold gvmExponent
  fun_prop

/-- Shifting `gvmExponent (gvmDelta μ) κ` by `μ 0` recovers `∑_{j=1}^k κ_j cos(j (θ - μ_j))`. -/
theorem gvmExponent_gvmDelta_sub {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmExponent (gvmDelta μ) κ (θ - μ ⟨0, by omega⟩) =
      ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) := by
  rw [gvmExponent_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases hj : j.1 = 0
  · have hjeq : (⟨0, by omega⟩ : Fin k) = j := Fin.ext hj.symm
    simp only [hj, ↓reduceDIte, add_zero, hjeq]
  · simp only [hj, ↓reduceDIte]
    have hj1 : ((⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 : ℝ) + 2 = (j.1 : ℝ) + 1 := by
      have hpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
      have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
        simpa using Nat.cast_sub hpos (R := ℝ)
      simp only [hcast]
      ring
    have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j :=
      Fin.ext (by dsimp; omega)
    rw [← hj1, cos_mul_add_gvmDelta, hidx]
    congr 1
    ring

/-- Integral function `G_r^{(k)}(δ_1, ..., δ_{k-1}, κ_1, ..., κ_k; g_1)` (`arxiv.tex:606-620`). -/
noncomputable def gvmG {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ)
    (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, Real.cos ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ) * g θ

/-- Unfolding lemma for `gvmG`. -/
theorem gvmG_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (g : ℝ → ℝ) :
    gvmG r δ κ g =
      ∫ θ in (0 : ℝ)..2 * π, Real.cos ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ) * g θ := by
  rfl

/-- Integral function `H_r^{(k)}(δ_1, ..., δ_{k-1}, κ_1, ..., κ_k; g_1)` (`arxiv.tex:622-637`). -/
noncomputable def gvmH {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ)
    (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, Real.sin ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ) * g θ

/-- Unfolding lemma for `gvmH`. -/
theorem gvmH_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (g : ℝ → ℝ) :
    gvmH r δ κ g =
      ∫ θ in (0 : ℝ)..2 * π, Real.sin ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ) * g θ := by
  rfl

/-- Ratio `A_r^{(k)} = G_r^{(k)} / G_0^{(k)}` (`arxiv.tex:639-644`). -/
noncomputable def gvmA {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ)
    (g : ℝ → ℝ) : ℝ :=
  gvmG r δ κ g / gvmG 0 δ κ g

/-- Unfolding lemma for `gvmA`. -/
theorem gvmA_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (g : ℝ → ℝ) :
    gvmA r δ κ g = gvmG r δ κ g / gvmG 0 δ κ g := by
  rfl

/-- Ratio `B_r^{(k)} = H_r^{(k)} / G_0^{(k)}` (`arxiv.tex:647-653`). -/
noncomputable def gvmB {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ)
    (g : ℝ → ℝ) : ℝ :=
  gvmH r δ κ g / gvmG 0 δ κ g

/-- Unfolding lemma for `gvmB`. -/
theorem gvmB_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) (g : ℝ → ℝ) :
    gvmB r δ κ g = gvmH r δ κ g / gvmG 0 δ κ g := by
  rfl

/-- Uniform-reference `G_r^{(k)}(δ, κ) = G_r^{(k)}(δ, κ; u_1)` (`arxiv.tex:277-280, 660`). -/
noncomputable def gvmGUnif {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) : ℝ :=
  gvmG r δ κ (uniformSpectralDensity 1)

theorem gvmGUnif_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    gvmGUnif r δ κ = gvmG r δ κ (uniformSpectralDensity 1) := by
  rfl

/-- Uniform-reference `H_r^{(k)}(δ, κ) = H_r^{(k)}(δ, κ; u_1)`. -/
noncomputable def gvmHUnif {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) : ℝ :=
  gvmH r δ κ (uniformSpectralDensity 1)

theorem gvmHUnif_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    gvmHUnif r δ κ = gvmH r δ κ (uniformSpectralDensity 1) := by
  rfl

/-- Uniform-reference `A_r^{(k)}(δ, κ) = A_r^{(k)}(δ, κ; u_1)`. -/
noncomputable def gvmAUnif {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) : ℝ :=
  gvmA r δ κ (uniformSpectralDensity 1)

theorem gvmAUnif_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    gvmAUnif r δ κ = gvmA r δ κ (uniformSpectralDensity 1) := by
  rfl

/-- Uniform-reference `B_r^{(k)}(δ, κ) = B_r^{(k)}(δ, κ; u_1)`. -/
noncomputable def gvmBUnif {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) : ℝ :=
  gvmB r δ κ (uniformSpectralDensity 1)

theorem gvmBUnif_def {k : ℕ} (r : ℕ) (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    gvmBUnif r δ κ = gvmB r δ κ (uniformSpectralDensity 1) := by
  rfl

theorem gvmG_zero_pos {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) {g : ℝ → ℝ}
    (hg : IsCircularDensity g) : 0 < gvmG 0 δ κ g := by
  rw [gvmG_def]
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ θ, c ≤ Real.exp (gvmExponent δ κ θ) := by
    refine ⟨Real.exp (-∑ j : Fin k, |κ j|), Real.exp_pos _, fun θ => Real.exp_le_exp.2 ?_⟩
    rw [gvmExponent_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcos : -1 ≤ Real.cos (((j.1 : ℝ) + 1) *
        (θ + if h : j.1 = 0 then 0 else δ ⟨j.1 - 1, by omega⟩)) := Real.neg_one_le_cos _
    have hcos1 : Real.cos (((j.1 : ℝ) + 1) *
        (θ + if h : j.1 = 0 then 0 else δ ⟨j.1 - 1, by omega⟩)) ≤ 1 := Real.cos_le_one _
    rcases le_total 0 (κ j) with hκ | hκ
    · rw [abs_of_nonneg hκ]; nlinarith
    · rw [abs_of_nonpos hκ]; nlinarith
  obtain ⟨c, hc_pos, hc⟩ := hbound
  have hg_int : IntervalIntegrable g volume 0 (2 * π) := hg.intervalIntegrable_zero_two_pi
  have hexp_int : IntervalIntegrable (fun θ => Real.exp (gvmExponent δ κ θ) * g θ)
      volume 0 (2 * π) :=
    hg_int.continuousOn_mul (Real.continuous_exp.comp (continuous_gvmExponent δ κ)).continuousOn
  have hle : ∫ θ in (0 : ℝ)..2 * π, c * g θ ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.cos ((0 : ℕ) * θ) * Real.exp (gvmExponent δ κ θ) * g θ := by
    refine intervalIntegral.integral_mono_on (by positivity) (hg_int.const_mul c)
      (by simpa using hexp_int) fun θ _ => ?_
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (hc θ) (hg.nonneg θ)
  have hpos : 0 < ∫ θ in (0 : ℝ)..2 * π, c * g θ := by
    rw [intervalIntegral.integral_const_mul, hg.integral_zero_two_pi, one_pow, mul_one]
    exact hc_pos
  exact lt_of_lt_of_le hpos hle

theorem gvmGUnif_zero_pos {k : ℕ} (δ : Fin (k - 1) → ℝ) (κ : Fin k → ℝ) :
    0 < gvmGUnif 0 δ κ :=
  gvmG_zero_pos δ κ (isSpectralDensity_uniform zero_lt_one)

/-- For `k = 1`, `G_r^{(1)}(κ) = I_r(κ)` (`arxiv.tex:661-662`). -/
theorem gvmGUnif_one_eq_besselI (r : ℕ) (δ : Fin 0 → ℝ) (κ : Fin 1 → ℝ) :
    gvmGUnif r δ κ = Real.besselI r (κ 0) := by
  rw [gvmGUnif_def, gvmG_def]
  have hexp : ∀ θ, gvmExponent δ κ θ = κ 0 * Real.cos θ := fun θ => by
    simp [gvmExponent_def]
  simp_rw [hexp, uniformSpectralDensity_apply, one_pow]
  have hper : Function.Periodic
      (fun θ => Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) (2 * π) := fun θ => by
    dsimp only
    have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
    rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  have hmul : (∫ θ in (0 : ℝ)..2 * π,
        Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) * (1 / (2 * π))) =
      (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  rw [hmul, hshift]
  have hcomm : (∫ θ in -π..π, Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) =
      ∫ θ in -π..π, Real.exp (κ 0 * Real.cos θ) * Real.cos ((r : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [hcomm, Real.integral_exp_mul_cos_mul_cos (κ 0) r]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- For `k = 1`, `H_r^{(1)}(κ) = 0` (`arxiv.tex:845`). -/
theorem gvmHUnif_one_eq_zero (r : ℕ) (δ : Fin 0 → ℝ) (κ : Fin 1 → ℝ) :
    gvmHUnif r δ κ = 0 := by
  rw [gvmHUnif_def, gvmH_def]
  have hexp : ∀ θ, gvmExponent δ κ θ = κ 0 * Real.cos θ := fun θ => by
    simp [gvmExponent_def]
  simp_rw [hexp, uniformSpectralDensity_apply, one_pow]
  have hper : Function.Periodic
      (fun θ => Real.sin ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) * (1 / (2 * π)))
      (2 * π) := fun θ => by
    dsimp only
    have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
    rw [h1, Real.sin_add_nat_mul_two_pi, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun θ => Real.sin ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) * (1 / (2 * π)))
    (a := -π) (b := π)
  simp only [neg_neg, mul_neg, Real.sin_neg, Real.cos_neg, neg_mul,
    intervalIntegral.integral_neg] at hneg
  linarith

theorem gvmAUnif_one_eq_div (r : ℕ) (δ : Fin 0 → ℝ) (κ : Fin 1 → ℝ) :
    gvmAUnif r δ κ = Real.besselI r (κ 0) / Real.besselI 0 (κ 0) := by
  rw [gvmAUnif_def, gvmA_def, ← gvmGUnif_def, ← gvmGUnif_def,
    gvmGUnif_one_eq_besselI, gvmGUnif_one_eq_besselI]
  simp

theorem gvmBUnif_one_eq_zero (r : ℕ) (δ : Fin 0 → ℝ) (κ : Fin 1 → ℝ) :
    gvmBUnif r δ κ = 0 := by
  rw [gvmBUnif_def, gvmB_def, ← gvmHUnif_def, gvmHUnif_one_eq_zero, zero_div]

/-- The `GvM_k` circular density `f_1^{(k)}(θ | μ, κ)` (`arxiv.tex:266-271`, eq. `e94`). -/
noncomputable def gvmCircularDensity {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) : ℝ :=
  (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ *
    Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))

/-- Unfolding lemma for `gvmCircularDensity`. -/
theorem gvmCircularDensity_def {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmCircularDensity μ κ θ =
      (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ *
        Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) := by
  rfl

/-- The `GvM_k` spectral density `f_σ^{(k)} = σ^2 f_1^{(k)}` (`arxiv.tex:319`). -/
noncomputable def gvmSpectralDensity (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) : ℝ :=
  σ ^ 2 * gvmCircularDensity μ κ θ

/-- Unfolding lemma for `gvmSpectralDensity`. -/
theorem gvmSpectralDensity_def (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmSpectralDensity σ μ κ θ = σ ^ 2 * gvmCircularDensity μ κ θ := by
  rfl

/-- The `GvM_k` spectral distribution function `F_σ^{(k)}(θ) = ∫_{-π}^θ f_σ^{(k)}(α) dα`
(`arxiv.tex:225-228, 1327-1328`). -/
noncomputable def gvmSpectralDF (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) : ℝ :=
  ∫ α in -π..θ, gvmSpectralDensity σ μ κ α

/-- Unfolding lemma for `gvmSpectralDF`. -/
theorem gvmSpectralDF_def (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmSpectralDF σ μ κ θ = ∫ α in -π..θ, gvmSpectralDensity σ μ κ α := by
  rfl

theorem gvmCircularDensity_pos {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    0 < gvmCircularDensity μ κ θ := by
  rw [gvmCircularDensity_def]
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  positivity

theorem continuous_gvmCircularDensity {k : ℕ} (μ κ : Fin k → ℝ) :
    Continuous (gvmCircularDensity μ κ) := by
  unfold gvmCircularDensity
  fun_prop

theorem periodic_gvmCircularDensity {k : ℕ} (μ κ : Fin k → ℝ) :
    Function.Periodic (gvmCircularDensity μ κ) (2 * π) := fun θ => by
  rw [gvmCircularDensity_def, gvmCircularDensity_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have harg : ((j.1 : ℝ) + 1) * (θ + 2 * π - μ j) =
      ((j.1 : ℝ) + 1) * (θ - μ j) + ((j.1 + 1 : ℕ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

theorem isCircularDensity_gvmCircularDensity {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) :
    IsCircularDensity (gvmCircularDensity μ κ) := by
  refine ⟨zero_lt_one, periodic_gvmCircularDensity μ κ,
    (continuous_gvmCircularDensity μ κ).measurable,
    fun θ => le_of_lt (gvmCircularDensity_pos μ κ θ), ?_⟩
  rw [one_pow]
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  have hstep :
      (∫ θ in -π..π, gvmCircularDensity μ κ θ) =
        (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ *
          ∫ θ in -π..π, Real.exp (gvmExponent (gvmDelta μ) κ (θ - μ ⟨0, by omega⟩)) := by
    simp_rw [gvmCircularDensity_def, ← gvmExponent_gvmDelta_sub hk μ κ]
    rw [intervalIntegral.integral_const_mul]
  rw [hstep]
  have hper : Function.Periodic (fun θ => Real.exp (gvmExponent (gvmDelta μ) κ θ)) (2 * π) :=
    fun θ => by dsimp only; rw [periodic_gvmExponent]
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun θ => Real.exp (gvmExponent (gvmDelta μ) κ θ)) (d := μ ⟨0, by omega⟩)]
  have hshift := hper.intervalIntegral_add_eq (-π - μ ⟨0, by omega⟩) 0
  have h1 : -π - μ ⟨0, by omega⟩ + 2 * π = π - μ ⟨0, by omega⟩ := by ring
  have h2 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  rw [h1, h2] at hshift
  rw [hshift]
  have hG_eq : gvmGUnif 0 (gvmDelta μ) κ =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.exp (gvmExponent (gvmDelta μ) κ θ) := by
    rw [gvmGUnif_def, gvmG_def]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, uniformSpectralDensity_apply,
      one_pow, one_div]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [hG_eq]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hI : ∫ θ in (0 : ℝ)..2 * π, Real.exp (gvmExponent (gvmDelta μ) κ θ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hG_eq
    linarith
  field_simp [hpi, hI]

theorem isSpectralDensity_gvmSpectralDensity {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    IsSpectralDensity σ (gvmSpectralDensity σ μ κ) := by
  have h := (isCircularDensity_gvmCircularDensity hk μ κ).scale hσ
  have heq : (fun θ => σ ^ 2 * gvmCircularDensity μ κ θ) = gvmSpectralDensity σ μ κ :=
    funext fun θ => (gvmSpectralDensity_def σ μ κ θ).symm
  rwa [heq] at h

/-- Exact bridge between the `GvM_1` circular density `f_1^{(1)}` (`arxiv.tex:298-300`) and
`TauCeti.Probability.vonMisesPDFReal` (which is normalized with respect to `haarAddCircle`,
differing by `(2π)⁻¹`). -/
theorem gvmCircularDensity_one_eq_vonMisesPDFReal (μ κ : Fin 1 → ℝ) (θ : ℝ) :
    gvmCircularDensity μ κ θ =
      (2 * π)⁻¹ * TauCeti.Probability.vonMisesPDFReal (μ 0 : AddCircle (2 * π)) (κ 0)
        (θ : AddCircle (2 * π)) := by
  rw [gvmCircularDensity_def, TauCeti.Probability.vonMisesPDFReal_coe_coe]
  have hG : gvmGUnif 0 (gvmDelta μ) κ = Real.besselI 0 (κ 0) :=
    by simpa using gvmGUnif_one_eq_besselI 0 (gvmDelta μ) κ
  rw [hG]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  ring

/-- Repaired exponential tilt of `h_σ = σ^2 h_1` (`arxiv.tex:680-687`, eq. `e100`) using the
shifted reference density `θ ↦ h_1 (θ + μ_1)` in the normalizing constant `G_0^{(k)}`. -/
noncomputable def expTiltDensity (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ)
    (h₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
    Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) *
    (σ ^ 2 * h₁ θ)

/-- Unfolding lemma for `expTiltDensity`. -/
theorem expTiltDensity_def (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ)
    (h₁ : ℝ → ℝ) (θ : ℝ) :
    expTiltDensity σ hk μ κ h₁ θ =
      (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
        Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) *
        (σ ^ 2 * h₁ θ) := by
  rfl

/-- Literal (unshifted) exponential tilt as printed in `arxiv.tex:680-687`, eq. `e100`, retained
solely to state and prove the counterexample for non-uniform reference densities. -/
noncomputable def expTiltDensityUnshifted (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ)
    (h₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (gvmG 0 (gvmDelta μ) κ h₁)⁻¹ *
    Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) *
    (σ ^ 2 * h₁ θ)

/-- Unfolding lemma for `expTiltDensityUnshifted`. -/
theorem expTiltDensityUnshifted_def (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ)
    (h₁ : ℝ → ℝ) (θ : ℝ) :
    expTiltDensityUnshifted σ μ κ h₁ θ =
      (gvmG 0 (gvmDelta μ) κ h₁)⁻¹ *
        Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))) *
        (σ ^ 2 * h₁ θ) := by
  rfl

theorem isCircularDensity_shift {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) (a : ℝ) :
    IsCircularDensity (fun u => h₁ (u + a)) := by
  refine ⟨zero_lt_one, fun u => by
      dsimp only
      have := hh.periodic (u + a)
      simpa [add_assoc, add_comm a (2 * π)] using this,
    hh.measurable.comp (measurable_id.add_const a),
    fun u => hh.nonneg (u + a), ?_⟩
  rw [intervalIntegral.integral_comp_add_right]
  have hshift := hh.periodic.intervalIntegral_add_eq (-π + a) (-π)
  have h1 : -π + a + 2 * π = π + a := by ring
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  rw [hshift, hh.integral_eq]

theorem isSpectralDensity_expTiltDensity {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {h₁ : ℝ → ℝ} (hh : IsCircularDensity h₁) :
    IsSpectralDensity σ (expTiltDensity σ hk μ κ h₁) := by
  have hh_shift : IsCircularDensity (fun u => h₁ (u + μ ⟨0, by omega⟩)) :=
    isCircularDensity_shift hh _
  have hG : 0 < gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) :=
    gvmG_zero_pos _ _ hh_shift
  refine ⟨hσ, fun θ => ?_, ?_, fun θ => ?_, ?_⟩
  · rw [expTiltDensity_def, expTiltDensity_def, hh.periodic θ]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have harg : ((j.1 : ℝ) + 1) * (θ + 2 * π - μ j) =
        ((j.1 : ℝ) + 1) * (θ - μ j) + ((j.1 + 1 : ℕ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · unfold expTiltDensity
    have hcont : Continuous (fun θ : ℝ =>
        (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
          Real.exp (∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) := by
      fun_prop
    exact hcont.measurable.mul (hh.measurable.const_mul _)
  · rw [expTiltDensity_def]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (le_of_lt hG)) (le_of_lt (Real.exp_pos _)))
      (mul_nonneg (sq_nonneg σ) (hh.nonneg θ))
  · have hrew : (∫ θ in -π..π, expTiltDensity σ hk μ κ h₁ θ) =
        σ ^ 2 * (gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)))⁻¹ *
          ∫ θ in -π..π,
            Real.exp (gvmExponent (gvmDelta μ) κ (θ - μ ⟨0, by omega⟩)) * h₁ θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [expTiltDensity_def, ← gvmExponent_gvmDelta_sub hk μ κ]
      ring
    rw [hrew]
    have hsub :
        (∫ θ in -π..π,
            Real.exp (gvmExponent (gvmDelta μ) κ (θ - μ ⟨0, by omega⟩)) * h₁ θ) =
          ∫ u in (-π - μ ⟨0, by omega⟩)..(π - μ ⟨0, by omega⟩),
            Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁ (u + μ ⟨0, by omega⟩) := by
      have := intervalIntegral.integral_comp_sub_right
        (f := fun u => Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁ (u + μ ⟨0, by omega⟩))
        (a := -π) (b := π) (d := μ ⟨0, by omega⟩)
      simpa [sub_add_cancel] using this
    rw [hsub]
    have hper : Function.Periodic
        (fun u => Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁ (u + μ ⟨0, by omega⟩))
        (2 * π) := fun u => by
      dsimp only
      have h1 : h₁ (u + 2 * π + μ ⟨0, by omega⟩) = h₁ (u + μ ⟨0, by omega⟩) := by
        simpa [add_assoc, add_comm (2 * π)] using hh.periodic (u + μ ⟨0, by omega⟩)
      rw [periodic_gvmExponent, h1]
    have hshift := hper.intervalIntegral_add_eq (-π - μ ⟨0, by omega⟩) 0
    have h1 : -π - μ ⟨0, by omega⟩ + 2 * π = π - μ ⟨0, by omega⟩ := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
    rw [h1, h2] at hshift
    rw [hshift]
    have hG_eq : gvmG 0 (gvmDelta μ) κ (fun u => h₁ (u + μ ⟨0, by omega⟩)) =
        ∫ u in (0 : ℝ)..2 * π,
          Real.exp (gvmExponent (gvmDelta μ) κ u) * h₁ (u + μ ⟨0, by omega⟩) := by
      rw [gvmG_def]
      simp
    rw [← hG_eq, mul_assoc, inv_mul_cancel₀ (ne_of_gt hG), mul_one]

theorem expTiltDensity_uniform (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) (θ : ℝ) :
    expTiltDensity σ hk μ κ (uniformSpectralDensity 1) θ = gvmSpectralDensity σ μ κ θ := by
  have hu : (fun u : ℝ => uniformSpectralDensity 1 (u + μ ⟨0, by omega⟩)) =
      uniformSpectralDensity 1 := funext fun _ => rfl
  rw [expTiltDensity_def, hu, gvmSpectralDensity_def, gvmCircularDensity_def, ← gvmGUnif_def]
  simp only [uniformSpectralDensity_apply, one_pow]
  ring

end Papers.arxiv_2101_08529
