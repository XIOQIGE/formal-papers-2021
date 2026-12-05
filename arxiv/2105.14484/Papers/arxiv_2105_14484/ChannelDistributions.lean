module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Li Wang, Yusha Liu,
   Lu Gan, Lajos Hanzo, "Joint Training of the Superimposed Direct and Reflected Links in
   Reconfigurable Intelligent Surface Assisted Multiuser Communications", arXiv:2105.14484 (v1),
   https://arxiv.org/abs/2105.14484. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Channel Distributions and Random Training Gain Coefficient

Probability distributions, rotational symmetries, order-statistic reductions, and closed-form
trigonometric expectations for the random RIS channel training analysis:

1. **Scaled complex Gaussian channels**: `scaledComplexGaussianMeasure ρ` (`CN(0, ρ ^ 2)`), its
   1-dimensional `properComplexGaussianMeasure` identification, first and second modulus moments,
   mean zero, and rotation/conjugation invariance.
2. **Uniform unit-phase variables**: `unitPhaseMeasure` on `‖φ‖ = 1` as the pushforward of
   `uniformMeasure 0 (2 * π)` under `θ ↦ exp (I * θ)`, rotation and conjugation invariance,
   cosine reduction to `uniformMeasure 0 1`, and maximum real-part reduction to `betaMeasure 1 Q`.
3. **Random training gain coefficient**: `randomTrainingGainCoeff Q` (`g(Q)`), two-step
   integration-by-parts recurrence on `betaMeasure 1 Q`, evaluations for `Q = 1, ..., 6`,
   bounds `0 ≤ g(Q) < 1` (`0 < g(Q)` for `Q ≥ 2`), `iIndepFun`/`HasLaw` expectation formulas,
   and sine antisymmetry `integral_sin_arg_max_re_eq_zero`.

## Main declarations

- `scaledComplexGaussianMeasure`, `integrable_id_scaledComplexGaussianMeasure`,
  `scaledComplexGaussianMeasure_eq_map_properComplexGaussianMeasure`,
  `integral_norm_sq_scaledComplexGaussianMeasure`, `integral_norm_stdComplexGaussianMeasure`,
  `integral_norm_scaledComplexGaussianMeasure`, `integral_id_scaledComplexGaussianMeasure`,
  `map_mul_scaledComplexGaussianMeasure`, `map_star_scaledComplexGaussianMeasure`,
  `ae_ne_zero_scaledComplexGaussianMeasure`.
- `unitPhaseMeasure`, `ae_norm_eq_one_unitPhaseMeasure`, `integral_id_unitPhaseMeasure`,
  `integral_norm_sq_unitPhaseMeasure`, `map_mul_unitPhaseMeasure`, `map_star_unitPhaseMeasure`,
  `map_mul_star_unitPhaseMeasure`, `map_re_unitPhaseMeasure`, `map_max_re_unitPhaseMeasure`.
- `randomTrainingCoeffWeight`, `randomTrainingGainCoeff`, `nat_ceil_sub_one_div_two`,
  `randomTrainingGainCoeff_add_two`, `integral_betaMeasure_one_cos_pi`,
  `integral_max_re_pi_unitPhaseMeasure`, `integral_max_re_star_mul_iid_unitPhaseMeasure`,
  `randomTrainingGainCoeff_nonneg`, `randomTrainingGainCoeff_lt_one`,
  `randomTrainingGainCoeff_pos`, `argMaxRe`, `integral_sin_arg_max_re_eq_zero`,
  `integral_im_star_mul_argMaxRe_iid_eq_zero`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2105.14484v1`):
  - `eq4-9`: `unitPhaseMeasure`.
  - `eq4-12`: `randomTrainingCoeffWeight` (`f(a)`) and `randomTrainingGainCoeff` (`g(Q)`).
  - `eq4-16`..`eq4-20`: `map_max_re_unitPhaseMeasure`, `randomTrainingGainCoeff_one`..`six`,
    `integral_betaMeasure_one_cos_pi`, `integral_max_re_pi_unitPhaseMeasure`.
  - `eq4-21`: `integral_norm_sq_scaledComplexGaussianMeasure`,
    `integral_norm_scaledComplexGaussianMeasure`.
  - `eq4-25`, `eq4-27`: `argMaxRe`, `integral_sin_arg_max_re_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_14484

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Scaled Complex Gaussian Channels -/

/-- Circularly symmetric complex Gaussian distribution with variance `ρ ^ 2`. -/
def scaledComplexGaussianMeasure (ρ : ℝ) : Measure ℂ :=
  stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ρ : ℂ) * z)

/-- Unfolding formula for `scaledComplexGaussianMeasure`. -/
theorem scaledComplexGaussianMeasure_def (ρ : ℝ) :
    scaledComplexGaussianMeasure ρ =
      stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ρ : ℂ) * z) := by rfl

/-- `scaledComplexGaussianMeasure ρ` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_scaledComplexGaussianMeasure (ρ : ℝ) :
    IsProbabilityMeasure (scaledComplexGaussianMeasure ρ) := by
  rw [scaledComplexGaussianMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- At unit scale `ρ = 1`, `scaledComplexGaussianMeasure 1` equals `stdComplexGaussianMeasure`. -/
@[simp, grind =]
theorem scaledComplexGaussianMeasure_one :
    scaledComplexGaussianMeasure 1 = stdComplexGaussianMeasure := by
  rw [scaledComplexGaussianMeasure_def]; simp

/-- At zero scale `ρ = 0`, `scaledComplexGaussianMeasure 0` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem scaledComplexGaussianMeasure_zero :
    scaledComplexGaussianMeasure 0 = Measure.dirac 0 := by
  rw [scaledComplexGaussianMeasure_def]
  simp only [Complex.ofReal_zero, zero_mul]
  rw [Measure.map_const]; simp

/-- Equivalence between `scaledComplexGaussianMeasure ρ` and the 1-dimensional proper complex
Gaussian law with mean `0` and variance `ρ ^ 2`. -/
theorem scaledComplexGaussianMeasure_eq_map_properComplexGaussianMeasure (ρ : ℝ) :
    scaledComplexGaussianMeasure ρ =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (fun _ _ ↦ ((ρ ^ 2 : ℝ) : ℂ))).map (fun w ↦ w 0) := by
  let L : Matrix (Fin 1) (Fin 1) ℂ := (ρ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hL : L * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Lᴴ = fun _ _ ↦ ((ρ ^ 2 : ℝ) : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [L, sq]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one L 0
  rw [hL, Matrix.mulVec_zero, add_zero] at haff
  have hmap := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ ν.map (fun w ↦ w 0)) haff
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rw [scaledComplexGaussianMeasure_def, stdComplexGaussianMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop), ← hmap]
  congr 1; funext w; simp [L, Matrix.smul_mulVec]

/-- Rotation invariance: multiplying by a unit complex number preserves
`scaledComplexGaussianMeasure`. -/
theorem map_mul_scaledComplexGaussianMeasure (ρ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    (scaledComplexGaussianMeasure ρ).map (fun z : ℂ ↦ u * z) =
      scaledComplexGaussianMeasure ρ := by
  have hrot := TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
    (1 : Matrix (Fin 1) (Fin 1) ℂ) hu
  have hstd : stdComplexGaussianMeasure.map (fun z : ℂ ↦ u * z) = stdComplexGaussianMeasure := by
    rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    nth_rw 2 [← hrot]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [scaledComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  nth_rw 2 [← hstd]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; simp only [Function.comp_apply]; ring

/-- Negating the scale parameter leaves `scaledComplexGaussianMeasure` unchanged. -/
@[simp, grind =]
theorem scaledComplexGaussianMeasure_neg (ρ : ℝ) :
    scaledComplexGaussianMeasure (-ρ) = scaledComplexGaussianMeasure ρ := by
  have hneg : (fun z : ℂ ↦ ((-ρ : ℝ) : ℂ) * z) =
      (fun z : ℂ ↦ (-1 : ℂ) * z) ∘ (fun z : ℂ ↦ (ρ : ℂ) * z) := by
    funext z; simp [Complex.ofReal_neg]
  rw [scaledComplexGaussianMeasure_def, hneg, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← scaledComplexGaussianMeasure_def]
  exact map_mul_scaledComplexGaussianMeasure ρ (u := -1) (by simp)

private lemma map_star_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map star = stdComplexGaussianMeasure := by
  apply MeasurableEquiv.map_measurableEquiv_injective Complex.measurableEquivRealProd
  have he : (⇑Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) = fun z ↦ (z.re, z.im) := by
    funext z; exact Complex.measurableEquivRealProd_apply z
  have hcomp : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) ∘ star =
      Prod.map id (fun x : ℝ ↦ -x) ∘ Complex.measurableEquivRealProd := by
    funext z; simp [Complex.measurableEquivRealProd_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), he, map_re_im_stdComplexGaussianMeasure,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  simp [ProbabilityTheory.gaussianReal_map_neg]

/-- Conjugation invariance: `star` preserves `scaledComplexGaussianMeasure ρ`. -/
theorem map_star_scaledComplexGaussianMeasure (ρ : ℝ) :
    (scaledComplexGaussianMeasure ρ).map star = scaledComplexGaussianMeasure ρ := by
  rw [scaledComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (star : ℂ → ℂ) ∘ (fun z : ℂ ↦ (ρ : ℂ) * z) =
      (fun z : ℂ ↦ (ρ : ℂ) * z) ∘ star := by funext z; simp [Complex.conj_ofReal]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_star_stdComplexGaussianMeasure]

/-- The identity map on `ℂ` is integrable against `scaledComplexGaussianMeasure ρ`. -/
theorem integrable_id_scaledComplexGaussianMeasure (ρ : ℝ) :
    Integrable (fun z : ℂ ↦ z) (scaledComplexGaussianMeasure ρ) := by
  have h0 := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 1 (by simp)).integrable le_rfl
  have hf : AEStronglyMeasurable (fun z : ℂ ↦ z) stdComplexGaussianMeasure :=
    aestronglyMeasurable_id
  have hg : AEMeasurable (fun w : Fin 1 → ℂ ↦ w 0)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    (continuous_apply 0).measurable.aemeasurable
  rw [stdComplexGaussianMeasure_def] at hf
  have h1 : Integrable (fun z : ℂ ↦ z) stdComplexGaussianMeasure := by
    rw [stdComplexGaussianMeasure_def, integrable_map_measure hf hg]; exact h0
  rw [scaledComplexGaussianMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using h1.const_mul (ρ : ℂ)

/-- Mean zero for `scaledComplexGaussianMeasure ρ`. -/
@[simp, grind =]
theorem integral_id_scaledComplexGaussianMeasure (ρ : ℝ) :
    ∫ z : ℂ, z ∂scaledComplexGaussianMeasure ρ = 0 := by
  have heq : ∫ z : ℂ, z ∂scaledComplexGaussianMeasure ρ =
      ∫ z : ℂ, (-1 : ℂ) * z ∂scaledComplexGaussianMeasure ρ := by
    conv_lhs => rw [← map_mul_scaledComplexGaussianMeasure ρ (u := -1) (by simp)]
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [integral_const_mul] at heq
  have h2 : (2 : ℂ) * ∫ z : ℂ, z ∂scaledComplexGaussianMeasure ρ = 0 := by
    rw [two_mul]; nth_rw 2 [heq]; ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Squared modulus is integrable against `scaledComplexGaussianMeasure ρ`. -/
theorem integrable_norm_sq_scaledComplexGaussianMeasure (ρ : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (scaledComplexGaussianMeasure ρ) := by
  have h0 : Integrable (fun w : Fin 1 → ℂ ↦ ‖w 0‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) := by
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
  have hf : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure := by fun_prop
  have hg : AEMeasurable (fun w : Fin 1 → ℂ ↦ w 0)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    (continuous_apply 0).measurable.aemeasurable
  rw [stdComplexGaussianMeasure_def] at hf
  have h1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure := by
    rw [stdComplexGaussianMeasure_def, integrable_map_measure hf hg]; exact h0
  rw [scaledComplexGaussianMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    using h1.const_mul (ρ ^ 2)

/-- Second moment of `scaledComplexGaussianMeasure ρ`: `∫ z, ‖z‖ ^ 2 ∂... = ρ ^ 2`. -/
@[simp, grind =]
theorem integral_norm_sq_scaledComplexGaussianMeasure (ρ : ℝ) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂scaledComplexGaussianMeasure ρ = ρ ^ 2 := by
  rw [scaledComplexGaussianMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hsq : (fun z : ℂ ↦ ‖(ρ : ℂ) * z‖ ^ 2) = fun z ↦ ρ ^ 2 * ‖z‖ ^ 2 := by
    funext z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsq, integral_const_mul, integral_norm_sq_stdComplexGaussianMeasure, mul_one]

private lemma map_norm_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map norm = rayleighMeasure (Real.sqrt (1 / 2)) := by
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hchi := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0 (by simp)
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at hchi
  rw [← rayleighMeasure_eq_chiMeasure (Real.sqrt_pos.2 (by norm_num))] at hchi
  simpa [Function.comp_def] using hchi

/-- Modulus is integrable against `stdComplexGaussianMeasure`. -/
theorem integrable_norm_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ ‖z‖) stdComplexGaussianMeasure := by
  rw [show (fun z : ℂ ↦ ‖z‖) = id ∘ norm from rfl,
    ← integrable_map_measure (by fun_prop : AEStronglyMeasurable id _) (by fun_prop),
    map_norm_stdComplexGaussianMeasure, show (id : ℝ → ℝ) = fun x ↦ x from rfl]
  simpa only [pow_one] using integrable_pow_rayleighMeasure (Real.sqrt (1 / 2)) 1

/-- Mean modulus of `stdComplexGaussianMeasure`: `∫ z, ‖z‖ ∂... = √π / 2`. -/
theorem integral_norm_stdComplexGaussianMeasure :
    ∫ z : ℂ, ‖z‖ ∂stdComplexGaussianMeasure = Real.sqrt Real.pi / 2 := by
  have h := integral_map (μ := stdComplexGaussianMeasure) (φ := norm) (f := id)
    (by fun_prop) (by fun_prop)
  simp only [id_eq] at h
  rw [map_norm_stdComplexGaussianMeasure,
    integral_id_rayleighMeasure (Real.sqrt_pos.2 (by norm_num))] at h
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 2 ^ 2 by ring,
      Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq (by norm_num)]
  exact h.symm.trans hsqrt

/-- Modulus is integrable against `scaledComplexGaussianMeasure ρ`. -/
theorem integrable_norm_scaledComplexGaussianMeasure (ρ : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖) (scaledComplexGaussianMeasure ρ) := by
  rw [scaledComplexGaussianMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop),
    show ((fun z : ℂ ↦ ‖z‖) ∘ fun z : ℂ ↦ (ρ : ℂ) * z) = fun z ↦ |ρ| * ‖z‖ by
      funext z; rw [Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]]
  exact integrable_norm_stdComplexGaussianMeasure.const_mul |ρ|

/-- Mean modulus of `scaledComplexGaussianMeasure ρ`: `∫ z, ‖z‖ ∂... = (√π / 2) * |ρ|`. -/
theorem integral_norm_scaledComplexGaussianMeasure (ρ : ℝ) :
    ∫ z : ℂ, ‖z‖ ∂scaledComplexGaussianMeasure ρ = (Real.sqrt Real.pi / 2) * |ρ| := by
  rw [scaledComplexGaussianMeasure_def, integral_map (by fun_prop) (by fun_prop),
    show (fun z : ℂ ↦ ‖(ρ : ℂ) * z‖) = fun z ↦ |ρ| * ‖z‖ by
      funext z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs],
    integral_const_mul, integral_norm_stdComplexGaussianMeasure, mul_comm]

/-- A non-degenerate (`ρ ≠ 0`) scaled complex Gaussian variable is almost everywhere nonzero. -/
theorem ae_ne_zero_scaledComplexGaussianMeasure {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∀ᵐ z ∂scaledComplexGaussianMeasure ρ, z ≠ 0 := by
  have hae_exp : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    change ∀ᵐ x ∂gammaMeasure 1 1, 0 < x
    exact TauCeti.Probability.ae_pos_gammaMeasure 1 1
  rw [← map_norm_sq_stdComplexGaussianMeasure,
    ae_map_iff (by fun_prop) measurableSet_Ioi] at hae_exp
  rw [scaledComplexGaussianMeasure_def, ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  refine measure_mono_null (fun z hz ↦ ?_) hae_exp
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  simp [(mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hρ)]

/-! ### 2. Uniform Unit Phase Measure -/

/-- Uniform phase distribution on the complex unit circle. -/
def unitPhaseMeasure : Measure ℂ :=
  (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map
    (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))

/-- Unfolding formula for `unitPhaseMeasure`. -/
theorem unitPhaseMeasure_def :
    unitPhaseMeasure =
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by rfl

/-- `unitPhaseMeasure` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_unitPhaseMeasure : IsProbabilityMeasure unitPhaseMeasure := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  rw [unitPhaseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- A sample from `unitPhaseMeasure` has unit modulus almost surely. -/
theorem ae_norm_eq_one_unitPhaseMeasure :
    ∀ᵐ φ ∂unitPhaseMeasure, ‖φ‖ = 1 := by
  rw [unitPhaseMeasure_def,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact Filter.Eventually.of_forall fun θ ↦ by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- The identity map on `ℂ` is integrable against `unitPhaseMeasure`. -/
theorem integrable_id_unitPhaseMeasure :
    Integrable (fun φ : ℂ ↦ φ) unitPhaseMeasure := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with φ hφ; simp [hφ]

/-- Mean zero for `unitPhaseMeasure`. -/
@[simp, grind =]
theorem integral_id_unitPhaseMeasure :
    ∫ φ : ℂ, φ ∂unitPhaseMeasure = 0 := by
  rw [unitPhaseMeasure_def, integral_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (t : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    refine (((Complex.hasDerivAt_exp (Complex.I * (θ : ℂ))).comp θ h1).const_mul
      (-Complex.I)).congr_deriv ?_
    calc -Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)
        = -(Complex.I * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
      _ = Complex.exp (Complex.I * (θ : ℂ)) := by simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I]
  simp

/-- Squared modulus is integrable against `unitPhaseMeasure`. -/
theorem integrable_norm_sq_unitPhaseMeasure :
    Integrable (fun φ : ℂ ↦ ‖φ‖ ^ 2) unitPhaseMeasure := by
  refine (integrable_const (1 : ℝ)).congr ?_
  filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with φ hφ; simp [hφ]

/-- Mean squared modulus of `unitPhaseMeasure` is `1`. -/
@[simp, grind =]
theorem integral_norm_sq_unitPhaseMeasure :
    ∫ φ : ℂ, ‖φ‖ ^ 2 ∂unitPhaseMeasure = 1 := by
  have hae : (fun φ : ℂ ↦ ‖φ‖ ^ 2) =ᵐ[unitPhaseMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with φ hφ; simp [hφ]
  rw [integral_congr_ae hae]; simp

private lemma eq_of_integral_indicator_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Set α, MeasurableSet s →
      ∫ x, s.indicator (1 : α → ℝ) x ∂μ = ∫ x, s.indicator (1 : α → ℝ) x ∂ν) :
    μ = ν := by
  ext s hs
  have hreal : μ.real s = ν.real s := by simpa only [integral_indicator_one hs] using h s hs
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← ENNReal.ofReal_toReal (measure_ne_top ν s), ← measureReal_def, ← measureReal_def, hreal]

private lemma periodic_unitCircle :
    Function.Periodic (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) (2 * Real.pi) := by
  intro θ
  have hexp : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
  simpa only [hexp] using Complex.exp_periodic (Complex.I * (θ : ℂ))

private lemma map_unitPhaseMeasure_eq_self {f : ℂ → ℂ} (hf : Measurable f) (g : ℝ → ℝ)
    (hfg : ∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (g θ : ℂ)))
    (hint : ∀ F : ℝ → ℝ, Function.Periodic F (2 * Real.pi) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (g θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) :
    unitPhaseMeasure.map f = unitPhaseMeasure := by
  refine eq_of_integral_indicator_one fun s hs ↦ ?_
  have hind_meas : Measurable (s.indicator (1 : ℂ → ℝ)) := measurable_const.indicator hs
  rw [unitPhaseMeasure_def, Measure.map_map hf (by fun_prop),
    integral_map (by fun_prop) hind_meas.aestronglyMeasurable,
    integral_map (by fun_prop) hind_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le]
  simp_rw [Function.comp_apply, hfg]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ s.indicator (1 : ℂ → ℝ) (Complex.exp (Complex.I * (θ : ℂ))))
      (2 * Real.pi) := fun θ ↦ congrArg (s.indicator 1) (periodic_unitCircle θ)
  rw [hint _ hper]

/-- Rotation invariance: multiplying by a unit complex number preserves `unitPhaseMeasure`. -/
theorem map_mul_unitPhaseMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    unitPhaseMeasure.map (fun φ : ℂ ↦ u * φ) = unitPhaseMeasure := by
  obtain ⟨α, rfl⟩ := (Complex.norm_eq_one_iff u).mp hu
  refine map_unitPhaseMeasure_eq_self (by fun_prop) (fun θ ↦ θ + α) (fun θ ↦ ?_)
    (fun F hper ↦ ?_)
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [intervalIntegral.integral_comp_add_right F α, zero_add, add_comm (2 * Real.pi) α,
      hper.intervalIntegral_add_eq α 0, zero_add]

/-- Conjugation invariance: `star` preserves `unitPhaseMeasure`. -/
theorem map_star_unitPhaseMeasure :
    unitPhaseMeasure.map star = unitPhaseMeasure := by
  refine map_unitPhaseMeasure_eq_self (by fun_prop) (fun θ ↦ -θ) (fun θ ↦ ?_) (fun F hper ↦ ?_)
  · rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  · rw [intervalIntegral.integral_comp_neg F, show -(0 : ℝ) = -(2 * Real.pi) + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0, zero_add]

/-- Conjugation followed by unit rotation preserves `unitPhaseMeasure`. -/
theorem map_mul_star_unitPhaseMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    unitPhaseMeasure.map (fun φ : ℂ ↦ star φ * u) = unitPhaseMeasure := by
  have hcomp : (fun φ : ℂ ↦ star φ * u) = (fun ψ : ℂ ↦ u * ψ) ∘ star := by
    funext φ; simp [mul_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_star_unitPhaseMeasure, map_mul_unitPhaseMeasure hu]

/-- Cosine symmetry: `φ.re` under `unitPhaseMeasure` matches `cos (π * u)` under
`uniformMeasure 0 1`. -/
theorem map_re_unitPhaseMeasure :
    unitPhaseMeasure.map (fun φ : ℂ ↦ φ.re) =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ Real.cos (Real.pi * u)) := by
  refine eq_of_integral_indicator_one fun s hs ↦ ?_
  have hind_meas : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hs
  have hint_cos : ∀ a b : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ s.indicator (1 : ℝ → ℝ) (Real.cos θ)) volume a b := by
    intro a b
    have hm : AEStronglyMeasurable (fun θ : ℝ ↦ s.indicator (1 : ℝ → ℝ) (Real.cos θ))
        (volume.restrict (Set.uIcc a b)) :=
      (hind_meas.comp Real.continuous_cos.measurable).aestronglyMeasurable
    exact (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hm 1
      (Filter.Eventually.of_forall fun θ ↦ by
        by_cases hmem : Real.cos θ ∈ s <;> simp [hmem])).intervalIntegrable
  rw [unitPhaseMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) hind_meas.aestronglyMeasurable,
    integral_map (by fun_prop) hind_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  have hre (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [Function.comp_apply, hre]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_cos 0 Real.pi) (hint_cos Real.pi (2 * Real.pi))]
  have hsub : ∫ θ in Real.pi..(2 * Real.pi), s.indicator (1 : ℝ → ℝ) (Real.cos θ) =
      ∫ t in (0 : ℝ)..Real.pi, s.indicator (1 : ℝ → ℝ) (Real.cos t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ s.indicator (1 : ℝ → ℝ) (Real.cos t)) (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    simpa [Real.cos_two_pi_sub] using hcomp.symm
  rw [hsub, ← two_mul, intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ s.indicator (1 : ℝ → ℝ) (Real.cos θ)) Real.pi_ne_zero (a := 0) (b := 1)]
  simp only [mul_zero, mul_one, smul_eq_mul, sub_zero, inv_one]
  field_simp [Real.pi_ne_zero]

private lemma measurable_sup_re {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun x : Fin Q → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ x) := by
  have haux : ∀ {s : Finset (Fin Q)} (hs : s.Nonempty),
      Measurable (fun x : Fin Q → ℝ ↦ s.sup' hs x) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp only [Finset.sup'_singleton]; exact measurable_pi_apply a
    | cons a s ha hs ih => simp_rw [Finset.sup'_cons hs]; exact (measurable_pi_apply a).max ih
  exact haux ⟨⟨0, hQ⟩, Finset.mem_univ _⟩

/-- For `1 ≤ Q`, the maximum real part of `Q` i.i.d. `unitPhaseMeasure` samples has the same law
as `Real.cos (Real.pi * x)` for `x ~ betaMeasure 1 Q`. -/
theorem map_max_re_unitPhaseMeasure (Q : ℕ) (hQ : 1 ≤ Q) :
    (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure).map
        (fun φ ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)) =
      (betaMeasure 1 (Q : ℝ)).map (fun x : ℝ ↦ Real.cos (Real.pi * x)) := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let supFn : (Fin Q → ℝ) → ℝ := fun x ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ x
  have hsup_meas : Measurable supFn := measurable_sup_re hQ
  have hpi_re : (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure).map (fun φ q ↦ (φ q).re) =
      (Measure.pi fun _ : Fin Q ↦ U).map (fun u q ↦ Real.cos (Real.pi * u q)) := by
    rw [Measure.pi_map_pi (f := fun _ (φ : ℂ) ↦ φ.re) (fun _ ↦ by fun_prop),
      Measure.pi_map_pi (f := fun _ (u : ℝ) ↦ Real.cos (Real.pi * u)) (fun _ ↦ by fun_prop)]
    congr 1; funext q; exact map_re_unitPhaseMeasure
  have hmap_sup := congrArg (fun ν : Measure (Fin Q → ℝ) ↦ ν.map supFn) hpi_re
  rw [Measure.map_map hsup_meas (by fun_prop),
    Measure.map_map hsup_meas (by fun_prop)] at hmap_sup
  have hae_U : ∀ᵐ u ∂(Measure.pi fun _ : Fin Q ↦ U), ∀ q : Fin Q, u q ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun q ↦ (Measure.tendsto_eval_ae_ae (i := q)).eventually ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact ⟨hx.1.le, hx.2⟩
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.cos (Real.pi * x)) (Set.Icc 0 1) := by
    intro a ha b hb hab
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg Real.pi_pos.le ha.1, mul_le_of_le_one_right Real.pi_pos.le ha.2⟩
      ⟨mul_nonneg Real.pi_pos.le hb.1, mul_le_of_le_one_right Real.pi_pos.le hb.2⟩
      (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
  have hsup_inf : ∀ᵐ u ∂(Measure.pi fun _ : Fin Q ↦ U),
      (supFn ∘ fun u q ↦ Real.cos (Real.pi * u q)) u =
        ((fun x : ℝ ↦ Real.cos (Real.pi * x)) ∘ TauCeti.orderStatistic ⟨0, hQ⟩) u := by
    filter_upwards [hae_U] with u hu
    have _ : NeZero Q := ⟨by omega⟩
    simp only [Function.comp_apply]
    rw [show (⟨0, hQ⟩ : Fin Q) = 0 from rfl, TauCeti.orderStatistic_zero]
    obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    have hq₀_mem : Finset.univ.inf' Finset.univ_nonempty u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hq₀]; exact hu q₀
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦
      hanti hq₀_mem (hu q) (Finset.inf'_le _ (Finset.mem_univ q))) ?_
    rw [hq₀]; exact Finset.le_sup' (fun q ↦ Real.cos (Real.pi * u q)) (Finset.mem_univ q₀)
  have hord := congrArg (fun ν : Measure ℝ ↦ ν.map (fun x : ℝ ↦ Real.cos (Real.pi * x)))
    (TauCeti.Probability.map_orderStatistic_pi_uniformMeasure (⟨0, hQ⟩ : Fin Q))
  rw [Measure.map_map (by fun_prop) (TauCeti.measurable_orderStatistic ⟨0, hQ⟩)] at hord
  simp only [Nat.cast_zero, zero_add, sub_zero] at hord
  exact hmap_sup.trans ((Measure.map_congr hsup_inf).trans hord)

/-! ### 3. Random Training Gain Coefficient `g(Q)` and Integral Evaluation -/

/-- Factorial weight `f(a)`: `f(0) = 2` and `f(a) = 1 / a!` for `a > 0`. -/
def randomTrainingCoeffWeight (a : ℕ) : ℝ :=
  if a = 0 then 2 else (a.factorial : ℝ)⁻¹

/-- Unfolding formula for `randomTrainingCoeffWeight`. -/
theorem randomTrainingCoeffWeight_def (a : ℕ) :
    randomTrainingCoeffWeight a = if a = 0 then 2 else (a.factorial : ℝ)⁻¹ := by rfl

/-- Value of `randomTrainingCoeffWeight` at `0`. -/
@[simp, grind =]
theorem randomTrainingCoeffWeight_zero : randomTrainingCoeffWeight 0 = 2 := by
  simp [randomTrainingCoeffWeight_def]

/-- Value of `randomTrainingCoeffWeight` at a positive successor `a + 1`. -/
@[simp, grind =]
theorem randomTrainingCoeffWeight_succ (a : ℕ) :
    randomTrainingCoeffWeight (a + 1) = ((a + 1).factorial : ℝ)⁻¹ := by
  simp [randomTrainingCoeffWeight_def]

/-- Value of `randomTrainingCoeffWeight` at any positive integer `a`. -/
theorem randomTrainingCoeffWeight_of_pos {a : ℕ} (ha : 0 < a) :
    randomTrainingCoeffWeight a = (a.factorial : ℝ)⁻¹ := by
  simp [randomTrainingCoeffWeight_def, ha.ne']

/-- Expected maximum cosine gain `g(Q)` over `Q` independent uniform RIS phases. -/
def randomTrainingGainCoeff (Q : ℕ) : ℝ :=
  ((Q.factorial : ℝ) / Real.pi ^ Q) *
    ∑ i ∈ Finset.Icc 1 (Q / 2),
      (-1 : ℝ) ^ (i + 1) * randomTrainingCoeffWeight (Q - 2 * i) * Real.pi ^ (Q - 2 * i)

/-- Unfolding formula for `randomTrainingGainCoeff`. -/
theorem randomTrainingGainCoeff_def (Q : ℕ) :
    randomTrainingGainCoeff Q =
      ((Q.factorial : ℝ) / Real.pi ^ Q) *
        ∑ i ∈ Finset.Icc 1 (Q / 2),
          (-1 : ℝ) ^ (i + 1) * randomTrainingCoeffWeight (Q - 2 * i) * Real.pi ^ (Q - 2 * i) := by
  rfl

/-- Equivalence between the ceiling upper limit `⌈(Q - 1) / 2⌉₊` and `Q / 2`. -/
theorem nat_ceil_sub_one_div_two (Q : ℕ) :
    Nat.ceil (((Q : ℚ) - 1) / 2) = Q / 2 := by
  rcases Q with _ | Q
  · simp; norm_num
  · rw [show (((Q + 1 : ℕ) : ℚ) - 1) / 2 = (Q : ℚ) / 2 by push_cast; ring]
    rcases Nat.even_or_odd' Q with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega]
      push_cast; rw [show 2 * (k : ℚ) / 2 = (k : ℚ) by ring, Nat.ceil_natCast]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.ceil_eq_iff (by omega)]
      push_cast; constructor <;> linarith

/-- Closed-form expression for `randomTrainingGainCoeff` written with the ceiling limit. -/
theorem randomTrainingGainCoeff_eq_ceil (Q : ℕ) :
    randomTrainingGainCoeff Q =
      ((Q.factorial : ℝ) / Real.pi ^ Q) *
        ∑ i ∈ Finset.Icc 1 (Nat.ceil (((Q : ℚ) - 1) / 2)),
          (-1 : ℝ) ^ (i + 1) * randomTrainingCoeffWeight (Q - 2 * i) * Real.pi ^ (Q - 2 * i) := by
  rw [randomTrainingGainCoeff_def, nat_ceil_sub_one_div_two]

/-- Value of `randomTrainingGainCoeff` at `Q = 0`. -/
@[simp, grind =]
theorem randomTrainingGainCoeff_zero : randomTrainingGainCoeff 0 = 0 := by
  simp [randomTrainingGainCoeff_def]

/-- Value of `randomTrainingGainCoeff` at `Q = 1`. -/
@[simp, grind =]
theorem randomTrainingGainCoeff_one : randomTrainingGainCoeff 1 = 0 := by
  simp [randomTrainingGainCoeff_def]

/-- Value of `randomTrainingGainCoeff` at `Q = 2`. -/
theorem randomTrainingGainCoeff_two :
    randomTrainingGainCoeff 2 = 4 / Real.pi ^ 2 := by
  rw [randomTrainingGainCoeff_def]; norm_num [Finset.Icc_self]; ring

/-- Value of `randomTrainingGainCoeff` at `Q = 3`. -/
theorem randomTrainingGainCoeff_three :
    randomTrainingGainCoeff 3 = 6 / Real.pi ^ 2 := by
  rw [randomTrainingGainCoeff_def]; norm_num [Finset.Icc_self]; field_simp [Real.pi_ne_zero]

/-- Value of `randomTrainingGainCoeff` at `Q = 4`. -/
theorem randomTrainingGainCoeff_four :
    randomTrainingGainCoeff 4 = 24 / Real.pi ^ 4 * (Real.pi ^ 2 / 2 - 2) := by
  rw [randomTrainingGainCoeff_def, show Finset.Icc 1 (4 / 2) = {1, 2} by decide]; norm_num; ring

/-- Value of `randomTrainingGainCoeff` at `Q = 5`. -/
theorem randomTrainingGainCoeff_five :
    randomTrainingGainCoeff 5 = 120 / Real.pi ^ 5 * (Real.pi ^ 3 / 6 - Real.pi) := by
  rw [randomTrainingGainCoeff_def, show Finset.Icc 1 (5 / 2) = {1, 2} by decide]; norm_num; ring

/-- Value of `randomTrainingGainCoeff` at `Q = 6`. -/
theorem randomTrainingGainCoeff_six :
    randomTrainingGainCoeff 6 =
      720 / Real.pi ^ 6 * (Real.pi ^ 4 / 24 - Real.pi ^ 2 / 2 + 2) := by
  rw [randomTrainingGainCoeff_def, show Finset.Icc 1 (6 / 2) = {1, 2, 3} by decide]; norm_num; ring

/-- Two-step recurrence for `randomTrainingGainCoeff (Q + 2)` when `1 ≤ Q`. -/
theorem randomTrainingGainCoeff_add_two {Q : ℕ} (hQ : 1 ≤ Q) :
    randomTrainingGainCoeff (Q + 2) =
      ((Q + 2 : ℝ) * (Q + 1) / Real.pi ^ 2) * (1 - randomTrainingGainCoeff Q) := by
  rw [randomTrainingGainCoeff_def, randomTrainingGainCoeff_def,
    show (Q + 2) / 2 = Q / 2 + 1 by omega]
  let term : ℕ → ℝ := fun i ↦
    (-1 : ℝ) ^ (i + 1) * randomTrainingCoeffWeight (Q + 2 - 2 * i) * Real.pi ^ (Q + 2 - 2 * i)
  have himg : Finset.Icc 1 (Q / 2 + 1) = insert 1 ((Finset.Icc 1 (Q / 2)).image (· + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun hk ↦ if hk1 : k = 1 then Or.inl hk1
        else Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
      by rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega⟩
  have hsplit : ∑ i ∈ Finset.Icc 1 (Q / 2 + 1), term i =
      term 1 + ∑ i ∈ Finset.Icc 1 (Q / 2), term (i + 1) := by
    rw [himg, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hterm1 : term 1 = Real.pi ^ Q / (Q.factorial : ℝ) := by
    simp only [term, mul_one, Nat.add_sub_cancel, randomTrainingCoeffWeight_of_pos hQ]
    norm_num; ring
  have hsum_neg : ∑ i ∈ Finset.Icc 1 (Q / 2), term (i + 1) =
      -∑ i ∈ Finset.Icc 1 (Q / 2),
        (-1 : ℝ) ^ (i + 1) * randomTrainingCoeffWeight (Q - 2 * i) * Real.pi ^ (Q - 2 * i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [term, show Q + 2 - 2 * (i + 1) = Q - 2 * i by omega, pow_succ]; ring
  change ((Q + 2).factorial : ℝ) / Real.pi ^ (Q + 2) * ∑ i ∈ Finset.Icc 1 (Q / 2 + 1), term i = _
  rw [hsplit, hterm1, hsum_neg]
  have hfac : ((Q + 2).factorial : ℝ) = (Q + 2 : ℝ) * (Q + 1) * (Q.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfac, show Real.pi ^ (Q + 2) = Real.pi ^ Q * Real.pi ^ 2 by ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Q),
    pow_ne_zero Q Real.pi_ne_zero, Real.pi_ne_zero]
  ring

private lemma hasDerivAt_sin_pi_div (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi) (Real.cos (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  simpa [Real.pi_ne_zero] using ((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).div_const Real.pi

private lemma hasDerivAt_neg_cos_pi_div (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.cos (Real.pi * t) / Real.pi) (Real.sin (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  simpa [Real.pi_ne_zero] using
    (((Real.hasDerivAt_cos (Real.pi * x)).comp x h1).neg).div_const Real.pi

private lemma hasDerivAt_one_sub_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k + 1)) (-((k + 1 : ℝ) * (1 - x) ^ k)) x := by
  convert ((hasDerivAt_id' x).const_sub (1 : ℝ)).pow (k + 1) using 1; push_cast; ring

private lemma intervalIntegral_one_sub_pow_cos_one :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ 1 * Real.cos (Real.pi * x) = 2 / Real.pi ^ 2 := by
  simp only [pow_one]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hasDerivAt_id' x).const_sub (1 : ℝ)) (fun x _ ↦ hasDerivAt_sin_pi_div x)
    intervalIntegrable_const (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  have hsin_int : ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) = 2 / Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_neg_cos_pi_div x)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]; ring
  have hrew : (∫ x in (0 : ℝ)..1, (-1 : ℝ) * (Real.sin (Real.pi * x) / Real.pi)) =
      -(Real.pi)⁻¹ * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) := by
    simp_rw [show ∀ x : ℝ, (-1 : ℝ) * (Real.sin (Real.pi * x) / Real.pi) =
        -(Real.pi)⁻¹ * Real.sin (Real.pi * x) from fun x ↦ by ring]
    rw [intervalIntegral.integral_const_mul]
  simp only [sub_self, zero_mul, sub_zero, mul_zero, Real.sin_zero, zero_div, hrew, hsin_int]
  ring

private lemma intervalIntegral_one_sub_pow_cos_add_two (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 2) * Real.cos (Real.pi * x) =
      (n + 2 : ℝ) / Real.pi ^ 2 -
        ((n + 2 : ℝ) * (n + 1) / Real.pi ^ 2) *
          ∫ x in (0 : ℝ)..1, (1 - x) ^ n * Real.cos (Real.pi * x) := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 2)) (-((n + 2 : ℝ) * (1 - x) ^ (n + 1))) x :=
    fun x _ ↦ by convert hasDerivAt_one_sub_pow (n + 1) x using 2; push_cast; ring
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ ↦ hasDerivAt_sin_pi_div x)
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  have hbdy1 : (1 - (1 : ℝ)) ^ (n + 2) * (Real.sin (Real.pi * 1) / Real.pi) -
      (1 - (0 : ℝ)) ^ (n + 2) * (Real.sin (Real.pi * 0) / Real.pi) = 0 := by simp [Real.sin_pi]
  have h1st : (∫ x in (0 : ℝ)..1,
      -((n + 2 : ℝ) * (1 - x) ^ (n + 1)) * (Real.sin (Real.pi * x) / Real.pi)) =
      -((n + 2 : ℝ) / Real.pi) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * Real.sin (Real.pi * x) := by
    simp_rw [show ∀ x : ℝ, -((n + 2 : ℝ) * (1 - x) ^ (n + 1)) *
        (Real.sin (Real.pi * x) / Real.pi) =
        -((n + 2 : ℝ) / Real.pi) * ((1 - x) ^ (n + 1) * Real.sin (Real.pi * x)) from
      fun x ↦ by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hbdy1, zero_sub, h1st, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_one_sub_pow n x) (fun x _ ↦ hasDerivAt_neg_cos_pi_div x)
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  have hbdy2 : (1 - (1 : ℝ)) ^ (n + 1) * (-Real.cos (Real.pi * 1) / Real.pi) -
      (1 - (0 : ℝ)) ^ (n + 1) * (-Real.cos (Real.pi * 0) / Real.pi) = (Real.pi)⁻¹ := by
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero, one_pow, one_mul,
      mul_zero, Real.cos_zero]; ring
  have h2nd : (∫ x in (0 : ℝ)..1,
      -((n + 1 : ℝ) * (1 - x) ^ n) * (-Real.cos (Real.pi * x) / Real.pi)) =
      ((n + 1 : ℝ) / Real.pi) * ∫ x in (0 : ℝ)..1, (1 - x) ^ n * Real.cos (Real.pi * x) := by
    simp_rw [show ∀ x : ℝ, -((n + 1 : ℝ) * (1 - x) ^ n) * (-Real.cos (Real.pi * x) / Real.pi) =
        ((n + 1 : ℝ) / Real.pi) * ((1 - x) ^ n * Real.cos (Real.pi * x)) from
      fun x ↦ by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hbdy2, h2nd]; ring

private lemma mul_intervalIntegral_one_sub_pow_cos_eq (Q : ℕ) (hQ : 1 ≤ Q) :
    (Q : ℝ) * ∫ x in (0 : ℝ)..1, (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x) =
      randomTrainingGainCoeff Q := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    rcases Nat.lt_trichotomy Q 2 with hlt | rfl | hgt
    · have hQ1 : Q = 1 := by omega
      subst hQ1; simp only [Nat.cast_one, tsub_self, pow_zero, one_mul, randomTrainingGainCoeff_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_sin_pi_div x)
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      simp [Real.sin_pi]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, intervalIntegral_one_sub_pow_cos_one,
        randomTrainingGainCoeff_two]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, Q = m + 2 := ⟨Q - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have ihm := ih m (by omega) hm1
      rw [show m + 2 - 1 = (m - 1) + 2 from by omega,
        intervalIntegral_one_sub_pow_cos_add_two (m - 1),
        show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub hm1, Nat.cast_one],
        randomTrainingGainCoeff_add_two hm1]
      push_cast
      calc ((m : ℝ) + 2) * (((m : ℝ) - 1 + 2) / Real.pi ^ 2 -
              ((m : ℝ) - 1 + 2) * ((m : ℝ) - 1 + 1) / Real.pi ^ 2 *
                ∫ x in (0 : ℝ)..1, (1 - x) ^ (m - 1) * Real.cos (Real.pi * x))
          = ((m : ℝ) + 2) * ((m : ℝ) + 1) / Real.pi ^ 2 *
              (1 - (m : ℝ) * ∫ x in (0 : ℝ)..1, (1 - x) ^ (m - 1) * Real.cos (Real.pi * x)) := by
            ring
        _ = ((m : ℝ) + 2) * ((m : ℝ) + 1) / Real.pi ^ 2 * (1 - randomTrainingGainCoeff m) := by
            rw [ihm]

private lemma beta_one_nat {Q : ℕ} (hQ : 1 ≤ Q) :
    ProbabilityTheory.beta 1 (Q : ℝ) = (Q : ℝ)⁻¹ := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
    show (1 : ℝ) + Q = (Q : ℝ) + 1 from add_comm 1 (Q : ℝ),
    Real.Gamma_add_one hQpos.ne']
  field_simp [(Real.Gamma_pos_of_pos hQpos).ne', hQpos.ne']

/-- Exact evaluation of `∫ x, cos (π * x) ∂betaMeasure 1 Q` as `randomTrainingGainCoeff Q`. -/
theorem integral_betaMeasure_one_cos_pi (Q : ℕ) (hQ : 1 ≤ Q) :
    ∫ x : ℝ, Real.cos (Real.pi * x) ∂betaMeasure 1 (Q : ℝ) =
      randomTrainingGainCoeff Q := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one hQpos,
    beta_one_nat hQ, div_inv_eq_mul, one_mul, smul_eq_mul]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
      (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((Q : ℝ) - 1)) • Real.cos (Real.pi * x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hexp : (Q : ℝ) - 1 = ((Q - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hQ, Nat.cast_one]
    rw [sub_self, Real.rpow_zero, one_mul, hexp, Real.rpow_natCast, smul_eq_mul]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact mul_intervalIntegral_one_sub_pow_cos_eq Q hQ

private lemma measurable_sup_re_complex {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun φ : Fin Q → ℂ ↦
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)) :=
  (measurable_sup_re hQ).comp
    (measurable_pi_iff.mpr fun q ↦ Complex.continuous_re.measurable.comp (measurable_pi_apply q))

/-- Integrability of the maximum real part under the product of `Q` unit-phase measures. -/
theorem integrable_max_re_pi_unitPhaseMeasure (Q : ℕ) (hQ : 1 ≤ Q) :
    Integrable
      (fun φ : Fin Q → ℂ ↦
        Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re))
      (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) := by
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) :=
    Measure.pi.instIsProbabilityMeasure _
  refine Integrable.of_bound (measurable_sup_re_complex hQ).aestronglyMeasurable 1 ?_
  have hae : ∀ᵐ φ ∂(Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure), ∀ q : Fin Q, ‖φ q‖ = 1 :=
    ae_all_iff.mpr fun q ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin Q ↦ unitPhaseMeasure)
        (i := q)).eventually ae_norm_eq_one_unitPhaseMeasure
  filter_upwards [hae] with φ hφ
  have hbd : ∀ q : Fin Q, |(φ q).re| ≤ 1 := fun q ↦
    (Complex.abs_re_le_norm (φ q)).trans_eq (hφ q)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(abs_le.mp (hbd ⟨0, hQ⟩)).1.trans
      (Finset.le_sup' (fun q ↦ (φ q).re) (Finset.mem_univ ⟨0, hQ⟩)),
    Finset.sup'_le _ _ fun q _ ↦ (abs_le.mp (hbd q)).2⟩

/-- Expected maximum real part of `Q` independent unit phases equals `randomTrainingGainCoeff Q`. -/
theorem integral_max_re_pi_unitPhaseMeasure (Q : ℕ) (hQ : 1 ≤ Q) :
    ∫ φ : Fin Q → ℂ,
        Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)
        ∂(Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) =
      randomTrainingGainCoeff Q := by
  have h1 := integral_map (μ := Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)
    (φ := fun φ : Fin Q → ℂ ↦
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re))
    (f := id) (measurable_sup_re_complex hQ).aemeasurable aestronglyMeasurable_id
  rw [map_max_re_unitPhaseMeasure Q hQ, integral_map (by fun_prop) (by fun_prop)] at h1
  simpa using h1.symm.trans (integral_betaMeasure_one_cos_pi Q hQ)

/-- Random-variable (`iIndepFun` / `HasLaw`) form of `integral_max_re_pi_unitPhaseMeasure` for
any fixed unit-modulus complex rotation `u`. -/
theorem integral_max_re_star_mul_iid_unitPhaseMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ℕ} (hQ : 1 ≤ Q) {φ : Fin Q → Ω → ℂ}
    (hindep : iIndepFun φ P) (hlaw : ∀ q, HasLaw (φ q) unitPhaseMeasure P)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (star (φ q ω) * u).re) ∂P =
      randomTrainingGainCoeff Q := by
  let ψ : Fin Q → Ω → ℂ := fun q ω ↦ star (φ q ω) * u
  have hindep' : iIndepFun ψ P := hindep.comp (fun _ z ↦ star z * u) (fun _ ↦ by fun_prop)
  have hlaw' : ∀ q, HasLaw (ψ q) unitPhaseMeasure P := fun q ↦
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ star z * u).aemeasurable
      (map_mul_star_unitPhaseMeasure hu)).comp (hlaw q)
  have hpi : HasLaw (fun ω q ↦ ψ q ω) (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) P :=
    hindep'.hasLaw_pi hlaw'
  rw [← integral_max_re_pi_unitPhaseMeasure Q hQ,
    ← integral_map hpi.aemeasurable (measurable_sup_re_complex hQ).aestronglyMeasurable,
    hpi.map_eq]

/-- Strict positivity of `randomTrainingGainCoeff Q` for `Q ≥ 2`. -/
theorem randomTrainingGainCoeff_pos {Q : ℕ} (hQ : 2 ≤ Q) :
    0 < randomTrainingGainCoeff Q := by
  have hQ1 : 1 ≤ Q := le_trans (by decide) hQ
  rw [← mul_intervalIntegral_one_sub_pow_cos_eq Q hQ1]
  refine mul_pos (Nat.cast_pos.mpr hQ1) ?_
  have hint_l : IntervalIntegrable
      (fun x : ℝ ↦ (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x)) volume 0 (1 / 2) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint_r : IntervalIntegrable
      (fun x : ℝ ↦ (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x)) volume (1 / 2) 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hr : ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x) =
      -∫ y in (0 : ℝ)..(1 / 2), y ^ (Q - 1) * Real.cos (Real.pi * y) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x)) 1 (a := 0) (b := 1 / 2)
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [sub_sub_cancel, mul_sub, mul_one, Real.cos_pi_sub]; ring
  rw [hr, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint_l
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable,
    show (fun x : ℝ ↦ (1 - x) ^ (Q - 1) * Real.cos (Real.pi * x) -
      x ^ (Q - 1) * Real.cos (Real.pi * x)) =
      fun x ↦ ((1 - x) ^ (Q - 1) - x ^ (Q - 1)) * Real.cos (Real.pi * x) from funext fun _ ↦ by
        ring]
  refine intervalIntegral.integral_pos (by norm_num) (Continuous.continuousOn (by fun_prop)) ?_ ?_
  · intro x hx
    have hpi_x : 0 ≤ Real.pi * x := mul_nonneg Real.pi_pos.le hx.1.le
    have hcos : 0 ≤ Real.cos (Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hx.2]⟩
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1.le (by linarith [hx.2]) (Q - 1))) hcos
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

/-- Nonnegativity of `randomTrainingGainCoeff Q` for all `Q : ℕ`. -/
theorem randomTrainingGainCoeff_nonneg (Q : ℕ) :
    0 ≤ randomTrainingGainCoeff Q := by
  rcases Nat.lt_trichotomy Q 2 with hlt | rfl | hgt
  · interval_cases Q <;> simp
  · exact (randomTrainingGainCoeff_pos le_rfl).le
  · exact (randomTrainingGainCoeff_pos hgt.le).le

/-- Strict upper bound `randomTrainingGainCoeff Q < 1` for all `1 ≤ Q`. -/
theorem randomTrainingGainCoeff_lt_one {Q : ℕ} (hQ : 1 ≤ Q) :
    randomTrainingGainCoeff Q < 1 := by
  rw [← sub_pos]
  have h1 : (1 : ℝ) = (Q : ℝ) * ∫ x in (0 : ℝ)..1, (1 - x) ^ (Q - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ (Q - 1)) 1
      (a := 0) (b := 1)
    rw [sub_zero, sub_self, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (Q - 1)), sub_zero]
      at hcomp
    rw [hcomp, show ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) by rw [Nat.cast_sub hQ, Nat.cast_one]; ring]
    field_simp [Nat.cast_ne_zero.mpr (by omega : Q ≠ 0)]
  have hdiff : 1 - randomTrainingGainCoeff Q =
      (Q : ℝ) * ∫ x in (0 : ℝ)..1, (1 - x) ^ (Q - 1) * (1 - Real.cos (Real.pi * x)) := by
    rw [← mul_intervalIntegral_one_sub_pow_cos_eq Q hQ]
    nth_rw 1 [h1]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    congr 2; funext x; ring
  rw [hdiff]
  refine mul_pos (Nat.cast_pos.mpr hQ)
    (intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
      (fun x hx ↦ mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)
        (sub_nonneg.mpr (Real.cos_le_one _)))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩)
  rw [mul_one_div, Real.cos_pi_div_two, sub_zero, mul_one]; exact pow_pos (by norm_num) _

/-- Canonical deterministic maximizer index `argMaxRe hQ φ : Fin Q` picking the smallest index
attaining the maximum real part among `φ 0, ..., φ (Q - 1)`. -/
def argMaxRe {Q : ℕ} (hQ : 1 ≤ Q) (φ : Fin Q → ℂ) : Fin Q :=
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)
  (Finset.univ.filter (fun q ↦ (φ q).re = m)).min' (by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty)
      (fun q ↦ (φ q).re)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩)

/-- Unfolding formula for `argMaxRe`. -/
theorem argMaxRe_def {Q : ℕ} (hQ : 1 ≤ Q) (φ : Fin Q → ℂ) :
    argMaxRe hQ φ =
      let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)
      (Finset.univ.filter (fun q ↦ (φ q).re = m)).min' (by
        obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
          (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty)
          (fun q ↦ (φ q).re)
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩) := by rfl

/-- The real part at `argMaxRe hQ φ` equals the maximum real part. -/
theorem argMaxRe_re_eq_sup' {Q : ℕ} (hQ : 1 ≤ Q) (φ : Fin Q → ℂ) :
    (φ (argMaxRe hQ φ)).re =
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re) := by
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ (φ q).re)
  let S : Finset (Fin Q) := Finset.univ.filter (fun q ↦ (φ q).re = m)
  rw [argMaxRe_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem S _)).2

/-- Maximality property of `argMaxRe hQ φ`. -/
theorem le_re_argMaxRe {Q : ℕ} (hQ : 1 ≤ Q) (φ : Fin Q → ℂ) (q : Fin Q) :
    (φ q).re ≤ (φ (argMaxRe hQ φ)).re := by
  rw [argMaxRe_re_eq_sup']
  exact Finset.le_sup' (fun r ↦ (φ r).re) (Finset.mem_univ q)

/-- `argMaxRe` is invariant under entrywise complex conjugation `star`. -/
@[simp, grind =]
theorem argMaxRe_star {Q : ℕ} (hQ : 1 ≤ Q) (φ : Fin Q → ℂ) :
    argMaxRe hQ (star φ) = argMaxRe hQ φ := by
  simp [argMaxRe_def]

/-- `argMaxRe hQ` is Borel measurable on `Fin Q → ℂ`. -/
@[fun_prop]
theorem measurable_argMaxRe {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (argMaxRe hQ) := by
  refine measurable_to_countable' fun q ↦ ?_
  let m : (Fin Q → ℂ) → ℝ := fun φ ↦
    Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun r ↦ (φ r).re)
  have hm : Measurable m := measurable_sup_re_complex hQ
  have hpre : argMaxRe hQ ⁻¹' {q} =
      {φ : Fin Q → ℂ | (φ q).re = m φ} ∩
        ⋂ r ∈ Finset.univ.filter (· < q), {φ : Fin Q → ℂ | (φ r).re ≠ m φ} := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [argMaxRe_def, Finset.min'_eq_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hqm, hmin⟩ ↦ ⟨hqm, fun r hr hrm ↦ not_lt.mpr (hmin r hrm) hr⟩,
      fun ⟨hqm, hlt⟩ ↦ ⟨hqm, fun r hrm ↦ by by_contra hr; exact hlt r (not_le.mp hr) hrm⟩⟩
  rw [hpre]
  exact (measurableSet_eq_fun (by fun_prop) hm).inter
    (Finset.measurableSet_biInter _ fun r _ ↦ (measurableSet_eq_fun (by fun_prop) hm).compl)

private lemma measurable_im_argMaxRe {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun φ : Fin Q → ℂ ↦ (φ (argMaxRe hQ φ)).im) := by
  have heq : (fun φ : Fin Q → ℂ ↦ (φ (argMaxRe hQ φ)).im) =
      fun φ ↦ ∑ q : Fin Q, if q = argMaxRe hQ φ then (φ q).im else 0 := by
    funext φ; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun q _ ↦
    Measurable.ite (measurableSet_eq_fun measurable_const (measurable_argMaxRe hQ))
      (Complex.continuous_im.measurable.comp (measurable_pi_apply q)) measurable_const

/-- Antisymmetry of the sine of the maximizing phase: under `Q` i.i.d. uniform phases, the
imaginary part at `argMaxRe` has expectation `0`. -/
theorem integral_sin_arg_max_re_eq_zero (Q : ℕ) (hQ : 1 ≤ Q) :
    ∫ φ : Fin Q → ℂ, (φ (argMaxRe hQ φ)).im
        ∂(Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) = 0 := by
  let μ := Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure
  have hstar_meas : Measurable (fun (φ : Fin Q → ℂ) q ↦ star (φ q)) :=
    measurable_pi_iff.mpr fun q ↦ continuous_star.measurable.comp (measurable_pi_apply q)
  have hstar : μ.map (fun φ q ↦ star (φ q)) = μ := by
    rw [Measure.pi_map_pi (f := fun _ (z : ℂ) ↦ star z) (fun _ ↦ by fun_prop)]
    congr 1; funext q; exact map_star_unitPhaseMeasure
  have heq : ∫ φ : Fin Q → ℂ, (φ (argMaxRe hQ φ)).im ∂μ =
      ∫ φ : Fin Q → ℂ, -((φ (argMaxRe hQ φ)).im) ∂μ := by
    conv_lhs => rw [← hstar]
    rw [integral_map hstar_meas.aemeasurable (measurable_im_argMaxRe hQ).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    change ((star φ) (argMaxRe hQ (star φ))).im = -(φ (argMaxRe hQ φ)).im
    rw [argMaxRe_star]; simp
  rw [integral_neg] at heq
  linarith

/-- Random-variable (`iIndepFun` / `HasLaw`) form of `integral_sin_arg_max_re_eq_zero` for any
fixed unit-modulus complex rotation `u`. -/
theorem integral_im_star_mul_argMaxRe_iid_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ℕ} (hQ : 1 ≤ Q) {φ : Fin Q → Ω → ℂ}
    (hindep : iIndepFun φ P) (hlaw : ∀ q, HasLaw (φ q) unitPhaseMeasure P)
    {u : ℂ} (hu : ‖u‖ = 1) :
    let ψ : Ω → Fin Q → ℂ := fun ω q ↦ star (φ q ω) * u
    ∫ ω, (ψ ω (argMaxRe hQ (ψ ω))).im ∂P = 0 := by
  intro ψ
  have hindep' : iIndepFun (fun q ω ↦ ψ ω q) P :=
    hindep.comp (fun _ z ↦ star z * u) (fun _ ↦ by fun_prop)
  have hlaw' : ∀ q, HasLaw (fun ω ↦ ψ ω q) unitPhaseMeasure P := fun q ↦
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ star z * u).aemeasurable
      (map_mul_star_unitPhaseMeasure hu)).comp (hlaw q)
  have hpi : HasLaw ψ (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure) P :=
    hindep'.hasLaw_pi hlaw'
  rw [← integral_sin_arg_max_re_eq_zero Q hQ,
    ← integral_map hpi.aemeasurable (measurable_im_argMaxRe hQ).aestronglyMeasurable, hpi.map_eq]

end Papers.arxiv_2105_14484
