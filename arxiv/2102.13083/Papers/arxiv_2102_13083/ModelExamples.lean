module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.CompositeBalancedLoss
public import Papers.arxiv_2102_13083.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2102_13083.LossExamples
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Normal and Scale-Mixture-of-Normal Model Illustrations

This module formalizes Sections 2.3.1–2.3.2 and 3.2.1 of Hobbad, Marchand, and Ouassou
(`arXiv:2102.13083`), verifying spherical location density membership, radial/squared-norm laws,
moment integrability for normal and scale-mixture-of-normal models, closed-form dominance cutoffs,
and direct Theorem 2.1, minimaxity, and Theorem 3.1 corollaries.

## Main declarations

- `Papers.arxiv_2102_13083.normalSphericalDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_normalSphericalDensity`,
  `Papers.arxiv_2102_13083.sphericalLocationMeasure_normal_zero_eq_stdGaussian`,
  `Papers.arxiv_2102_13083.integrable_sq_norm_normalSphericalDensity`,
  `Papers.arxiv_2102_13083.integrable_inv_sq_norm_normalSphericalDensity`.
- `Papers.arxiv_2102_13083.scaleMixtureNormalDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_scaleMixtureNormalDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_scaleMixtureNormalDensity_of_finrank_pos`,
  `Papers.arxiv_2102_13083.integrable_sq_norm_scaleMixtureNormalDensity`,
  `Papers.arxiv_2102_13083.integrable_inv_sq_norm_scaleMixtureNormalDensity`.
- `Papers.arxiv_2102_13083.additiveMomentIntegral_normal_two_mul_cdf_gaussian_sub_one`,
  `Papers.arxiv_2102_13083.normalizedHalfNormalLoss`,
  `Papers.arxiv_2102_13083.isAdditiveLossFn_normalizedHalfNormalLoss`,
  `Papers.arxiv_2102_13083.additiveMomentIntegral_normal_normalizedHalfNormalLoss`,
  `Papers.arxiv_2102_13083.not_additiveCutoff₄_normal_normalizedHalfNormalLoss_printed`,
  `Papers.arxiv_2102_13083.compositeCutoff_of_two_mul_cdf_gaussian_sub_one`,
  `Papers.arxiv_2102_13083.compositeCutoff_two_mul_cdf_gaussian_sub_one_pos`.
- `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_normal`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_baranchik_additiveBalanced_normal`,
  `Papers.arxiv_2102_13083.iSup_additiveBalancedKernelRisk_baranchik_le_normal`,
  `Papers.arxiv_2102_13083.additiveCutoff₄_normal_normalizedHalfNormalLoss_pos`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_normal_normalizedHalfNormalLoss`,
  `Papers.arxiv_2102_13083.additiveCutoff₁_normal_one_sub_exp_four`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_normal_min_one_witness`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_normal`,
  `dominatesUnder_compositeBalancedRisk_normal_two_mul_cdf_gaussian_sub_one`.
- `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_scaleMixtureNormal`,
  `isMinimaxDetEstimator_baranchik_additiveBalanced_scaleMixtureNormal`,
  `Papers.arxiv_2102_13083.iSup_additiveBalancedKernelRisk_baranchik_le_scaleMixtureNormal`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_scaleMixtureNormal`,
  `dominatesUnder_compositeBalancedRisk_scaleMixtureNormal_two_mul_cdf_gaussian_sub_one`.

## Source correspondence

- `manuscrit.tex`: Section 2.3.1–2.3.2 (lines 328–348),
  Section 3.2.1 (lines 459–464).

## Formalization notes

- Section 2.3.1 line 338 prints $I_k = \int_0^\infty w^{k-1} e^{-(w + w^2)/2}\,dw$ for
  $X \sim N_d(\theta, I_d)$ and normalized $\tilde{\rho}(t) = (2\Phi(t) - 1)/\sqrt{2/\pi}$,
  omitting the normal normalizing factor $(2\pi)^{-d/2}$ from `(328)`. Because the
  $\omega \Gamma(d/2)/\pi^{d/2}$ term in `(333)` (`cutoff4`) does not scale with $I_k$, dropping
  $(2\pi)^{-d/2}$ yields a strictly larger cutoff whenever $\omega \in (0, 1)$;
  `additiveMomentIntegral_normal_normalizedHalfNormalLoss` establishes the exact $I_k$ formula
  and `not_additiveCutoff₄_normal_normalizedHalfNormalLoss_printed` disproves the printed `(338)`
  evaluation at $d = 4$, $\omega = 1/2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section NormalAndScaleMixtures

/-- Radial density profile $f(t) = (2\pi)^{-d/2} e^{-t/2}$ on $[0, \infty)$ (and `0` on
`(-∞, 0)`) of the standard $d$-dimensional normal distribution `N_d(θ, I_d)`. -/
def normalSphericalDensity (d : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t then (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-t / 2) else 0

lemma normalSphericalDensity_def (d : ℕ) (t : ℝ) :
    normalSphericalDensity d t =
      if 0 ≤ t then (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-t / 2) else 0 := rfl

@[simp, grind =] lemma normalSphericalDensity_of_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    normalSphericalDensity d t = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-t / 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =] lemma normalSphericalDensity_of_neg (d : ℕ) {t : ℝ} (ht : t < 0) :
    normalSphericalDensity d t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

lemma measurable_normalSphericalDensity (d : ℕ) : Measurable (normalSphericalDensity d) := by
  unfold normalSphericalDensity
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma normalSphericalDensity_nonneg (d : ℕ) (t : ℝ) : 0 ≤ normalSphericalDensity d t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [normalSphericalDensity_of_nonneg d ht]; positivity
  · rw [normalSphericalDensity_of_neg d ht]

lemma antitoneOn_normalSphericalDensity (d : ℕ) :
    AntitoneOn (normalSphericalDensity d) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [normalSphericalDensity_of_nonneg d ht₁, normalSphericalDensity_of_nonneg d ht₂]
  gcongr

/-- At `θ = 0`, `sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) 0` equals
`stdGaussian E`. -/
theorem sphericalLocationMeasure_normal_zero_eq_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E) =
      stdGaussian E := by
  rw [sphericalLocationMeasure_def, TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  congr 1; ext x
  simp only [sub_zero, normalSphericalDensity_of_nonneg _ (sq_nonneg _), neg_div]

/-- `normalSphericalDensity (Module.finrank ℝ E)` is a genuine spherical location density. -/
theorem isSphericalLocationDensity_normalSphericalDensity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsSphericalLocationDensity (normalSphericalDensity (Module.finrank ℝ E)) E :=
  ⟨measurable_normalSphericalDensity _, fun t _ ↦ normalSphericalDensity_nonneg _ t,
    by rw [sphericalLocationMeasure_normal_zero_eq_stdGaussian E]; infer_instance⟩

/-- Under `normalSphericalDensity d`, $W = \|X - \theta\|^2 \sim \chi^2_d$. -/
theorem map_sq_norm_sub_normalSphericalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (θ : E) :
    (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) θ).map
        (fun x : E ↦ ‖x - θ‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E) := by
  rw [← sphericalLocationMeasure_map_add _ θ,
    Measure.map_map (by fun_prop) (measurable_add_const θ),
    show (fun x : E ↦ ‖x - θ‖ ^ 2) ∘ (fun x : E ↦ x + θ) = fun x : E ↦ ‖x‖ ^ 2 by
      ext x; simp,
    sphericalLocationMeasure_normal_zero_eq_stdGaussian E,
    TauCeti.Probability.stdGaussian_map_norm_sq E]

theorem integrable_sq_norm_normalSphericalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E)) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hzero : (fun x : E ↦ ‖x‖ ^ 2) = 0 := by ext x; simp [Subsingleton.elim x 0]
    rw [hzero]; exact integrable_zero _ _ _
  · have hlaw :
        (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E)).map
          (fun x : E ↦ ‖x‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E) := by
      simpa only [sub_zero] using map_sq_norm_sub_normalSphericalDensity (0 : E)
    have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hpos
    have hint_chi : Integrable (fun w : ℝ ↦ w ^ (1 : ℝ))
        (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)) := by
      rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos 1]
      linarith
    rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)] at hint_chi
    simpa only [Function.comp_def, Real.rpow_one] using hint_chi

theorem integrable_inv_sq_norm_normalSphericalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E)) := by
  have hlaw : (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E)).map
      (fun x : E ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E) := by
    simpa only [sub_zero] using map_sq_norm_sub_normalSphericalDensity (0 : E)
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
  have hint_chi : Integrable (fun w : ℝ ↦ w ^ (-1 : ℝ))
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)) := by
    rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos (-1)]
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)] at hint_chi
  refine hint_chi.congr (ae_of_all _ fun x ↦ ?_)
  simp [Real.rpow_neg_one]

/-- Scale mixture of normals density profile (``):
$$f(t) = \int_{(0, \infty)} (2\pi v)^{-d/2} \exp(-t / (2 v))\, dG(v)$$
for $t > 0$ (and `0` on `(-∞, 0]`). -/
def scaleMixtureNormalDensity (d : ℕ) (G : Measure ℝ) (t : ℝ) : ℝ :=
  if 0 < t then
    ∫ v in Set.Ioi (0 : ℝ), (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * v)) ∂G
  else 0

lemma scaleMixtureNormalDensity_def (d : ℕ) (G : Measure ℝ) (t : ℝ) :
    scaleMixtureNormalDensity d G t = if 0 < t then
      ∫ v in Set.Ioi (0 : ℝ), (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * v)) ∂G
    else 0 := rfl

lemma measurable_scaleMixtureNormalDensity (d : ℕ) (G : Measure ℝ) [SFinite G] :
    Measurable (scaleMixtureNormalDensity d G) := by
  unfold scaleMixtureNormalDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (StronglyMeasurable.integral_prod_right' (ν := G.restrict (Set.Ioi 0))
    (f := fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (-(d : ℝ) / 2) * Real.exp (-p.1 / (2 * p.2)))
    (by fun_prop)).measurable

theorem scaleMixtureNormalDensity_nonneg (d : ℕ) (G : Measure ℝ) (t : ℝ) :
    0 ≤ scaleMixtureNormalDensity d G t := by
  rw [scaleMixtureNormalDensity_def]
  split_ifs
  · exact setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
      have : 0 < v := hv; positivity
  · exact le_rfl

/-- Uniform bound on `v ↦ (2 * π * v) ^ (-d/2) * exp (-t / (2 * v))` over `(0, ∞)` when `0 < t`. -/
private lemma norm_scaledGaussian_kernel_le (d : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    ‖(2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * v))‖ ≤
      (1 / (Real.pi * t)) ^ ((d : ℝ) / 2) * (1 + (Nat.factorial d : ℝ)) := by
  set u : ℝ := t / (2 * v)
  have hu : 0 < u := by positivity
  have hrew : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * v)) =
      (1 / (Real.pi * t)) ^ ((d : ℝ) / 2) * (u ^ ((d : ℝ) / 2) * Real.exp (-u)) := by
    have hmul : 2 * Real.pi * v = (Real.pi * t) * u⁻¹ := by
      dsimp [u]; field_simp [ht.ne', hv.ne']
    rw [hmul, Real.mul_rpow (by positivity) (inv_nonneg.mpr hu.le),
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div,
      Real.rpow_neg (inv_nonneg.mpr hu.le), inv_rpow hu.le, inv_inv,
      show -t / (2 * v) = -u by dsimp [u]; ring]
    ring
  have hud : u ^ ((d : ℝ) / 2) ≤ 1 + u ^ d := by
    rcases le_or_gt u 1 with h1 | h1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_one hu.le h1 (by positivity)) (pow_nonneg hu.le _)
    · have hexp : ((d : ℝ) / 2) ≤ (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      calc u ^ ((d : ℝ) / 2) ≤ u ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hexp
        _ = u ^ d := Real.rpow_natCast u d
        _ ≤ 1 + u ^ d := le_add_of_nonneg_left zero_le_one
  have hexp_d : u ^ d * Real.exp (-u) ≤ (Nat.factorial d : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := u) hu.le d
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at h
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
    simpa [mul_comm] using h
  have h1_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
  have hk_nn : 0 ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * v)) := by positivity
  rw [Real.norm_of_nonneg hk_nn, hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc u ^ ((d : ℝ) / 2) * Real.exp (-u)
      ≤ (1 + u ^ d) * Real.exp (-u) := mul_le_mul_of_nonneg_right hud (Real.exp_pos _).le
    _ = Real.exp (-u) + u ^ d * Real.exp (-u) := by rw [add_mul, one_mul]
    _ ≤ 1 + (Nat.factorial d : ℝ) := add_le_add h1_le hexp_d

private lemma integral_exp_neg_div_volume (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : ℝ} (hv : 0 < v) :
    ∫⁻ x : E, ENNReal.ofReal ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * v))) ∂volume = 1 := by
  set d := Module.finrank ℝ E
  let s : ℝ := √v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hs2 : s ^ 2 = v := Real.sq_sqrt hv.le
  let g : E → ℝ := fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hg_int : Integrable g volume := by
    have hstd : Integrable (fun _ : E ↦ (1 : ℝ)) (stdGaussian E) := integrable_const 1
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E] at hstd
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (by fun_prop : Measurable g).aemeasurable (ae_of_all _ fun x ↦ by positivity)).mp hstd
    simpa [g, smul_eq_mul, mul_one, neg_div] using this
  have hstd1 : ∫ x : E, g x ∂volume = 1 := by
    have := integral_const (1 : ℝ) (μ := stdGaussian E)
    rw [probReal_univ, one_smul, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      TauCeti.Probability.integral_withDensity_ofReal
        (by fun_prop : Measurable g).aemeasurable (ae_of_all _ fun x ↦ by positivity)] at this
    simpa only [smul_eq_mul, mul_one] using this
  let f : E → ℝ := fun x ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v))
  have hf_eq : ∀ x : E, f x = (s ^ d)⁻¹ * g (s⁻¹ • x) := fun x ↦ by
    have hns : ‖s⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / v := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow, hs2,
        div_eq_inv_mul]
    have hpow : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) = (s ^ d)⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    by
      have hv_eq : v = s ^ 2 := hs2.symm
      rw [Real.mul_rpow (by positivity) hv.le, hv_eq, ← Real.rpow_natCast s 2, Nat.cast_ofNat,
        ← Real.rpow_mul hs.le,
        show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg hs.le,
        Real.rpow_natCast, mul_comm]
    dsimp [f, g]
    rw [hns, hpow, show -(‖x‖ ^ 2 / v) / 2 = -‖x‖ ^ 2 / (2 * v) by ring,
      show -‖x‖ ^ 2 / (2 * v) = -(‖x‖ ^ 2) / (2 * v) by ring]
    ring
  have hf_int : Integrable f volume := by
    have hinv : Integrable (fun x : E ↦ g (s⁻¹ • x)) volume :=
      (integrable_comp_smul_iff volume g (inv_ne_zero hs.ne')).mpr hg_int
    simpa only [← hf_eq] using hinv.const_mul (s ^ d)⁻¹
  have hf_val : ∫ x : E, f x ∂volume = 1 := by
    calc ∫ x : E, f x ∂volume
        = (s ^ d)⁻¹ * ∫ x : E, g (s⁻¹ • x) ∂volume := by
          simp_rw [hf_eq]; exact integral_const_mul _ _
      _ = (s ^ d)⁻¹ * (s ^ d * ∫ x : E, g x ∂volume) := by
          rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) g hs.le, smul_eq_mul]
      _ = 1 := by rw [hstd1, mul_one, inv_mul_cancel₀ (pow_ne_zero d hs.ne')]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ by positivity), hf_val,
    ENNReal.ofReal_one]

/-- Every scale mixture of normals (``) with mixing measure `G` carried on
`(0, ∞)` defines a genuine spherical location density on `E`, antitone on `(0, ∞)` (and on
`[0, ∞)` when `v ↦ (2 * π * v) ^ (-d/2)` is integrable near `0`). -/
theorem isSphericalLocationDensity_scaleMixtureNormalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) :
    IsSphericalLocationDensity (scaleMixtureNormalDensity (Module.finrank ℝ E) G) E ∧
      AntitoneOn (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (Set.Ioi 0) := by
  set d := Module.finrank ℝ E
  have hmeas : Measurable (scaleMixtureNormalDensity d G) :=
    measurable_scaleMixtureNormalDensity d G
  have hnn : ∀ t ≥ 0, 0 ≤ scaleMixtureNormalDensity d G t := fun t _ ↦
    scaleMixtureNormalDensity_nonneg d G t
  have hint_t : ∀ t > 0, IntegrableOn (fun v : ℝ ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
      Real.exp (-t / (2 * v))) (Set.Ioi 0) G := fun t ht ↦ by
    refine (integrableOn_const (C := (1 / (Real.pi * t)) ^ ((d : ℝ) / 2) *
      (1 + (Nat.factorial d : ℝ))) (hs := measure_ne_top G _)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact norm_scaledGaussian_kernel_le d ht hv
  have hanti : AntitoneOn (scaleMixtureNormalDensity d G) (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have ht₁' : 0 < t₁ := ht₁
    have ht₂' : 0 < t₂ := ht₂
    simp only [scaleMixtureNormalDensity_def, ht₁', ht₂', ↓reduceIte]
    refine setIntegral_mono_on (hint_t t₂ ht₂) (hint_t t₁ ht₁) measurableSet_Ioi fun v hv ↦ ?_
    have hv' : 0 < v := hv
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity)
  have h0 : (volume : Measure E) {0} = 0 := by
    rw [← Submodule.bot_coe (R := ℝ) (M := E)]
    exact Measure.addHaar_submodule (volume : Measure E) ⊥ bot_ne_top
  have hae_x : ∀ᵐ x : E ∂volume, x ≠ 0 := ae_iff.mpr (by simp [Classical.not_not, h0])
  let K : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((2 * Real.pi * p.2) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * p.2)))
  have hK_meas : Measurable K := by unfold K; fun_prop
  have hprob :
      IsProbabilityMeasure (sphericalLocationMeasure (scaleMixtureNormalDensity d G) (0 : E)) := by
    refine ⟨?_⟩
    rw [sphericalLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcongr : (fun x : E ↦ ENNReal.ofReal (scaleMixtureNormalDensity d G (‖x - (0 : E)‖ ^ 2)))
        =ᵐ[volume] fun x : E ↦ ∫⁻ v : ℝ, K (x, v) ∂(G.restrict (Set.Ioi 0)) := by
      filter_upwards [hae_x] with x hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      simp only [sub_zero, scaleMixtureNormalDensity_def, hsq, ↓reduceIte]
      rw [ofReal_integral_eq_lintegral_ofReal (hint_t _ hsq) ?_]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [lintegral_congr_ae hcongr, lintegral_lintegral_swap hK_meas.aemeasurable]
    have hinner : ∀ v ∈ Set.Ioi (0 : ℝ), (∫⁻ x : E, K (x, v) ∂volume) = 1 := fun v hv ↦
      integral_exp_neg_div_volume E hv
    have hcongr_v : (fun v : ℝ ↦ ∫⁻ x : E, K (x, v) ∂volume) =ᵐ[G.restrict (Set.Ioi 0)]
        fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact hinner v hv
    rw [lintegral_congr_ae hcongr_v, lintegral_const, Measure.restrict_apply_univ]
    have hG_Ioi : G (Set.Ioi (0 : ℝ)) = 1 := by
      have hsum := measure_add_measure_compl (μ := G) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      rw [hG, add_zero, measure_univ] at hsum
      exact hsum
    rw [hG_Ioi, mul_one]
  exact ⟨⟨hmeas, hnn, hprob⟩, hanti⟩

/-- For `0 < Module.finrank ℝ E`, `scaleMixtureNormalDensity (Module.finrank ℝ E) G` defines a
spherical location density antitone on `(0, ∞)` without requiring an explicit `[Nontrivial E]`
typeclass hypothesis. -/
theorem isSphericalLocationDensity_scaleMixtureNormalDensity_of_finrank_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 0 < Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) :
    IsSphericalLocationDensity (scaleMixtureNormalDensity (Module.finrank ℝ E) G) E ∧
      AntitoneOn (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (Set.Ioi 0) :=
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  isSphericalLocationDensity_scaleMixtureNormalDensity hG

private lemma integrable_inv_sq_norm_stdGaussian_of_three_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 3 ≤ Module.finrank ℝ E) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (stdGaussian E) := by
  have hlaw : (stdGaussian E).map (fun x : E ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E) :=
    TauCeti.Probability.stdGaussian_map_norm_sq E
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
  have hint_chi : Integrable (fun w : ℝ ↦ w ^ (-1 : ℝ))
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)) := by
    rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos (-1)]
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)] at hint_chi
  refine hint_chi.congr (ae_of_all _ fun x ↦ ?_)
  simp [Real.rpow_neg_one]

private lemma integrable_scaleMixtureNormalDensity_of_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ x : E, 0 ≤ φ x) (hφ_std : Integrable φ (stdGaussian E)) {c : ℝ → ℝ}
    (hc_nn : ∀ v > 0, 0 ≤ c v) (hc_int : Integrable c G)
    (hφ_scale : ∀ {v : ℝ}, 0 < v → ∀ x : E, φ x = c v * φ ((√v)⁻¹ • x)) :
    Integrable φ
      (sphericalLocationMeasure (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (0 : E)) := by
  set d := Module.finrank ℝ E
  refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hφ_nn), sphericalLocationMeasure_def]
  have hf_meas : Measurable (fun x : E ↦ ENNReal.ofReal
      (scaleMixtureNormalDensity d G (‖x - (0 : E)‖ ^ 2))) :=
    ((measurable_scaleMixtureNormalDensity d G).comp (by fun_prop)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀' hf_meas.aemeasurable
    hφ_meas.ennreal_ofReal.aemeasurable]
  have hint_t : ∀ t > 0, IntegrableOn (fun v : ℝ ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
      Real.exp (-t / (2 * v))) (Set.Ioi 0) G := fun t ht ↦ by
    refine (integrableOn_const (C := (1 / (Real.pi * t)) ^ ((d : ℝ) / 2) *
      (1 + (Nat.factorial d : ℝ))) (hs := measure_ne_top G _)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact norm_scaledGaussian_kernel_le d ht hv
  have h0 : (volume : Measure E) {0} = 0 := by
    rw [← Submodule.bot_coe (R := ℝ) (M := E)]
    exact Measure.addHaar_submodule (volume : Measure E) ⊥ bot_ne_top
  have hae_x : ∀ᵐ x : E ∂volume, x ≠ 0 := ae_iff.mpr (by simp [Classical.not_not, h0])
  let K : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((2 * Real.pi * p.2) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * p.2)))
  have hK_meas : Measurable K := by unfold K; fun_prop
  have hcongr : (fun x : E ↦ ENNReal.ofReal (scaleMixtureNormalDensity d G (‖x - (0 : E)‖ ^ 2)) *
        ENNReal.ofReal (φ x)) =ᵐ[volume]
      fun x : E ↦ ∫⁻ v : ℝ, K (x, v) * ENNReal.ofReal (φ x) ∂(G.restrict (Set.Ioi 0)) := by
    filter_upwards [hae_x] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    simp only [sub_zero, scaleMixtureNormalDensity_def, hsq, ↓reduceIte]
    rw [ofReal_integral_eq_lintegral_ofReal (hint_t _ hsq) ?_]
    · exact (lintegral_mul_const _ (hK_meas.comp (measurable_const.prodMk measurable_id))).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hKφ_meas : Measurable (fun p : E × ℝ ↦ K p * ENNReal.ofReal (φ p.1)) :=
    hK_meas.mul (hφ_meas.ennreal_ofReal.comp measurable_fst)
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hcongr, lintegral_lintegral_swap hKφ_meas.aemeasurable]
  let g : E → ℝ := fun z ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)
  have hgφ_int : Integrable (fun z : E ↦ g z * φ z) volume := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E] at hφ_std
    simpa [g, smul_eq_mul, neg_div] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (by fun_prop : Measurable g).aemeasurable
      (ae_of_all _ fun z ↦ by positivity)).mp hφ_std
  let C : ℝ := ∫ z : E, g z * φ z ∂volume
  have hC_nn : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg (by positivity) (hφ_nn z)
  have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∫⁻ x : E, K (x, v) * ENNReal.ofReal (φ x) ∂volume) = ENNReal.ofReal (C * c v) := by
    intro v hv
    have hv' : 0 < v := hv
    let s : ℝ := √v
    have hs : 0 < s := Real.sqrt_pos.mpr hv'
    have hs2 : s ^ 2 = v := Real.sq_sqrt hv'.le
    let f : E → ℝ := fun x ↦
      ((2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v))) * φ x
    have hf_eq : ∀ x : E, f x = (c v * (s ^ d)⁻¹) * (g (s⁻¹ • x) * φ (s⁻¹ • x)) := fun x ↦ by
      have hns : ‖s⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / v := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow, hs2,
          div_eq_inv_mul]
      have hpow : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) =
          (s ^ d)⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
        have hv_eq : v = s ^ 2 := hs2.symm
        rw [Real.mul_rpow (by positivity) hv'.le, hv_eq, ← Real.rpow_natCast s 2, Nat.cast_ofNat,
          ← Real.rpow_mul hs.le,
          show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg hs.le,
          Real.rpow_natCast, mul_comm]
      have hφx : φ x = c v * φ (s⁻¹ • x) := hφ_scale hv' x
      dsimp only [f, g]
      rw [hφx, hns, hpow, show -(‖x‖ ^ 2 / v) / 2 = -‖x‖ ^ 2 / (2 * v) by ring,
        show -‖x‖ ^ 2 / (2 * v) = -(‖x‖ ^ 2) / (2 * v) by ring]
      ring
    have hf_int : Integrable f volume := by
      have hinv : Integrable (fun x : E ↦ g (s⁻¹ • x) * φ (s⁻¹ • x)) volume :=
        (integrable_comp_smul_iff volume (fun z : E ↦ g z * φ z) (inv_ne_zero hs.ne')).mpr
          hgφ_int
      simpa only [← hf_eq] using hinv.const_mul (c v * (s ^ d)⁻¹)
    have hf_val : ∫ x : E, f x ∂volume = C * c v := by
      calc ∫ x : E, f x ∂volume
          = (c v * (s ^ d)⁻¹) * ∫ x : E, g (s⁻¹ • x) * φ (s⁻¹ • x) ∂volume := by
            simp_rw [hf_eq]; exact integral_const_mul _ _
        _ = (c v * (s ^ d)⁻¹) * (s ^ d * ∫ z : E, g z * φ z ∂volume) := by
            rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
              (fun z ↦ g z * φ z) hs.le, smul_eq_mul]
        _ = C * c v := by
            have hsd : s ^ d ≠ 0 := pow_ne_zero d hs.ne'
            dsimp [C]; field_simp [hsd]
    have hK_eq : (fun x : E ↦ K (x, v) * ENNReal.ofReal (φ x)) =
        fun x : E ↦ ENNReal.ofReal (f x) :=
      funext fun x ↦ (ENNReal.ofReal_mul (by positivity)).symm
    rw [hK_eq, ← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (hφ_nn x)), hf_val]
  have hcongr_v : (fun v : ℝ ↦ ∫⁻ x : E, K (x, v) * ENNReal.ofReal (φ x) ∂volume)
      =ᵐ[G.restrict (Set.Ioi 0)] fun v ↦ ENNReal.ofReal (C * c v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hinner v hv
  rw [lintegral_congr_ae hcongr_v]
  calc (∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * c v) ∂G)
      ≤ ∫⁻ v : ℝ, ENNReal.ofReal (C * c v) ∂G := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v : ℝ, C * c v ∂G) := by
        refine (ofReal_integral_eq_lintegral_ofReal (hc_int.const_mul C) ?_).symm
        have hG_pos : ∀ᵐ v ∂G, 0 < v := ae_iff.mpr hG
        filter_upwards [hG_pos] with v hv
        exact mul_nonneg hC_nn (hc_nn v hv)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Section 2.3.2**: for a scale mixture of normals on a nontrivial space `E` with mixing
probability measure `G` carried on `(0, ∞)` and finite first moment `Integrable id G`, the
squared norm `‖x‖ ^ 2` is integrable at `θ = 0`. -/
theorem integrable_sq_norm_scaleMixtureNormalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0)
    (hG_id : Integrable id G) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (0 : E)) := by
  have hstd : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) := by
    rw [← sphericalLocationMeasure_normal_zero_eq_stdGaussian E]
    exact integrable_sq_norm_normalSphericalDensity
  refine integrable_scaleMixtureNormalDensity_of_scale hG (by fun_prop) (fun _ ↦ sq_nonneg _)
    hstd (c := id) (fun _ hv ↦ hv.le) hG_id (fun {v} hv x ↦ ?_)
  have hs : 0 < √v := Real.sqrt_pos.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
    Real.sq_sqrt hv.le]
  dsimp only [id_eq]
  field_simp [hv.ne']

/-- **Section 2.3.2**: for a scale mixture of normals in dimension `dim_ℝ E ≥ 3` with mixing
probability measure `G` carried on `(0, ∞)` and finite inverse first moment
`Integrable (fun v ↦ v⁻¹) G`, the inverse squared norm `(‖x‖ ^ 2)⁻¹` is integrable at `θ = 0`. -/
theorem integrable_inv_sq_norm_scaleMixtureNormalDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 3 ≤ Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (0 : E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  refine integrable_scaleMixtureNormalDensity_of_scale hG (by fun_prop)
    (fun _ ↦ inv_nonneg.mpr (sq_nonneg _)) (integrable_inv_sq_norm_stdGaussian_of_three_le hd)
    (c := fun v : ℝ ↦ v⁻¹) (fun _ hv ↦ inv_nonneg.mpr hv.le) hG_inv (fun {v} hv x ↦ ?_)
  have hs : 0 < √v := Real.sqrt_pos.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
    Real.sq_sqrt hv.le, mul_inv, inv_inv]
  field_simp [hv.ne']


/-- **Section 2.3.1 (`manuscrit.tex` line 338)**: for `ρ(t) = 2 Φ(t) - 1` (scaled so
`ρ'(0) = √(2/π)` divides out to `ρ'(w) / ρ'(0) = exp(-w²/2)`) and standard normal `N_d(θ, I_d)`
density, the unnormalized moment integral satisfies
$$I_k = \frac{\Gamma(d/2)}{\pi^{d/2}} \mathbb{E}[W^{k - d/2} \rho'(W)]
      = \sqrt{\frac{2}{\pi}} (2\pi)^{-d/2} \int_0^\infty w^{k - 1} e^{-(w + w^2)/2}\, dw,$$
matching `(338)` after dividing out $\rho'_+(0) = \sqrt{2/\pi}$. -/
theorem additiveMomentIntegral_normal_two_mul_cdf_gaussian_sub_one (d : ℕ) (k : ℝ) :
    additiveMomentIntegral (normalSphericalDensity d)
      (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) k =
      (2 / Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Set.Ioi (0 : ℝ), w ^ (k - 1) * Real.exp (-(w + w ^ 2) / 2) := by
  rw [additiveMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hd_eq : deriv (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) w =
      2 * gaussianPDFReal 0 1 w := by
    simpa using ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).const_mul
      2).sub_const 1 |>.deriv
  rw [Set.indicator_of_mem hw, hd_eq, normalSphericalDensity_of_nonneg d hw.le, gaussianPDFReal_def]
  dsimp only
  rw [NNReal.coe_one, mul_one, mul_one, sub_zero, neg_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]
  have h2pi : (2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = (2 / Real.pi) ^ (1 / 2 : ℝ) := by
    have h2' : (2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_sub two_pos 1 (1 / 2 : ℝ)
      norm_num at h
      simpa [div_eq_mul_inv] using h.symm
    rw [Real.div_rpow (by positivity) Real.pi_pos.le,
      Real.mul_rpow (by positivity) Real.pi_pos.le, Real.rpow_neg (by positivity),
      Real.rpow_neg Real.pi_pos.le, ← mul_assoc, h2', ← div_eq_mul_inv]
  have hexp : Real.exp (-(w ^ 2 / 2)) * Real.exp (-w / 2) = Real.exp (-(w + w ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc w ^ (k - 1) * (2 * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(w ^ 2 / 2)))) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-w / 2))
      = (2 * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (w ^ (k - 1) * (Real.exp (-(w ^ 2 / 2)) * Real.exp (-w / 2))) := by ring
    _ = (2 / Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (w ^ (k - 1) * Real.exp (-(w + w ^ 2) / 2)) := by rw [h2pi, hexp]

/-- Unit-slope normalized half-normal CDF loss $\tilde{\rho}(t) = (2\Phi(t) - 1) /
\sqrt{2/\pi}$ (`manuscrit.tex` Section 2.3.1 lines 325, 336), scaled so that
$\tilde{\rho}'(0) = 1$ and $\tilde{\rho}'(w) = e^{-w^2/2}$. -/
def normalizedHalfNormalLoss (t : ℝ) : ℝ :=
  (2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) / (2 / Real.pi) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.normalizedHalfNormalLoss`. -/
lemma normalizedHalfNormalLoss_def (t : ℝ) :
    normalizedHalfNormalLoss t =
      (2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) /
        (2 / Real.pi) ^ (1 / 2 : ℝ) := rfl

private lemma hasDerivAt_normalizedHalfNormalLoss (t : ℝ) :
    HasDerivAt normalizedHalfNormalLoss (Real.exp (-t ^ 2 / 2)) t := by
  set c : ℝ := (2 / Real.pi) ^ (1 / 2 : ℝ)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hbase : HasDerivAt (fun x : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) x - 1)
      (2 * gaussianPDFReal 0 1 t) t := by
    simpa using ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_mul
      2).sub_const 1
  have hdiv : HasDerivAt normalizedHalfNormalLoss ((2 * gaussianPDFReal 0 1 t) / c) t := by
    have hfn : normalizedHalfNormalLoss =
        fun x : ℝ ↦ (2 * ProbabilityTheory.cdf (gaussianReal 0 1) x - 1) / c := by
      funext x
      exact normalizedHalfNormalLoss_def x
    rw [hfn]
    exact hbase.div_const c
  refine hdiv.congr_deriv ?_
  rw [gaussianPDFReal_def]
  dsimp only
  rw [NNReal.coe_one, mul_one, mul_one, sub_zero, neg_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]
  have h2pi : (2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = c := by
    have h2' : (2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_sub two_pos 1 (1 / 2 : ℝ)
      norm_num at h
      simpa [div_eq_mul_inv] using h.symm
    dsimp [c]
    rw [Real.div_rpow (by positivity) Real.pi_pos.le,
      Real.mul_rpow (by positivity) Real.pi_pos.le, Real.rpow_neg (by positivity),
      Real.rpow_neg Real.pi_pos.le, ← mul_assoc, h2', ← div_eq_mul_inv]
  rw [← mul_assoc, h2pi, mul_div_cancel_left₀ _ hc]

/-- The normalized half-normal CDF loss $\tilde{\rho}$ satisfies Condition **C1**
(`IsAdditiveLossFn`) with unit right derivative $\tilde{\rho}'_+(0) = 1$ (`manuscrit.tex`
lines 325, 336). -/
theorem isAdditiveLossFn_normalizedHalfNormalLoss :
    IsAdditiveLossFn normalizedHalfNormalLoss ∧
      derivWithin normalizedHalfNormalLoss (Set.Ici 0) 0 = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt normalizedHalfNormalLoss (Real.exp (-t ^ 2 / 2)) t :=
    hasDerivAt_normalizedHalfNormalLoss
  have hd0 : HasDerivWithinAt normalizedHalfNormalLoss 1 (Set.Ici 0) 0 := by
    simpa using (hderiv 0).hasDerivWithinAt (s := Set.Ici 0)
  have hdw0 : derivWithin normalizedHalfNormalLoss (Set.Ici 0) 0 = 1 :=
    hd0.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hzero : normalizedHalfNormalLoss 0 = 0 := by
    rw [normalizedHalfNormalLoss_def, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    ring
  have hconc : ConcaveOn ℝ (Set.Ici 0) normalizedHalfNormalLoss := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro x hx y _ hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    gcongr
  refine ⟨⟨hzero, hconc, fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt,
    hdw0.symm ▸ hd0, hdw0 ▸ zero_lt_one, fun t _ ↦ ?_⟩, hdw0⟩
  rw [(hderiv t).deriv]
  exact Real.exp_pos _

/-- For standard normal $N_d(\theta, I_d)$ and normalized $\tilde{\rho}$, the exact moment
integral $I_k$ in `(328)` retains the normal normalizing factor $(2\pi)^{-d/2}$:
$$I_k = (2\pi)^{-d/2} \int_0^\infty w^{k-1} e^{-(w + w^2)/2}\, dw.$$ -/
theorem additiveMomentIntegral_normal_normalizedHalfNormalLoss (d : ℕ) (k : ℝ) :
    additiveMomentIntegral (normalSphericalDensity d) normalizedHalfNormalLoss k =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Set.Ioi (0 : ℝ), w ^ (k - 1) * Real.exp (-(w + w ^ 2) / 2) := by
  rw [additiveMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [Set.indicator_of_mem hw, (hasDerivAt_normalizedHalfNormalLoss w).deriv,
    normalSphericalDensity_of_nonneg d hw.le]
  have hexp : Real.exp (-w ^ 2 / 2) * Real.exp (-w / 2) = Real.exp (-(w + w ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc w ^ (k - 1) * Real.exp (-w ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-w / 2))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (w ^ (k - 1) * (Real.exp (-w ^ 2 / 2) * Real.exp (-w / 2))) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (w ^ (k - 1) * Real.exp (-(w + w ^ 2) / 2)) := by rw [hexp]

/-- **Section 2.3.1 Formalization Counterexample (`manuscrit.tex` line 338)**: for
$X \sim N_4(\theta, I_4)$ (`d = 4`), $\omega = 1/2$, and unit-slope normalized
$\tilde{\rho}(t) = (2\Phi(t) - 1) / \sqrt{2/\pi}$, omitting the factor $(2\pi)^{-d/2}$ in
`(338)` (`I_k = ∫_0^∞ w^{k-1} e^{-(w+w^2)/2} dw`) yields a strictly larger value of `(333)`
(`cutoff4`) than the true cutoff `additiveCutoff₄`. -/
theorem not_additiveCutoff₄_normal_normalizedHalfNormalLoss_printed :
    let I₂_printed :=
      ∫ w in Set.Ioi (0 : ℝ), w ^ ((4 : ℝ) / 2 - 1) * Real.exp (-(w + w ^ 2) / 2)
    let I₁_printed :=
      ∫ w in Set.Ioi (0 : ℝ), w ^ ((4 : ℝ) / 2 - 1 - 1) * Real.exp (-(w + w ^ 2) / 2)
    additiveCutoff₄ (1 / 2) (normalSphericalDensity 4) normalizedHalfNormalLoss
        (EuclideanSpace ℝ (Fin 4)) <
      2 * (((4 : ℝ) - 2) / 4) * I₂_printed ^ 2 /
        (((1 / 2 : ℝ) * (Real.Gamma (4 / 2) / Real.pi ^ (4 / 2 : ℝ)) +
          (1 - 1 / 2) * I₂_printed) * I₁_printed) := by
  dsimp only
  set I₂_printed :=
    ∫ w in Set.Ioi (0 : ℝ), w ^ ((4 : ℝ) / 2 - 1) * Real.exp (-(w + w ^ 2) / 2)
  set I₁_printed :=
    ∫ w in Set.Ioi (0 : ℝ), w ^ ((4 : ℝ) / 2 - 1 - 1) * Real.exp (-(w + w ^ 2) / 2)
  let g₂ : ℝ → ℝ := fun w ↦ w * Real.exp (-(w + w ^ 2) / 2)
  let g₁ : ℝ → ℝ := fun w ↦ Real.exp (-(w + w ^ 2) / 2)
  let dom : ℝ → ℝ := fun w ↦ Real.exp (-(1 / 2 : ℝ) * w)
  have hI₂_eq : I₂_printed = ∫ w in Set.Ioi (0 : ℝ), g₂ w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (4 : ℝ) / 2 - 1 = 1 by norm_num, Real.rpow_one]
  have hI₁_eq : I₁_printed = ∫ w in Set.Ioi (0 : ℝ), g₁ w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (4 : ℝ) / 2 - 1 - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  have hdom_int : IntegrableOn dom (Set.Ioi 0) volume :=
    exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) volume := by
    refine hdom_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    have hw_nn : 0 ≤ g₂ w := by dsimp [g₂]; positivity
    rw [Real.norm_of_nonneg hw_nn]
    have hsq : w ≤ Real.exp (w ^ 2 / 2) := by
      have h1 : w ≤ w ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (w - 1)]
      exact h1.trans (Real.add_one_le_exp (w ^ 2 / 2))
    have hexp : Real.exp (-(w + w ^ 2) / 2) = Real.exp (-w ^ 2 / 2) * dom w := by
      dsimp [dom]; rw [← Real.exp_add]; congr 1; ring
    calc g₂ w = (w * Real.exp (-w ^ 2 / 2)) * dom w := by dsimp [g₂]; rw [hexp]; ring
      _ ≤ (Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2)) * dom w := by gcongr
      _ = dom w := by
        rw [← Real.exp_add, show w ^ 2 / 2 + -w ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) volume := by
    refine hdom_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    have hw_nn : 0 ≤ g₁ w := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hw_nn]
    dsimp [g₁, dom]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hI₂_pos : 0 < I₂_printed := by
    rw [hI₂_eq, setIntegral_pos_iff_support_of_nonneg_ae ?_ hg₂_int]
    · have hsup : Function.support g₂ ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext w
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
        intro hw
        exact mul_ne_zero hw.ne' (Real.exp_ne_zero _)
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have : 0 < w := hw
      dsimp [g₂]
      positivity
  have hI₁_pos : 0 < I₁_printed := by
    rw [hI₁_eq, setIntegral_pos_iff_support_of_nonneg_ae ?_ hg₁_int]
    · have hsup : Function.support g₁ ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext w
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
        intro _
        exact Real.exp_ne_zero _
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
      dsimp [g₁]
      exact (Real.exp_pos _).le
  set c : ℝ := (2 * Real.pi) ^ (-(4 : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := by
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [show c = ((2 * Real.pi) ^ (2 : ℝ))⁻¹ by
      dsimp [c]; rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow h2pi (by norm_num))
  rw [additiveCutoff₄_def]
  dsimp only
  rw [finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat]
  rw [additiveMomentIntegral_normal_normalizedHalfNormalLoss 4 ((4 : ℝ) / 2),
    additiveMomentIntegral_normal_normalizedHalfNormalLoss 4 ((4 : ℝ) / 2 - 1)]
  simp only [Nat.cast_ofNat]
  set G : ℝ := Real.Gamma (4 / 2) / Real.pi ^ (4 / 2 : ℝ)
  have hG_pos : 0 < G :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hLHS_eq :
      2 * (((4 : ℝ) - 2) / 4) * (c * I₂_printed) ^ 2 /
          (((1 / 2 : ℝ) * G + (1 - 1 / 2) * (c * I₂_printed)) * (c * I₁_printed)) =
        2 * (((4 : ℝ) - 2) / 4) * I₂_printed ^ 2 /
          (((1 / 2 : ℝ) * (G / c) + (1 - 1 / 2) * I₂_printed) * I₁_printed) := by
    have hden1 : (1 / 2 : ℝ) * G + (1 - 1 / 2) * (c * I₂_printed) ≠ 0 := by positivity
    have hden2 : (1 / 2 : ℝ) * (G / c) + (1 - 1 / 2) * I₂_printed ≠ 0 := by positivity
    field_simp [hc_pos.ne', hI₁_pos.ne', hden1, hden2]
  change 2 * (((4 : ℝ) - 2) / 4) * (c * I₂_printed) ^ 2 /
      (((1 / 2 : ℝ) * G + (1 - 1 / 2) * (c * I₂_printed)) * (c * I₁_printed)) < _
  rw [hLHS_eq]
  have hG_lt : G < G / c := (lt_div_iff₀ hc_pos).mpr (by nlinarith)
  have hden_pos : 0 < ((1 / 2 : ℝ) * G + (1 - 1 / 2) * I₂_printed) * I₁_printed := by positivity
  have hden_lt :
      ((1 / 2 : ℝ) * G + (1 - 1 / 2) * I₂_printed) * I₁_printed <
        ((1 / 2 : ℝ) * (G / c) + (1 - 1 / 2) * I₂_printed) * I₁_printed := by
    gcongr
  have hnum_pos : 0 < 2 * (((4 : ℝ) - 2) / 4) * I₂_printed ^ 2 := by positivity
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

/-- **Section 3.2.1 (`manuscrit.tex` line 462)**: for $\ell(t) = 2 \Phi(t) - 1$, $\omega \in [0,
1)$,
and any spherical location density `f` on `E` (`Nontrivial E`) with $\mathbb{E}_0[\|X\|^{-2}] <
\infty$,
the composite cutoff equals
$$a_0 = \frac{2(d - 2)}{d} \frac{\mathbb{E}_0[\exp(-(1-\omega)^2 \|X\|^4 / 2)]}
{\mathbb{E}_0[\|X\|^{-2} \exp(-(1-\omega)^2 \|X\|^4 / 2)]}.$$ -/
theorem compositeCutoff_of_two_mul_cdf_gaussian_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    compositeCutoff ω f
        (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) E =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
        (∫ x : E, Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
          ∂sphericalLocationMeasure f (0 : E)) /
        (∫ x : E, (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
          ∂sphericalLocationMeasure f (0 : E)) := by
  have hℓ := isCompositeLossFn_two_mul_cdf_gaussian_sub_one
  rw [compositeCutoff_eq_ratio hω hf hinv0 hℓ]
  set c : ℝ := 2 * (Real.sqrt (2 * Real.pi * 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hderiv_val : ∀ x : E,
      deriv (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1)
        ((1 - ω) * ‖x‖ ^ 2) =
      c * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2)) := fun x ↦ by
    have hd := ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((1 - ω) * ‖x‖ ^ 2)).const_mul 2).sub_const 1 |>.deriv
    rw [hd, gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, mul_one, sub_zero]
    dsimp [c]; rw [mul_one, ← mul_assoc, ← neg_div]; congr 4 <;> ring
  have hnum : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator
        (deriv (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1))
        ((1 - ω) * ‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) =
      c * ∫ x : E, Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure f (0 : E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 :=
      mul_pos (sub_pos.mpr hω.2) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [Set.indicator_of_mem hpos, hderiv_val]
  have hden : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator
        (deriv (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1))
        ((1 - ω) * ‖x‖ ^ 2) / ‖x‖ ^ 2 ∂sphericalLocationMeasure f (0 : E)) =
      c * ∫ x : E, (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure f (0 : E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 :=
      mul_pos (sub_pos.mpr hω.2) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [Set.indicator_of_mem hpos, hderiv_val, div_eq_mul_inv]
    ring
  rw [hnum, hden]
  set I₁ := ∫ x : E, (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
    ∂sphericalLocationMeasure f (0 : E)
  by_cases hI₁ : I₁ = 0
  · simp [hI₁]
  · field_simp [hc_pos.ne', hI₁]

end NormalAndScaleMixtures

section DominanceAndMinimaxApplications

/-! ### 1. Normal Model $N_d(\theta, I_d)$ (Sections 2.3.1 and 3.2.1) -/

/-- **Theorem 2.1 (``) for $N_d(\theta, I_d)$**: for
`4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, additive loss `ρ` satisfying **C1**, Baranchik weight
`s`, and `0 < a < additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E`,
`baranchikEstimator ω a s` strictly dominates `id` under `additiveBalancedRisk`. -/
theorem dominatesUnder_additiveBalancedRisk_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ s : ℝ → ℝ}
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E) :
    DominatesUnder
      (additiveBalancedRisk ω ρ id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (baranchikEstimator ω a s) id :=
  dominatesUnder_additiveBalancedRisk_baranchik_id hd hω
    (isSphericalLocationDensity_normalSphericalDensity E)
    integrable_sq_norm_normalSphericalDensity
    (integrable_inv_sq_norm_normalSphericalDensity hd) hρ hs ha_pos ha_lt

/-- **Deterministic minimaxity for $N_d(\theta, I_d)$**: every Baranchik estimator with
`0 < a ≤ additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E` is minimax among
`AdditiveBalancedIntegrable` estimators under $N_d(\theta, I_d)$. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_normal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ρ s : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E) :
    IsMinimaxDetEstimator
      (additiveBalancedRisk ω ρ id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (AdditiveBalancedIntegrable ω ρ id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (baranchikEstimator ω a s) :=
  isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitone hd hω
    (isSphericalLocationDensity_normalSphericalDensity E) (antitoneOn_normalSphericalDensity _)
    integrable_sq_norm_normalSphericalDensity
    (integrable_inv_sq_norm_normalSphericalDensity hd) hρ hs ha_pos ha_le

/-- **Markov-kernel minimaxity for $N_d(\theta, I_d)$**: every Baranchik estimator with
`0 < a ≤ additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E` minimizes the
worst-case `additiveBalancedKernelRisk` over all Markov kernels `κ : Kernel E E`. -/
theorem iSup_additiveBalancedKernelRisk_baranchik_le_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ s : ℝ → ℝ}
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω (normalSphericalDensity (Module.finrank ℝ E)) ρ E)
    (κ : Kernel E E) [IsMarkovKernel κ] :
    ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id
        (sphericalLocationKernel (normalSphericalDensity (Module.finrank ℝ E))
          (isSphericalLocationDensity_normalSphericalDensity E))
        (Kernel.deterministic (baranchikEstimator ω a s)
          (measurable_baranchikEstimator ω a hs)) θ ≤
      ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id
        (sphericalLocationKernel (normalSphericalDensity (Module.finrank ℝ E))
          (isSphericalLocationDensity_normalSphericalDensity E)) κ θ :=
  iSup_additiveBalancedKernelRisk_baranchik_le_of_antitone hd hω
    (isSphericalLocationDensity_normalSphericalDensity E) (antitoneOn_normalSphericalDensity _)
    integrable_sq_norm_normalSphericalDensity
    (integrable_inv_sq_norm_normalSphericalDensity hd) hρ hs ha_pos ha_le κ

/-- Strict positivity of `additiveCutoff₄` for $N_d(\theta, I_d)$ and the normalized half-normal
CDF loss $\tilde{\rho}(t) = (2\Phi(t) - 1) / \sqrt{2/\pi}$ when `4 ≤ Module.finrank ℝ E` and
`ω ∈ [0, 1)`. -/
theorem additiveCutoff₄_normal_normalizedHalfNormalLoss_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) :
    0 < additiveCutoff₄ ω (normalSphericalDensity (Module.finrank ℝ E))
      normalizedHalfNormalLoss E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hf := isSphericalLocationDensity_normalSphericalDensity E
  have hinv := integrable_inv_sq_norm_normalSphericalDensity hd
  have hρ := isAdditiveLossFn_normalizedHalfNormalLoss
  rw [← additiveCutoff₂_eq_additiveCutoff₄ ω hf hρ.1 hρ.2,
    ← additiveCutoff₁_eq_additiveCutoff₂ ω hf hρ.1 hinv]
  exact additiveCutoff₁_pos hd hω hf hρ.1 hinv

/-- **Section 2.3.1 specialization**: under $N_d(\theta, I_d)$ (`d ≥ 4`) and unit-slope
normalized half-normal CDF loss `normalizedHalfNormalLoss`, `baranchikEstimator ω a s` dominates
`id` whenever `0 < a < additiveCutoff₄ ω (normalSphericalDensity d) normalizedHalfNormalLoss E`.
-/
theorem dominatesUnder_additiveBalancedRisk_normal_normalizedHalfNormalLoss {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {s : ℝ → ℝ} (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₄ ω (normalSphericalDensity (Module.finrank ℝ E))
      normalizedHalfNormalLoss E) :
    DominatesUnder
      (additiveBalancedRisk ω normalizedHalfNormalLoss id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (baranchikEstimator ω a s) id :=
  dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₄ hd hω
    (isSphericalLocationDensity_normalSphericalDensity E)
    integrable_sq_norm_normalSphericalDensity
    (integrable_inv_sq_norm_normalSphericalDensity hd)
    isAdditiveLossFn_normalizedHalfNormalLoss.1 isAdditiveLossFn_normalizedHalfNormalLoss.2
    hs ha_pos ha_lt

/-- Exact Theorem 2.1 cutoff for $X \sim N_4(\theta, I_4)$ and reflected exponential loss
$\rho(t) = 1 - e^{-t}$: $a_0(\omega) = \frac{2}{3(1 + 8\omega)}$. -/
theorem additiveCutoff₁_normal_one_sub_exp_four {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) :
    additiveCutoff₁ ω (normalSphericalDensity 4) (fun t : ℝ ↦ 1 - Real.exp (-t))
        (EuclideanSpace ℝ (Fin 4)) =
      2 / (3 * (1 + 8 * ω)) := by
  let E₄ := EuclideanSpace ℝ (Fin 4)
  let ρ₁ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hdim : Module.finrank ℝ E₄ = 4 := finrank_euclideanSpace_fin
  have hf0 : IsSphericalLocationDensity (normalSphericalDensity (Module.finrank ℝ E₄)) E₄ :=
    isSphericalLocationDensity_normalSphericalDensity E₄
  have hf : IsSphericalLocationDensity (normalSphericalDensity 4) E₄ := by
    rwa [hdim] at hf0
  have hinv0 : Integrable (fun x : E₄ ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E₄)) (0 : E₄)) :=
    integrable_inv_sq_norm_normalSphericalDensity (E := E₄) (by rw [hdim])
  have hinv : Integrable (fun x : E₄ ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄)) := by
    rwa [hdim] at hinv0
  have hρ : IsAdditiveLossFn ρ₁ := by
    simpa [ρ₁] using isAdditiveLossFn_one_sub_exp (α := 1) one_pos
  have hder : ∀ t : ℝ, HasDerivAt ρ₁ (Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_neg t).exp.const_sub (1 : ℝ)
  have hdw : derivWithin ρ₁ (Set.Ici 0) 0 = 1 := by
    simpa using (hder 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hlaw : (sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄)).map
      (fun x : E₄ ↦ ‖x‖ ^ 2) = gammaMeasure 2 (1 / 2) := by
    have hstd : sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E₄)) (0 : E₄) =
        stdGaussian E₄ := sphericalLocationMeasure_normal_zero_eq_stdGaussian E₄
    have h0 : sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄) = stdGaussian E₄ := by
      rwa [hdim] at hstd
    rw [h0, TauCeti.Probability.stdGaussian_map_norm_sq E₄, hdim,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by norm_num)]
    norm_num
  have hK : additiveTiltingNormConst E₄ (normalSphericalDensity 4) ρ₁ = 1 / 9 := by
    rw [additiveTiltingNormConst_eq_integral_deriv]
    have hrew : (fun x : E₄ ↦ deriv ρ₁ (‖x‖ ^ 2)) = fun x : E₄ ↦ Real.exp (-(‖x‖ ^ 2)) :=
      funext fun x ↦ (hder _).deriv
    rw [hrew, ← integral_map (f := fun w : ℝ ↦ Real.exp (-w))
      (by fun_prop : Measurable fun x : E₄ ↦ ‖x‖ ^ 2).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), hlaw]
    have hmgf : (∫ w : ℝ, Real.exp (-w) ∂gammaMeasure 2 (1 / 2)) =
        mgf id (gammaMeasure 2 (1 / 2)) (-1) := by
      simp [mgf]
    rw [hmgf, TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by norm_num)
      (by norm_num : (-1 : ℝ) < 1 / 2)]
    norm_num
  have hJ : (∫ x : E₄, (Set.Ioi (0 : ℝ)).indicator (deriv ρ₁) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄)) = 1 / 6 := by
    have hae : (fun x : E₄ ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ₁) (‖x‖ ^ 2) / ‖x‖ ^ 2)
        =ᵐ[sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄)]
        fun x : E₄ ↦ Real.exp (-(‖x‖ ^ 2)) * (‖x‖ ^ 2)⁻¹ := by
      filter_upwards [ae_ne_zero_sphericalLocationMeasure (normalSphericalDensity 4) (0 : E₄)]
        with x hx
      rw [Set.indicator_of_mem (sq_pos_of_pos (norm_pos_iff.mpr hx)), (hder _).deriv,
        div_eq_mul_inv]
    rw [integral_congr_ae hae, ← integral_map (f := fun w : ℝ ↦ Real.exp (-w) * w⁻¹)
      (by fun_prop : Measurable fun x : E₄ ↦ ‖x‖ ^ 2).aemeasurable
      ((by fun_prop : Measurable fun w : ℝ ↦ Real.exp (-w) * w⁻¹).aestronglyMeasurable), hlaw,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (a := 2) (r := 1 / 2)
        (by norm_num) (by norm_num)]
    have hmgf1 : mgf id (gammaMeasure 1 (1 / 2)) (-1) = 1 / 3 := by
      rw [TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by norm_num)
        (by norm_num : (-1 : ℝ) < 1 / 2)]
      norm_num
    have hmgf1_int : mgf id (gammaMeasure 1 (1 / 2)) (-1) =
        ∫ w in Set.Ioi (0 : ℝ),
          ((1 / 2 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * w ^ ((1 : ℝ) - 1) *
            Real.exp (-(1 / 2 * w))) • Real.exp (-1 * w) := by
      rw [mgf, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (a := 1) (r := 1 / 2)
        (by norm_num) (by norm_num)]
      rfl
    have hcongr :
        (∫ w in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) ^ (2 : ℝ) / Real.Gamma 2 * w ^ ((2 : ℝ) - 1) *
            Real.exp (-(1 / 2 * w))) • (Real.exp (-w) * w⁻¹)) =
          (1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ),
            ((1 / 2 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * w ^ ((1 : ℝ) - 1) *
              Real.exp (-(1 / 2 * w))) • Real.exp (-1 * w) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw0 : 0 < w := hw
      have hG2 : Real.Gamma 2 = 1 := by simp
      simp only [smul_eq_mul, Real.Gamma_one, hG2, sub_self, Real.rpow_zero, mul_one, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hrexp : Real.exp (-1 * w) = Real.exp (-w) := by ring_nf
      rw [hrexp]
      field_simp [hw0.ne']
      ring
    rw [hcongr, ← hmgf1_int, hmgf1]
    norm_num
  rw [additiveCutoff₁_eq_additiveCutoff₂ ω hf hρ hinv, additiveCutoff₂_def]
  dsimp only
  rw [hdim, hK, hJ, hdw]
  have h18 : 1 + 8 * ω ≠ 0 := by linarith [hω.1]
  field_simp [h18]
  ring

/-- **Concrete non-$C^2$ Baranchik witness (`isBaranchikWeight_min_one`)**: on
`EuclideanSpace ℝ (Fin 4)` under $N_4(\theta, I_4)$, $\omega = 1/2$, $\rho(t) = 1 - e^{-t}$,
$s(t) = \min(t, 1)$, and $a = 1/10 < 2/15$, `baranchikEstimator (1 / 2) (1 / 10) (min · 1)`
strictly dominates `id` under `additiveBalancedRisk`. -/
theorem dominatesUnder_additiveBalancedRisk_normal_min_one_witness :
    DominatesUnder
      (additiveBalancedRisk (1 / 2) (fun t : ℝ ↦ 1 - Real.exp (-t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4))
          (normalSphericalDensity 4)))
      (baranchikEstimator (1 / 2) (1 / 10) (fun t : ℝ ↦ min t 1)) id := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hω : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hρ : IsAdditiveLossFn (fun t : ℝ ↦ 1 - Real.exp (-t)) := by
    simpa using isAdditiveLossFn_one_sub_exp (α := 1) one_pos
  have hcut : (1 / 10 : ℝ) < additiveCutoff₁ (1 / 2)
      (normalSphericalDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))
      (fun t : ℝ ↦ 1 - Real.exp (-t)) (EuclideanSpace ℝ (Fin 4)) := by
    rw [hdim, additiveCutoff₁_normal_one_sub_exp_four hω]
    norm_num
  have hdom := dominatesUnder_additiveBalancedRisk_normal (E := EuclideanSpace ℝ (Fin 4))
    (by omega) hω hρ isBaranchikWeight_min_one (by norm_num) hcut
  rwa [hdim] at hdom

/-- Strict positivity of the closed-form Section 3.2.1 cutoff for $\ell(t) = 2\Phi(t) - 1$
whenever `4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, and $\mathbb{E}_0[\|X\|^{-2}] < \infty$. -/
theorem compositeCutoff_two_mul_cdf_gaussian_sub_one_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    0 < compositeCutoff ω f
      (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  rw [compositeCutoff_of_two_mul_cdf_gaussian_sub_one hω hf hinv0]
  let g₁ : E → ℝ := fun x ↦ Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
  let g₂ : E → ℝ := fun x ↦ (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
  have hg₁_int : Integrable g₁ (sphericalLocationMeasure f (0 : E)) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity))
  have hg₁_pos : 0 < ∫ x : E, g₁ x ∂sphericalLocationMeasure f (0 : E) := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hg₁_int).mpr ?_
    have hsup : Function.support g₁ = Set.univ := by
      ext x; simp [g₁, (Real.exp_pos _).ne']
    rw [hsup, measure_univ]; exact zero_lt_one
  have hg₂_int : Integrable g₂ (sphericalLocationMeasure f (0 : E)) :=
    hinv0.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      dsimp only [g₂]
      rw [Real.norm_of_nonneg (by positivity)]
      calc (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
          ≤ (‖x‖ ^ 2)⁻¹ * 1 := by
            gcongr
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = (‖x‖ ^ 2)⁻¹ := mul_one _)
  have hg₂_pos : 0 < ∫ x : E, g₂ x ∂sphericalLocationMeasure f (0 : E) := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ by positivity) hg₂_int).mpr ?_
    have hae : ∀ᵐ x : E ∂sphericalLocationMeasure f (0 : E), x ∈ Function.support g₂ := by
      filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      exact (mul_pos (inv_pos.mpr hsq) (Real.exp_pos _)).ne'
    have h1 : sphericalLocationMeasure f (0 : E) (Function.support g₂) = 1 := by
      rw [← measure_univ (μ := sphericalLocationMeasure f (0 : E))]
      exact measure_congr (eventuallyEqSet_univ.mpr hae)
    rw [h1]; exact zero_lt_one
  have hd_cast : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hd_sub : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by linarith
  positivity

/-- **Theorem 3.1 (``) for $N_d(\theta, I_d)$**: for
`4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, composite loss `ℓ` satisfying **C3**, Baranchik weight
`s`, and `0 < a < compositeCutoff ω (normalSphericalDensity (Module.finrank ℝ E)) ℓ E`,
`baranchikEstimator ω a s` strictly dominates `id` under `compositeBalancedRisk`. -/
theorem dominatesUnder_compositeBalancedRisk_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ℓ s : ℝ → ℝ}
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoff ω (normalSphericalDensity (Module.finrank ℝ E)) ℓ E) :
    DominatesUnder
      (compositeBalancedRisk ω ℓ id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (baranchikEstimator ω a s) id :=
  dominatesUnder_compositeBalancedRisk_baranchik_id hd hω
    (isSphericalLocationDensity_normalSphericalDensity E)
    integrable_sq_norm_normalSphericalDensity
    (integrable_inv_sq_norm_normalSphericalDensity hd) hℓ hs ha_pos ha_lt

/-- **Section 3.2.1 specialization for $N_d(\theta, I_d)$**: under $\ell(t) = 2\Phi(t) - 1$,
`baranchikEstimator ω a s` dominates `id` whenever `0 < a` is strictly below the closed-form
ratio cutoff from `compositeCutoff_of_two_mul_cdf_gaussian_sub_one`. -/
theorem dominatesUnder_compositeBalancedRisk_normal_two_mul_cdf_gaussian_sub_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {s : ℝ → ℝ} (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (∫ x : E, Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E)) /
      (∫ x : E, (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure (normalSphericalDensity (Module.finrank ℝ E)) (0 : E))) :
    DominatesUnder
      (compositeBalancedRisk ω
        (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) id id
        (sphericalLocationMeasure (E := E) (normalSphericalDensity (Module.finrank ℝ E))))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [← compositeCutoff_of_two_mul_cdf_gaussian_sub_one hω
    (isSphericalLocationDensity_normalSphericalDensity E)
    (integrable_inv_sq_norm_normalSphericalDensity hd)] at ha_lt
  exact dominatesUnder_compositeBalancedRisk_normal hd hω
    isCompositeLossFn_two_mul_cdf_gaussian_sub_one hs ha_pos ha_lt

/-! ### 2. Scale Mixtures of Normals (Sections 2.3.2 and 3.2.1) -/

/-- **Theorem 2.1 (``) for scale mixtures of normals
(``)**: for `4 ≤ Module.finrank ℝ E`, mixing probability measure `G`
carried on `(0, ∞)` with `Integrable id G` and `Integrable (fun v ↦ v⁻¹) G`, `ω ∈ [0, 1)`,
additive loss `ρ` satisfying **C1**, Baranchik weight `s`, and
`0 < a < additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E`,
`baranchikEstimator ω a s` strictly dominates `id` under `additiveBalancedRisk`. -/
theorem dominatesUnder_additiveBalancedRisk_scaleMixtureNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_id : Integrable id G)
    (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ρ s : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E) :
    DominatesUnder
      (additiveBalancedRisk ω ρ id id
        (sphericalLocationMeasure (E := E) (scaleMixtureNormalDensity (Module.finrank ℝ E) G)))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  exact dominatesUnder_additiveBalancedRisk_baranchik_id hd hω
    (isSphericalLocationDensity_scaleMixtureNormalDensity hG).1
    (integrable_sq_norm_scaleMixtureNormalDensity hG hG_id)
    (integrable_inv_sq_norm_scaleMixtureNormalDensity (by omega) hG hG_inv)
    hρ hs ha_pos ha_lt

/-- **Deterministic minimaxity for scale mixtures of normals**: every Baranchik estimator with
`0 < a ≤ additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E` is minimax
among `AdditiveBalancedIntegrable` estimators. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_scaleMixtureNormal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_id : Integrable id G)
    (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ρ s : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E) :
    IsMinimaxDetEstimator
      (additiveBalancedRisk ω ρ id id
        (sphericalLocationMeasure (E := E) (scaleMixtureNormalDensity (Module.finrank ℝ E) G)))
      (AdditiveBalancedIntegrable ω ρ id id
        (sphericalLocationMeasure (E := E) (scaleMixtureNormalDensity (Module.finrank ℝ E) G)))
      (baranchikEstimator ω a s) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hsm := isSphericalLocationDensity_scaleMixtureNormalDensity (E := E) hG
  exact isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitoneOn_Ioi hd hω hsm.1 hsm.2
    (integrable_sq_norm_scaleMixtureNormalDensity hG hG_id)
    (integrable_inv_sq_norm_scaleMixtureNormalDensity (by omega) hG hG_inv)
    hρ hs ha_pos ha_le

/-- **Markov-kernel minimaxity for scale mixtures of normals**: every Baranchik estimator with
`0 < a ≤ additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E` minimizes the
worst-case `additiveBalancedKernelRisk` over all Markov kernels `κ : Kernel E E`. -/
theorem iSup_additiveBalancedKernelRisk_baranchik_le_scaleMixtureNormal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_id : Integrable id G)
    (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ρ s : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ρ E)
    (κ : Kernel E E) [IsMarkovKernel κ] :
    ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id
        (sphericalLocationKernel (scaleMixtureNormalDensity (Module.finrank ℝ E) G)
          (isSphericalLocationDensity_scaleMixtureNormalDensity_of_finrank_pos
            (by omega) hG).1)
        (Kernel.deterministic (baranchikEstimator ω a s)
          (measurable_baranchikEstimator ω a hs)) θ ≤
      ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id
        (sphericalLocationKernel (scaleMixtureNormalDensity (Module.finrank ℝ E) G)
          (isSphericalLocationDensity_scaleMixtureNormalDensity_of_finrank_pos
            (by omega) hG).1) κ θ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hsm := isSphericalLocationDensity_scaleMixtureNormalDensity_of_finrank_pos (E := E)
    (by omega) hG
  exact iSup_additiveBalancedKernelRisk_baranchik_le_of_antitoneOn_Ioi hd hω hsm.1 hsm.2
    (integrable_sq_norm_scaleMixtureNormalDensity hG hG_id)
    (integrable_inv_sq_norm_scaleMixtureNormalDensity (by omega) hG hG_inv)
    hρ hs ha_pos ha_le κ

/-- **Theorem 3.1 (``) for scale mixtures of normals
(``)**: for `4 ≤ Module.finrank ℝ E`, mixing probability measure `G`
carried on `(0, ∞)` with `Integrable id G` and `Integrable (fun v ↦ v⁻¹) G`, `ω ∈ [0, 1)`,
composite loss `ℓ` satisfying **C3**, Baranchik weight `s`, and
`0 < a < compositeCutoff ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ℓ E`,
`baranchikEstimator ω a s` strictly dominates `id` under `compositeBalancedRisk`. -/
theorem dominatesUnder_compositeBalancedRisk_scaleMixtureNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_id : Integrable id G)
    (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ℓ s : ℝ → ℝ} (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoff ω (scaleMixtureNormalDensity (Module.finrank ℝ E) G) ℓ E) :
    DominatesUnder
      (compositeBalancedRisk ω ℓ id id
        (sphericalLocationMeasure (E := E) (scaleMixtureNormalDensity (Module.finrank ℝ E) G)))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  exact dominatesUnder_compositeBalancedRisk_baranchik_id hd hω
    (isSphericalLocationDensity_scaleMixtureNormalDensity hG).1
    (integrable_sq_norm_scaleMixtureNormalDensity hG hG_id)
    (integrable_inv_sq_norm_scaleMixtureNormalDensity (by omega) hG hG_inv)
    hℓ hs ha_pos ha_lt

/-- **Section 3.2.1 specialization for scale mixtures of normals**: under
$\ell(t) = 2\Phi(t) - 1$, `baranchikEstimator ω a s` dominates `id` whenever `0 < a` is strictly
below the closed-form ratio cutoff from `compositeCutoff_of_two_mul_cdf_gaussian_sub_one`. -/
theorem dominatesUnder_compositeBalancedRisk_scaleMixtureNormal_two_mul_cdf_gaussian_sub_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : G (Set.Ioi (0 : ℝ))ᶜ = 0) (hG_id : Integrable id G)
    (hG_inv : Integrable (fun v : ℝ ↦ v⁻¹) G) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {s : ℝ → ℝ} (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (∫ x : E, Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (0 : E)) /
      (∫ x : E, (‖x‖ ^ 2)⁻¹ * Real.exp (-((1 - ω) ^ 2 * (‖x‖ ^ 2) ^ 2 / 2))
        ∂sphericalLocationMeasure (scaleMixtureNormalDensity (Module.finrank ℝ E) G) (0 : E))) :
    DominatesUnder
      (compositeBalancedRisk ω
        (fun t : ℝ ↦ 2 * ProbabilityTheory.cdf (gaussianReal 0 1) t - 1) id id
        (sphericalLocationMeasure (E := E) (scaleMixtureNormalDensity (Module.finrank ℝ E) G)))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [← compositeCutoff_of_two_mul_cdf_gaussian_sub_one hω
    (isSphericalLocationDensity_scaleMixtureNormalDensity hG).1
    (integrable_inv_sq_norm_scaleMixtureNormalDensity (by omega) hG hG_inv)] at ha_lt
  exact dominatesUnder_compositeBalancedRisk_scaleMixtureNormal hd hG hG_id hG_inv hω
    isCompositeLossFn_two_mul_cdf_gaussian_sub_one hs ha_pos ha_lt

end DominanceAndMinimaxApplications

end Papers.arxiv_2102_13083
