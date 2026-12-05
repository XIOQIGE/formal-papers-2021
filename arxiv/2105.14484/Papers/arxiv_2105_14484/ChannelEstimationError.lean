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

public import Papers.arxiv_2105_14484.ChannelDistributions
public import Papers.arxiv_2105_14484.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-! # Channel Estimation Error Analysis and Proposition 5 Disproof
Formalization of SISO channel estimation error power, asymptotics, ergodic rate comparisons,
noisy random-training `O(N)` upper bound, and Proposition 5 disproof (`arXiv:2105.14484v1`). -/

public section
noncomputable section
namespace Papers.arxiv_2105_14484

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Unit Normalization and Noisy-Aligned Complex Gaussian Expectation -/

/-- Unit-modulus normalization of a complex number, returning `0` at `0`. -/
def unitNormalize (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
/-- Unfolding formula for `unitNormalize`. -/
theorem unitNormalize_def (z : ℂ) : unitNormalize z = z / (‖z‖ : ℂ) := by rfl
/-- Unit normalization of `0` is `0`. -/
@[simp, grind =] theorem unitNormalize_zero : unitNormalize 0 = 0 := by simp [unitNormalize_def]
/-- Measurability of `unitNormalize`. -/
@[fun_prop] theorem measurable_unitNormalize : Measurable unitNormalize := by
  rw [show unitNormalize = fun z ↦ z / (‖z‖ : ℂ) from funext unitNormalize_def]; fun_prop
/-- Unit normalization commutes with complex conjugation. -/
theorem unitNormalize_star (z : ℂ) : unitNormalize (star z) = star (unitNormalize z) := by
  simp [unitNormalize_def]
/-- Unit normalization distributes over complex multiplication. -/
theorem unitNormalize_mul (z w : ℂ) :
    unitNormalize (z * w) = unitNormalize z * unitNormalize w := by
  by_cases hz : z = 0; · simp [hz]
  by_cases hw : w = 0; · simp [hw]
  simp only [unitNormalize_def, norm_mul, Complex.ofReal_mul]; ring
/-- Norm of `unitNormalize z` equals `1` for nonzero `z`. -/
theorem norm_unitNormalize_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖unitNormalize z‖ = 1 := by
  rw [unitNormalize_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]
/-- Norm of `unitNormalize z` is always at most `1`. -/
theorem norm_unitNormalize_le (z : ℂ) : ‖unitNormalize z‖ ≤ 1 := by
  by_cases hz : z = 0; · simp [hz]
  exact (norm_unitNormalize_of_ne_zero hz).le
/-- Multiplying `unitNormalize z` by `star z` yields `(‖z‖ : ℂ)`. -/
theorem unitNormalize_mul_star_self (z : ℂ) : unitNormalize z * star z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0; · simp [hz]
  rw [unitNormalize_def, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
/-- Multiplying `star (unitNormalize z)` by `unitNormalize z` yields `1` for nonzero `z`. -/
theorem star_unitNormalize_mul_self {z : ℂ} (hz : z ≠ 0) :
    star (unitNormalize z) * unitNormalize z = 1 := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [unitNormalize_def, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
    Complex.conj_mul', sq, div_self (mul_ne_zero hnz hnz)]
/-- Scaling by a strictly positive real scalar preserves `unitNormalize`. -/
theorem unitNormalize_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    unitNormalize ((r : ℂ) * z) = unitNormalize z := by
  rw [unitNormalize_mul, unitNormalize_def, Complex.norm_real, Real.norm_of_nonneg hr.le,
    div_self (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]

private lemma ae_of_hasLaw_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {X : Ω → α} (hX : HasLaw X ν μ) {p : α → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ᵐ z ∂ν, p z) : ∀ᵐ ω ∂μ, p (X ω) := by
  rw [ae_iff, show {ω | ¬ p (X ω)} = X ⁻¹' ({z | p z}ᶜ) from rfl,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hp.compl, hX.map_eq]; exact ae_iff.mp h
private lemma ae_norm_one_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℂ}
    (hφ : HasLaw φ unitPhaseMeasure μ) : ∀ᵐ ω ∂μ, ‖φ ω‖ = 1 :=
  ae_of_hasLaw_ae hφ (measurableSet_eq_fun measurable_norm measurable_const)
    ae_norm_eq_one_unitPhaseMeasure
private lemma integral_norm_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℂ} {ρ : ℝ} (hX : HasLaw X (scaledComplexGaussianMeasure ρ) μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ρ ^ 2 := by
  rw [show (fun ω ↦ ‖X ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ X from rfl,
    hX.integral_comp (by fun_prop), integral_norm_sq_scaledComplexGaussianMeasure]
private def gaussianRotMap (r ρ σ : ℝ) (w : Fin 2 → ℂ) : ℂ × ℂ :=
  (((ρ ^ 2 / r : ℝ) : ℂ) * w 0 - ((ρ * σ / r : ℝ) : ℂ) * w 1,
   ((σ ^ 2 / r : ℝ) : ℂ) * w 0 + ((ρ * σ / r : ℝ) : ℂ) * w 1)
private lemma gaussianRotMap_sum {ρ σ : ℝ} (hpos : 0 < ρ ^ 2 + σ ^ 2) (w : Fin 2 → ℂ) :
    (gaussianRotMap (Real.sqrt (ρ ^ 2 + σ ^ 2)) ρ σ w).1 +
      (gaussianRotMap (Real.sqrt (ρ ^ 2 + σ ^ 2)) ρ σ w).2 =
      ((Real.sqrt (ρ ^ 2 + σ ^ 2) : ℝ) : ℂ) * w 0 := by
  simp only [gaussianRotMap]
  have hid : ((ρ ^ 2 / Real.sqrt (ρ ^ 2 + σ ^ 2) + σ ^ 2 / Real.sqrt (ρ ^ 2 + σ ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (ρ ^ 2 + σ ^ 2) : ℝ) : ℂ) := by
    congr 1; field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
  push_cast at hid ⊢; linear_combination w 0 * hid
private lemma properComplexGaussian_pair_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h ε : Ω → ℂ} {ρ σ : ℝ} (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    HasLaw (fun ω ↦ (h ω, ε ω)) ((Measure.pi fun _ : Fin 2 ↦ stdComplexGaussianMeasure).map
      (gaussianRotMap (Real.sqrt (ρ ^ 2 + σ ^ 2)) ρ σ)) μ := by
  have _ := hh.isProbabilityMeasure; let r := Real.sqrt (ρ ^ 2 + σ ^ 2)
  have hnorm_c : (r : ℂ)⁻¹ ^ 2 * ((ρ : ℂ) ^ 2 + (σ : ℂ) ^ 2) = 1 := by
    norm_cast; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let U : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ)⁻¹ • !![(ρ : ℂ), -(σ : ℂ); (σ : ℂ), (ρ : ℂ)]
  have hU_cov : U * Uᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
    · linear_combination hnorm_c
    · ring
    · ring
    · linear_combination hnorm_c
  have haff : (properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).map (fun w ↦ U *ᵥ w) =
      properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 := by
    simpa [hU_cov] using TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
      Matrix.PosSemidef.one U 0
  let P2 : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
  have hind_pi :
      (fun z : Fin 2 → ℂ ↦ (ρ : ℂ) * z 0) ⟂ᵢ[P2] (fun z : Fin 2 → ℂ ↦ (σ : ℂ) * z 1) :=
    ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
      (fun _ ↦ aemeasurable_id)).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      (measurable_const_mul (ρ : ℂ)) (measurable_const_mul (σ : ℂ))
  have hlaw (i : Fin 2) (c : ℝ) : HasLaw (fun z : Fin 2 → ℂ ↦ (c : ℂ) * z i)
      (scaledComplexGaussianMeasure c) P2 :=
    (HasLaw.mk (by fun_prop) (scaledComplexGaussianMeasure_def c).symm).comp
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hprod_law := (hind_pi.hasLaw_prod (hlaw 0 ρ) (hlaw 1 σ)).map_eq
  change Measure.map (fun z : Fin 2 → ℂ ↦ ((ρ : ℂ) * z 0, (σ : ℂ) * z 1)) P2 = _ at hprod_law
  rw [show P2 = Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) from rfl,
    ← properComplexGaussianMeasure_zero_one_eq_pi (Fin 2), ← haff,
    Measure.map_map (by fun_prop) (by fun_prop)] at hprod_law
  have hcomp : (fun w : Fin 2 → ℂ ↦ ((ρ : ℂ) * w 0, (σ : ℂ) * w 1)) ∘ (fun w ↦ U *ᵥ w) =
      gaussianRotMap r ρ σ := by
    funext w; ext <;> simp [U, gaussianRotMap, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hcomp, properComplexGaussianMeasure_zero_one_eq_pi (Fin 2)] at hprod_law
  exact ⟨hh.aemeasurable.prodMk hε.aemeasurable,
    (hind.hasLaw_prod hh hε).map_eq.trans hprod_law.symm⟩

/-- Sum of two independent scaled complex Gaussians has scale `√(ρ^2 + σ^2)`. -/
theorem hasLaw_add_scaledComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h ε : Ω → ℂ} {ρ σ : ℝ} (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    HasLaw (fun ω ↦ h ω + ε ω) (scaledComplexGaussianMeasure (Real.sqrt (ρ ^ 2 + σ ^ 2))) μ := by
  let r := Real.sqrt (ρ ^ 2 + σ ^ 2)
  have hsum := (HasLaw.mk (by fun_prop : Measurable fun p : ℂ × ℂ ↦ p.1 + p.2).aemeasurable
    rfl).comp (properComplexGaussian_pair_law hpos hind hh hε)
  refine ⟨hsum.aemeasurable, hsum.map_eq.trans ?_⟩
  rw [Measure.map_map (by fun_prop) (by unfold gaussianRotMap; fun_prop),
    show (fun p : ℂ × ℂ ↦ p.1 + p.2) ∘ gaussianRotMap r ρ σ = fun w ↦ (r : ℂ) * w 0 from
      funext (gaussianRotMap_sum hpos),
    show (fun w : Fin 2 → ℂ ↦ (r : ℂ) * w 0) = (fun z : ℂ ↦ (r : ℂ) * z) ∘ (fun w ↦ w 0)
      from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval _ 0).map_eq, scaledComplexGaussianMeasure_def]
/-- Sum of two independent non-degenerate scaled complex Gaussians is almost surely nonzero. -/
theorem ae_add_ne_zero_scaledComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h ε : Ω → ℂ} {ρ σ : ℝ} (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) : ∀ᵐ ω ∂μ, h ω + ε ω ≠ 0 :=
  ae_of_hasLaw_ae (hasLaw_add_scaledComplexGaussian hpos hind hh hε)
    (measurableSet_singleton (0 : ℂ)).compl
    (ae_ne_zero_scaledComplexGaussianMeasure (Real.sqrt_pos.mpr hpos).ne')

/-- Expectation of `unitNormalize (star (h ω) + star (ε ω)) * h ω`. -/
theorem integral_unitNormalize_star_add_mul_scaledComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h ε : Ω → ℂ} {ρ σ : ℝ}
    (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    ∫ ω, unitNormalize (star (h ω) + star (ε ω)) * h ω ∂μ =
      ((Real.sqrt Real.pi * ρ ^ 2 / (2 * Real.sqrt (ρ ^ 2 + σ ^ 2)) : ℝ) : ℂ) := by
  let r := Real.sqrt (ρ ^ 2 + σ ^ 2)
  let f : ℂ × ℂ → ℂ := fun p ↦ unitNormalize (star p.1 + star p.2) * p.1
  let P2 : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
  have hf_meas : Measurable f := by unfold f; fun_prop
  change ∫ ω, (f ∘ fun ω ↦ (h ω, ε ω)) ω ∂μ = _
  rw [(properComplexGaussian_pair_law hpos hind hh hε).integral_comp hf_meas.aestronglyMeasurable,
    integral_map (by unfold gaussianRotMap; fun_prop) hf_meas.aestronglyMeasurable]
  have hid_rew : (fun w : Fin 2 → ℂ ↦ f (gaussianRotMap r ρ σ w)) = fun w ↦
      (((ρ ^ 2 / r : ℝ) : ℂ) * (‖w 0‖ : ℂ) -
        ((ρ * σ / r : ℝ) : ℂ) * (star (unitNormalize (w 0)) * w 1)) := by
    funext w
    have hnorm_u : unitNormalize (star (gaussianRotMap r ρ σ w).1 +
        star (gaussianRotMap r ρ σ w).2) = star (unitNormalize (w 0)) := by
      rw [← star_add, gaussianRotMap_sum hpos, unitNormalize_star,
        unitNormalize_ofReal_mul (Real.sqrt_pos.mpr hpos)]
    have hsw : star (unitNormalize (w 0)) * w 0 = (‖w 0‖ : ℂ) := by
      simpa [star_mul, star_star, mul_comm] using congrArg star (unitNormalize_mul_star_self (w 0))
    dsimp only [f]; rw [hnorm_u]
    change star (unitNormalize (w 0)) *
      (((ρ ^ 2 / r : ℝ) : ℂ) * w 0 - ((ρ * σ / r : ℝ) : ℂ) * w 1) = _
    rw [mul_sub, ← mul_assoc, mul_comm (star (unitNormalize (w 0))) _, mul_assoc, hsw,
      ← mul_assoc, mul_comm (star (unitNormalize (w 0))) _, mul_assoc]
  have hlaw (i : Fin 2) : HasLaw (fun w : Fin 2 → ℂ ↦ w i) stdComplexGaussianMeasure P2 :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hw0_n : Integrable (fun w : Fin 2 → ℂ ↦ ‖w 0‖) P2 :=
    (hlaw 0).integrable_fun_comp (by simpa using integrable_norm_scaledComplexGaussianMeasure 1)
  have hw0_int : Integrable (fun w : Fin 2 → ℂ ↦ (‖w 0‖ : ℂ)) P2 :=
    Complex.ofRealCLM.integrable_comp hw0_n
  have hu0_int : Integrable (fun w : Fin 2 → ℂ ↦ star (unitNormalize (w 0))) P2 :=
    Integrable.of_bound (by fun_prop : Measurable fun w : Fin 2 → ℂ ↦
      star (unitNormalize (w 0))).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w ↦ by
        rw [norm_star]; exact norm_unitNormalize_le (w 0))
  have hw1_int : Integrable (fun w : Fin 2 → ℂ ↦ w 1) P2 :=
    (hlaw 1).integrable_fun_comp (by simpa using integrable_id_scaledComplexGaussianMeasure 1)
  have hind_01 :
      (fun w : Fin 2 → ℂ ↦ star (unitNormalize (w 0))) ⟂ᵢ[P2] (fun w : Fin 2 → ℂ ↦ w 1) :=
    ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
      (fun _ ↦ aemeasurable_id)).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      (continuous_star.measurable.comp measurable_unitNormalize) measurable_id
  have huw_int : Integrable (fun w : Fin 2 → ℂ ↦ star (unitNormalize (w 0)) * w 1) P2 :=
    hind_01.integrable_mul hu0_int hw1_int
  rw [hid_rew, integral_sub (hw0_int.const_mul _) (huw_int.const_mul _), integral_const_mul,
    integral_const_mul, hind_01.integral_fun_mul_eq_mul_integral hu0_int.aestronglyMeasurable
      hw1_int.aestronglyMeasurable, (hlaw 1).integral_eq,
    show ∫ z, z ∂stdComplexGaussianMeasure = 0 by
      simpa using integral_id_scaledComplexGaussianMeasure 1, mul_zero, mul_zero, sub_zero]
  change ((ρ ^ 2 / r : ℝ) : ℂ) * ∫ w : Fin 2 → ℂ, Complex.ofRealCLM ‖w 0‖ ∂P2 = _
  rw [Complex.ofRealCLM.integral_comp_comm hw0_n,
    show (fun w : Fin 2 → ℂ ↦ ‖w 0‖) = norm ∘ (fun w ↦ w 0) from rfl,
    (hlaw 0).integral_comp (by fun_prop), integral_norm_stdComplexGaussianMeasure]
  change ((ρ ^ 2 / r : ℝ) : ℂ) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) = _; push_cast [r]; ring

private lemma integrable_unitNormalize_star_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h ε : Ω → ℂ} {ρ σ : ℝ} (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    Integrable (fun ω ↦ unitNormalize (star (h ω) + star (ε ω)) * h ω) μ :=
  (hh.integrable (integrable_id_scaledComplexGaussianMeasure ρ)).mono
    ((by fun_prop : Measurable fun p : ℂ × ℂ ↦ unitNormalize (star p.1 + star p.2) * p.1)
      |>.comp_aemeasurable (hh.aemeasurable.prodMk hε.aemeasurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitNormalize_le _))
/-- Expectation of `star (unitNormalize (star (h ω) + star (ε ω)) * h ω)`. -/
theorem integral_unitNormalize_add_mul_star_scaledComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h ε : Ω → ℂ} {ρ σ : ℝ}
    (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    ∫ ω, star (unitNormalize (star (h ω) + star (ε ω)) * h ω) ∂μ =
      ((Real.sqrt Real.pi * ρ ^ 2 / (2 * Real.sqrt (ρ ^ 2 + σ ^ 2)) : ℝ) : ℂ) := by
  change ∫ ω, starRingEnd ℂ (unitNormalize (star (h ω) + star (ε ω)) * h ω) ∂μ = _
  rw [integral_conj, integral_unitNormalize_star_add_mul_scaledComplexGaussian hpos hind hh hε,
    Complex.conj_ofReal]
/-- Real part of `star (unitNormalize (star (h ω) + star (ε ω)) * h ω)` expectation. -/
theorem integral_re_unitNormalize_add_mul_star_scaledComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h ε : Ω → ℂ} {ρ σ : ℝ}
    (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    ∫ ω, (star (unitNormalize (star (h ω) + star (ε ω)) * h ω)).re ∂μ =
      Real.sqrt Real.pi * ρ ^ 2 / (2 * Real.sqrt (ρ ^ 2 + σ ^ 2)) := by
  simp_rw [Complex.star_def, Complex.conj_re]
  change ∫ ω, Complex.reCLM (unitNormalize (star (h ω) + star (ε ω)) * h ω) ∂μ = _
  rw [Complex.reCLM.integral_comp_comm (integrable_unitNormalize_star_add_mul hh hε),
    integral_unitNormalize_star_add_mul_scaledComplexGaussian hpos hind hh hε]; rfl
/-- Imaginary part of `star (unitNormalize (star (h ω) + star (ε ω)) * h ω)` has mean `0`. -/
theorem integral_im_unitNormalize_add_mul_star_scaledComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h ε : Ω → ℂ} {ρ σ : ℝ}
    (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    ∫ ω, (star (unitNormalize (star (h ω) + star (ε ω)) * h ω)).im ∂μ = 0 := by
  simp_rw [Complex.star_def, Complex.conj_im]
  change ∫ ω, -Complex.imCLM (unitNormalize (star (h ω) + star (ε ω)) * h ω) ∂μ = _
  rw [integral_neg, Complex.imCLM.integral_comp_comm (integrable_unitNormalize_star_add_mul hh hε),
    integral_unitNormalize_star_add_mul_scaledComplexGaussian hpos hind hh hε]
  simp only [Complex.imCLM_apply, Complex.ofReal_im, neg_zero]

/-! ### 2. Channel Estimation Protocol Power, Asymptotics, and Rate Comparisons -/

/-- Phase-shift weight computed from estimated reflected and direct channel coefficients. -/
def estPhaseShift (h_hat_rn h_hat_d : ℂ) : ℂ :=
  (star h_hat_rn * h_hat_d) / (‖star h_hat_rn * h_hat_d‖ : ℂ)
/-- Unfolding formula for `estPhaseShift`. -/
theorem estPhaseShift_def (h_hat_rn h_hat_d : ℂ) :
    estPhaseShift h_hat_rn h_hat_d =
      (star h_hat_rn * h_hat_d) / (‖star h_hat_rn * h_hat_d‖ : ℂ) := by rfl
/-- Factorization of `estPhaseShift` into unit normalizations. -/
@[simp, grind =] theorem estPhaseShift_eq_unitNormalize (h_hat_rn h_hat_d : ℂ) :
    estPhaseShift h_hat_rn h_hat_d = unitNormalize (star h_hat_rn) * unitNormalize h_hat_d := by
  rw [estPhaseShift_def, ← unitNormalize_def, unitNormalize_mul]
/-- Complex conjugation commutes with `estPhaseShift`. -/
theorem estPhaseShift_star (a b : ℂ) :
    estPhaseShift (star a) (star b) = star (estPhaseShift a b) := by
  simp only [estPhaseShift_eq_unitNormalize, star_mul, unitNormalize_star, star_star, mul_comm]

/-- Closed-form average received power under imperfect channel estimation. -/
def estProtocolPowerFormula (P : ℝ) (N : ℕ) (ρ_r ρ_d σ_r σ_d : ℝ) : ℝ :=
  P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 + Real.pi * (N : ℝ) * ρ_r ^ 2 * ρ_d ^ 2 /
    (2 * Real.sqrt ((ρ_r ^ 2 + σ_r ^ 2) * (ρ_d ^ 2 + σ_d ^ 2))) +
    Real.pi * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 4 / (4 * (ρ_r ^ 2 + σ_r ^ 2)))
/-- Unfolding formula for `estProtocolPowerFormula`. -/
theorem estProtocolPowerFormula_def (P : ℝ) (N : ℕ) (ρ_r ρ_d σ_r σ_d : ℝ) :
    estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d =
      P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 + Real.pi * (N : ℝ) * ρ_r ^ 2 * ρ_d ^ 2 /
        (2 * Real.sqrt ((ρ_r ^ 2 + σ_r ^ 2) * (ρ_d ^ 2 + σ_d ^ 2))) +
        Real.pi * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 4 / (4 * (ρ_r ^ 2 + σ_r ^ 2))) := by rfl

private lemma memLp_two_scaledComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℂ} {ρ : ℝ} (hX : HasLaw X (scaledComplexGaussianMeasure ρ) μ) : MemLp X 2 μ :=
  (memLp_two_iff_integrable_sq_norm hX.aemeasurable.aestronglyMeasurable).mpr
    (hX.integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure ρ))
private lemma norm_sq_finsetSum_add {N : ℕ} (X : Fin N → ℂ) (Y : ℂ) :
    ‖(∑ n : Fin N, X n) + Y‖ ^ 2 = (∑ n : Fin N, ‖X n‖ ^ 2) +
      (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (star (X n) * X m).re) +
      ‖Y‖ ^ 2 + 2 * ∑ n : Fin N, (star (X n) * Y).re := by
  have hsq (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re,
    ← hsq Y, star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_congr rfl fun n _ ↦ show (star Y * X n).re = (star (X n) * Y).re by
      simp [Complex.mul_re]; ring,
    show ∑ n : Fin N, ∑ m : Fin N, (star (X n) * X m).re = (∑ n : Fin N, ‖X n‖ ^ 2) +
      ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (star (X n) * X m).re by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), ← hsq (X n)],
    ← Finset.mul_sum]; ring
private lemma integral_re_star_mul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : X ⟂ᵢ[μ] Y)
    {mx my : ℝ} (hx : ∫ ω, X ω ∂μ = (mx : ℂ)) (hy : ∫ ω, Y ω ∂μ = (my : ℂ)) :
    Integrable (fun ω ↦ (star (X ω) * Y ω).re) μ ∧ ∫ ω, (star (X ω) * Y ω).re ∂μ = mx * my := by
  have hint : Integrable (fun ω ↦ star (X ω) * Y ω) μ := hX.star.integrable_mul hY
  have hind_mul : ∫ ω, star (X ω) * Y ω ∂μ = (∫ ω, star (X ω) ∂μ) * ∫ ω, Y ω ∂μ :=
    (hind.comp continuous_star.measurable measurable_id).integral_fun_mul_eq_mul_integral
      hX.aestronglyMeasurable.star hY.aestronglyMeasurable
  refine ⟨hint.re, ?_⟩
  rw [← RCLike.re_eq_complex_re, integral_re hint, hind_mul,
    show ∫ ω, star (X ω) ∂μ = (mx : ℂ) by
      change ∫ ω, starRingEnd ℂ (X ω) ∂μ = _; rw [integral_conj, hx, Complex.conj_ofReal],
    hy, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
private lemma integral_norm_sq_sum_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {X : Fin N → Ω → ℂ} {Y : Ω → ℂ} (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (hXX : ∀ {n m : Fin N}, n ≠ m → X n ⟂ᵢ[μ] X m) (hXY : ∀ n : Fin N, X n ⟂ᵢ[μ] Y)
    {vx vy : ℝ} (hvx : ∀ n, ∫ ω, ‖X n ω‖ ^ 2 ∂μ = vx) (hvy : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = vy)
    {mx my : ℝ} (hmx : ∀ n, ∫ ω, X n ω ∂μ = (mx : ℂ)) (hmy : ∫ ω, Y ω ∂μ = (my : ℂ)) :
    Integrable (fun ω ↦ ‖(∑ n : Fin N, X n ω) + Y ω‖ ^ 2) μ ∧
      ∫ ω, ‖(∑ n : Fin N, X n ω) + Y ω‖ ^ 2 ∂μ =
        (N : ℝ) * vx + vy + (N : ℝ) * ((N : ℝ) - 1) * mx ^ 2 + 2 * (N : ℝ) * mx * my := by
  have htot : MemLp (fun ω ↦ (∑ n : Fin N, X n ω) + Y ω) 2 μ :=
    (memLp_finsetSum Finset.univ fun n _ ↦ hX n).add hY
  refine ⟨(memLp_two_iff_integrable_sq_norm htot.aestronglyMeasurable).mp htot, ?_⟩
  have hX_sq (n) : Integrable (fun ω ↦ ‖X n ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hX n).aestronglyMeasurable).mp (hX n)
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hXY_p (n) := integral_re_star_mul_eq (hX n) hY (hXY n) (hmx n) hmy
  have hXX_int (n m) : Integrable (fun ω ↦ (star (X n ω) * X m ω).re) μ :=
    ((hX n).star.integrable_mul (hX m)).re
  have h1 : Integrable (fun ω ↦ ∑ n : Fin N, ‖X n ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun n _ ↦ hX_sq n
  have h2 : Integrable (fun ω ↦ ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
      (star (X n ω) * X m ω).re) μ := integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum (Finset.univ.erase n) fun m _ ↦ hXX_int n m
  have h3 : Integrable (fun ω ↦ 2 * ∑ n : Fin N, (star (X n ω) * Y ω).re) μ :=
    (integrable_finsetSum Finset.univ fun n _ ↦ (hXY_p n).1).const_mul 2
  rw [show (fun ω ↦ ‖(∑ n : Fin N, X n ω) + Y ω‖ ^ 2) = fun ω ↦ (∑ n : Fin N, ‖X n ω‖ ^ 2) +
      (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (star (X n ω) * X m ω).re) +
      ‖Y ω‖ ^ 2 + 2 * ∑ n : Fin N, (star (X n ω) * Y ω).re from
      funext fun ω ↦ norm_sq_finsetSum_add (fun n ↦ X n ω) (Y ω),
    integral_add ((h1.fun_add h2).fun_add hY_sq) h3, integral_add (h1.fun_add h2) hY_sq,
    integral_add h1 h2, integral_finsetSum Finset.univ fun n _ ↦ hX_sq n,
    integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum (Finset.univ.erase n) fun m _ ↦ hXX_int n m,
    integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ (hXY_p n).1]
  simp_rw [hvx, hvy, fun n ↦ (hXY_p n).2, fun n : Fin N ↦ show
      ∫ ω, ∑ m ∈ Finset.univ.erase n, (star (X n ω) * X m ω).re ∂μ = ((N : ℝ) - 1) * mx ^ 2 by
      rw [integral_finsetSum _ fun m _ ↦ hXX_int n m, Finset.sum_congr rfl fun m hm ↦
          (integral_re_star_mul_eq (hX n) (hX m) (hXX (Finset.mem_erase.mp hm).1.symm)
            (hmx n) (hmx m)).2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ n),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos n), Nat.cast_one]; ring,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
private lemma alignedProduct_props {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h ε : Ω → ℂ} {ρ σ : ℝ} (hpos : 0 < ρ ^ 2 + σ ^ 2) (hind : h ⟂ᵢ[μ] ε)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ)
    (hε : HasLaw ε (scaledComplexGaussianMeasure σ) μ) :
    MemLp (fun ω ↦ unitNormalize (star (h ω) + star (ε ω)) * h ω) 2 μ ∧
      (∫ ω, ‖unitNormalize (star (h ω) + star (ε ω)) * h ω‖ ^ 2 ∂μ = ρ ^ 2) ∧
      (∫ ω, unitNormalize (star (h ω) + star (ε ω)) * h ω ∂μ =
        ((Real.sqrt Real.pi * ρ ^ 2 / (2 * Real.sqrt (ρ ^ 2 + σ ^ 2)) : ℝ) : ℂ)) := by
  have hae : (fun ω ↦ ‖unitNormalize (star (h ω) + star (ε ω)) * h ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖h ω‖ ^ 2 := by
    filter_upwards [ae_add_ne_zero_scaledComplexGaussian hpos hind hh hε] with ω hω
    rw [norm_mul, norm_unitNormalize_of_ne_zero (by rw [← star_add]; exact star_ne_zero.mpr hω),
      one_mul]
  exact ⟨(memLp_two_scaledComplexGaussian hh).mono ((by fun_prop : Measurable fun p : ℂ × ℂ ↦
      unitNormalize (star p.1 + star p.2) * p.1).comp_aemeasurable
        (hh.aemeasurable.prodMk hε.aemeasurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitNormalize_le _)),
    by rw [integral_congr_ae hae, integral_norm_sq_of_hasLaw hh],
    integral_unitNormalize_star_add_mul_scaledComplexGaussian hpos hind hh hε⟩

/-- Closed-form average received power under imperfect SISO channel estimation. -/
theorem proposition_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {P ρ_r ρ_d σ_r σ_d : ℝ} (hr : 0 < ρ_r ^ 2 + σ_r ^ 2) (hd : 0 < ρ_d ^ 2 + σ_d ^ 2)
    {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {ε_r : Fin N → Ω → ℂ} {ε_d : Ω → ℂ}
    (hindep : iIndepFun (Sum.elim h_r (Sum.elim (fun _ : Unit ↦ h_d)
      (Sum.elim ε_r (fun _ : Unit ↦ ε_d)))) μ)
    (hh_r : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hh_d : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hε_r : ∀ n : Fin N, HasLaw (ε_r n) (scaledComplexGaussianMeasure σ_r) μ)
    (hε_d : HasLaw ε_d (scaledComplexGaussianMeasure σ_d) μ) :
    P * ∫ ω, ‖(∑ n : Fin N,
      estPhaseShift (h_r n ω + ε_r n ω) (h_d ω + ε_d ω) * h_r n ω) + h_d ω‖ ^ 2 ∂μ =
      estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d := by
  let ι := Fin N ⊕ Unit ⊕ Fin N ⊕ Unit
  have hF_meas : ∀ i : ι, AEMeasurable (Sum.elim h_r (Sum.elim (fun _ : Unit ↦ h_d)
      (Sum.elim ε_r (fun _ : Unit ↦ ε_d))) i) μ := by
    rintro (n | ⟨_⟩ | n | ⟨_⟩); exacts [(hh_r n).aemeasurable, hh_d.aemeasurable,
      (hε_r n).aemeasurable, hε_d.aemeasurable]
  let X : Fin N → Ω → ℂ := fun n ω ↦ unitNormalize (star (h_r n ω) + star (ε_r n ω)) * h_r n ω
  let Y : Ω → ℂ := fun ω ↦ unitNormalize (star (h_d ω) + star (ε_d ω)) * h_d ω
  have hind_r (n : Fin N) : h_r n ⟂ᵢ[μ] ε_r n :=
    hindep.indepFun (by simp : (Sum.inl n : ι) ≠ Sum.inr (Sum.inr (Sum.inl n)))
  have hind_d : h_d ⟂ᵢ[μ] ε_d :=
    hindep.indepFun (by simp : (Sum.inr (Sum.inl ()) : ι) ≠ Sum.inr (Sum.inr (Sum.inr ())))
  have hrot_ae : (fun ω ↦ ‖(∑ n : Fin N,
      estPhaseShift (h_r n ω + ε_r n ω) (h_d ω + ε_d ω) * h_r n ω) + h_d ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖(∑ n : Fin N, X n ω) + Y ω‖ ^ 2 := by
    filter_upwards [ae_add_ne_zero_scaledComplexGaussian hd hind_d hh_d hε_d] with ω hω
    let u := unitNormalize (h_d ω + ε_d ω)
    rw [← show star u * ((∑ n : Fin N,
        estPhaseShift (h_r n ω + ε_r n ω) (h_d ω + ε_d ω) * h_r n ω) + h_d ω) =
        (∑ n : Fin N, X n ω) + Y ω by
      rw [mul_add, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [estPhaseShift_eq_unitNormalize, ← mul_assoc, ← mul_assoc, mul_comm (star u) _,
          mul_assoc (unitNormalize (star (h_r n ω + ε_r n ω))),
          star_unitNormalize_mul_self hω, mul_one, star_add]
      · dsimp only [Y, u]; rw [← unitNormalize_star, star_add],
      norm_mul, norm_star, norm_unitNormalize_of_ne_zero hω, one_mul]
  have hXp := fun n : Fin N ↦ alignedProduct_props hr (hind_r n) (hh_r n) (hε_r n)
  have hYp := alignedProduct_props hd hind_d hh_d hε_d
  have hm_prod : Measurable (fun p : ℂ × ℂ ↦ unitNormalize (star p.1 + star p.2) * p.1) := by
    fun_prop
  have hint := (integral_norm_sq_sum_add_of_indep (fun n ↦ (hXp n).1) hYp.1
    (fun {n m} hnm ↦ (hindep.indepFun_prodMk_prodMk₀ hF_meas (Sum.inl n)
      (Sum.inr (Sum.inr (Sum.inl n))) (Sum.inl m) (Sum.inr (Sum.inr (Sum.inl m)))
      (by simp [hnm]) (by simp) (by simp) (by simp [hnm])).comp hm_prod hm_prod)
    (fun n ↦ (hindep.indepFun_prodMk_prodMk₀ hF_meas (Sum.inl n) (Sum.inr (Sum.inr (Sum.inl n)))
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr (Sum.inr ())))
      (by simp) (by simp) (by simp) (by simp)).comp hm_prod hm_prod)
    (fun n ↦ (hXp n).2.1) hYp.2.1 (fun n ↦ (hXp n).2.2) hYp.2.2).2
  rw [integral_congr_ae hrot_ae, hint, estProtocolPowerFormula_def]; congr 1
  rw [Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), div_pow, mul_pow, mul_pow,
    Real.sq_sqrt Real.pi_nonneg, Real.sq_sqrt hr.le]
  field_simp [Real.sqrt_pos.mpr hr |>.ne', Real.sqrt_pos.mpr hd |>.ne']
  simp only [Real.sq_sqrt Real.pi_nonneg]; ring

/-- Conjugate-channel form of the imperfect channel-estimation received power identity. -/
theorem proposition_4_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {P ρ_r ρ_d σ_r σ_d : ℝ} (hr : 0 < ρ_r ^ 2 + σ_r ^ 2) (hd : 0 < ρ_d ^ 2 + σ_d ^ 2)
    {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {ε_r : Fin N → Ω → ℂ} {ε_d : Ω → ℂ}
    (hindep : iIndepFun (Sum.elim h_r (Sum.elim (fun _ : Unit ↦ h_d)
      (Sum.elim ε_r (fun _ : Unit ↦ ε_d)))) μ)
    (hh_r : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hh_d : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hε_r : ∀ n : Fin N, HasLaw (ε_r n) (scaledComplexGaussianMeasure σ_r) μ)
    (hε_d : HasLaw ε_d (scaledComplexGaussianMeasure σ_d) μ) :
    P * ∫ ω, ‖(∑ n : Fin N,
      estPhaseShift (star (h_r n ω) + star (ε_r n ω))
        (star (h_d ω) + star (ε_d ω)) * star (h_r n ω)) + star (h_d ω)‖ ^ 2 ∂μ =
      estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d := by
  rw [show (fun ω ↦ ‖(∑ n : Fin N, estPhaseShift (star (h_r n ω) + star (ε_r n ω))
        (star (h_d ω) + star (ε_d ω)) * star (h_r n ω)) + star (h_d ω)‖ ^ 2) =
      fun ω ↦ ‖(∑ n : Fin N,
        estPhaseShift (h_r n ω + ε_r n ω) (h_d ω + ε_d ω) * h_r n ω) + h_d ω‖ ^ 2 from
      funext fun ω ↦ by
        rw [← norm_star ((∑ n : Fin N, estPhaseShift (h_r n ω + ε_r n ω)
          (h_d ω + ε_d ω) * h_r n ω) + h_d ω)]
        congr 2; simp only [star_add, star_sum, star_mul]
        refine congrArg (· + _) (Finset.sum_congr rfl fun n _ ↦ ?_)
        rw [← star_add, ← star_add, estPhaseShift_star, mul_comm]]
  exact proposition_4 hr hd hindep hh_r hh_d hε_r hε_d

/-- Noiseless (`σ_r = 0`, `σ_d = 0`) specialization of `estProtocolPowerFormula`. -/
theorem proposition_4_noiseless (P : ℝ) (N : ℕ) {ρ_r ρ_d : ℝ} (hr : 0 ≤ ρ_r) (hd : 0 ≤ ρ_d) :
    estProtocolPowerFormula P N ρ_r ρ_d 0 0 =
      P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 + (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d +
        (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2) := by
  rw [estProtocolPowerFormula_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    show Real.sqrt (ρ_r ^ 2 * ρ_d ^ 2) = ρ_r * ρ_d by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hr hd)]]
  congr 1; by_cases hrr : ρ_r = 0; · simp [hrr]
  by_cases hdd : ρ_d = 0; · simp [hdd]; field_simp [hrr]
  field_simp [hrr, hdd]

/-- High-error limit of `estProtocolPowerFormula` as `σ_r, σ_d → ∞`. -/
theorem proposition_4_tendsto_highError (P : ℝ) (N : ℕ) (ρ_r ρ_d : ℝ) :
    Filter.Tendsto (fun σ : ℝ × ℝ ↦ estProtocolPowerFormula P N ρ_r ρ_d σ.1 σ.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2))) := by
  have h_r2 : Filter.Tendsto (fun σ : ℝ × ℝ ↦ ρ_r ^ 2 + σ.1 ^ 2)
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := Filter.tendsto_atTop_add_const_left _
    (ρ_r ^ 2) ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Filter.tendsto_fst)
  have h_d2 : Filter.Tendsto (fun σ : ℝ × ℝ ↦ ρ_d ^ 2 + σ.2 ^ 2)
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := Filter.tendsto_atTop_add_const_left _
    (ρ_d ^ 2) ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Filter.tendsto_snd)
  simpa only [estProtocolPowerFormula_def, add_zero, Function.comp_apply] using
    (((tendsto_const_nhds (x := (N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2)).add
      ((tendsto_const_nhds (x := Real.pi * (N : ℝ) * ρ_r ^ 2 * ρ_d ^ 2)).div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          (Real.tendsto_sqrt_atTop.comp (h_r2.atTop_mul_atTop₀ h_d2))))).add
      ((tendsto_const_nhds (x := Real.pi * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 4)).div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) h_r2))).const_mul P

/-- Asymptotic power ratio as `N → ∞`: `P_u / P_{u,optimal} → ρ_r^2 / (ρ_r^2 + σ_r^2)`. -/
theorem corollary_4_1 {P ρ_r ρ_d σ_r σ_d : ℝ} (hP : 0 < P) (hρ_r : 0 < ρ_r) :
    Filter.Tendsto (fun N : ℕ ↦
      estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d / estProtocolPowerFormula P N ρ_r ρ_d 0 0)
      Filter.atTop (nhds (ρ_r ^ 2 / (ρ_r ^ 2 + σ_r ^ 2))) := by
  have hinvN : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_scale (a b : ℝ) :
      Filter.Tendsto (fun N : ℕ ↦ estProtocolPowerFormula P N ρ_r ρ_d a b / (P * (N : ℝ) ^ 2))
        Filter.atTop (nhds ((Real.pi / 4) * (ρ_r ^ 4 / (ρ_r ^ 2 + a ^ 2)))) := by
    let c : ℝ :=
      Real.pi * ρ_r ^ 2 * ρ_d ^ 2 / (2 * Real.sqrt ((ρ_r ^ 2 + a ^ 2) * (ρ_d ^ 2 + b ^ 2)))
    let d : ℝ := Real.pi / 4 * (ρ_r ^ 4 / (ρ_r ^ 2 + a ^ 2))
    have h1 : Filter.Tendsto (fun N : ℕ ↦ ρ_r ^ 2 * (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinvN.const_mul (ρ_r ^ 2)
    have h2 : Filter.Tendsto (fun N : ℕ ↦ ρ_d ^ 2 * (N : ℝ)⁻¹ ^ 2) Filter.atTop (nhds 0) := by
      simpa using (hinvN.pow 2).const_mul (ρ_d ^ 2)
    have h3 : Filter.Tendsto (fun N : ℕ ↦ c * (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinvN.const_mul c
    have h4 : Filter.Tendsto (fun N : ℕ ↦ d * (1 - (N : ℝ)⁻¹)) Filter.atTop (nhds d) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinvN).const_mul d
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ρ_r ^ 2 * (N : ℝ)⁻¹ + ρ_d ^ 2 * (N : ℝ)⁻¹ ^ 2 +
        c * (N : ℝ)⁻¹ + d * (1 - (N : ℝ)⁻¹)) Filter.atTop (nhds d) := by
      simpa only [zero_add] using ((h1.add h2).add h3).add h4
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    change ρ_r ^ 2 * (N : ℝ)⁻¹ + ρ_d ^ 2 * (N : ℝ)⁻¹ ^ 2 +
        c * (N : ℝ)⁻¹ + d * (1 - (N : ℝ)⁻¹) =
      estProtocolPowerFormula P N ρ_r ρ_d a b / (P * (N : ℝ) ^ 2)
    dsimp only [c, d]; rw [estProtocolPowerFormula_def]; field_simp [hP.ne', hN0]
  have hden := h_scale 0 0
  rw [show (Real.pi / 4) * (ρ_r ^ 4 / (ρ_r ^ 2 + 0 ^ 2)) = (Real.pi / 4) * ρ_r ^ 2 by
    field_simp [hρ_r.ne']; ring] at hden
  have hratio := (h_scale σ_r σ_d).div hden
    (mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos hρ_r)).ne'
  rw [show ((Real.pi / 4) * (ρ_r ^ 4 / (ρ_r ^ 2 + σ_r ^ 2))) / ((Real.pi / 4) * ρ_r ^ 2) =
      ρ_r ^ 2 / (ρ_r ^ 2 + σ_r ^ 2) by
    have hden_pos : 0 < ρ_r ^ 2 + σ_r ^ 2 := by positivity
    field_simp [Real.pi_ne_zero, hρ_r.ne', hden_pos.ne']] at hratio
  refine hratio.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  change (estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d / (P * (N : ℝ) ^ 2)) /
      (estProtocolPowerFormula P N ρ_r ρ_d 0 0 / (P * (N : ℝ) ^ 2)) =
    estProtocolPowerFormula P N ρ_r ρ_d σ_r σ_d / estProtocolPowerFormula P N ρ_r ρ_d 0 0
  exact div_div_div_cancel_right₀ (mul_ne_zero hP.ne' (pow_ne_zero 2 hN0)) _ _

private lemma estPower_mid_le {N : ℕ} {ρ_r ρ_d σ_r1 σ_r2 σ_d1 σ_d2 : ℝ}
    (hσ_r1 : 0 ≤ σ_r1) (hσ_r12 : σ_r1 ≤ σ_r2) (hσ_d1 : 0 ≤ σ_d1) (hσ_d12 : σ_d1 ≤ σ_d2) :
    Real.pi * (N : ℝ) * ρ_r ^ 2 * ρ_d ^ 2 /
        (2 * Real.sqrt ((ρ_r ^ 2 + σ_r2 ^ 2) * (ρ_d ^ 2 + σ_d2 ^ 2))) ≤
      Real.pi * (N : ℝ) * ρ_r ^ 2 * ρ_d ^ 2 /
        (2 * Real.sqrt ((ρ_r ^ 2 + σ_r1 ^ 2) * (ρ_d ^ 2 + σ_d1 ^ 2))) := by
  rcases eq_or_ne ρ_r 0 with rfl | hr0; · simp
  rcases eq_or_ne ρ_d 0 with rfl | hd0; · simp
  have : 0 < ρ_r ^ 2 := sq_pos_of_ne_zero hr0; have : 0 < ρ_d ^ 2 := sq_pos_of_ne_zero hd0
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
      (add_le_add le_rfl (pow_le_pow_left₀ hσ_r1 hσ_r12 2))
      (add_le_add le_rfl (pow_le_pow_left₀ hσ_d1 hσ_d12 2))
      (by positivity) (by positivity))) (by norm_num))
private lemma estPower_tail_le (N : ℕ) {ρ_r σ_r1 σ_r2 : ℝ}
    (hσ_r1 : 0 ≤ σ_r1) (hσ_r12 : σ_r1 ≤ σ_r2) :
    Real.pi * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 4 / (4 * (ρ_r ^ 2 + σ_r2 ^ 2)) ≤
      Real.pi * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 4 / (4 * (ρ_r ^ 2 + σ_r1 ^ 2)) := by
  rcases eq_or_ne ρ_r 0 with rfl | hr0; · simp
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have : 0 < ρ_r ^ 2 := sq_pos_of_ne_zero hr0
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hσ_r1 hσ_r12 2)) (by norm_num))

/-- Monotonicity of `estProtocolPowerFormula` in `σ_r, σ_d ≥ 0`. -/
theorem estProtocolPowerFormula_antitone_err {N : ℕ} {P ρ_r ρ_d σ_r1 σ_r2 σ_d1 σ_d2 : ℝ}
    (hP : 0 ≤ P) (hσ_r1 : 0 ≤ σ_r1) (hσ_r12 : σ_r1 ≤ σ_r2)
    (hσ_d1 : 0 ≤ σ_d1) (hσ_d12 : σ_d1 ≤ σ_d2) :
    estProtocolPowerFormula P N ρ_r ρ_d σ_r2 σ_d2 ≤
      estProtocolPowerFormula P N ρ_r ρ_d σ_r1 σ_d1 := by
  rw [estProtocolPowerFormula_def, estProtocolPowerFormula_def]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (estPower_mid_le hσ_r1 hσ_r12 hσ_d1 hσ_d12)) (estPower_tail_le N hσ_r1 hσ_r12)) hP

/-- Strict monotonicity of `estProtocolPowerFormula` under strict increase in error std. -/
theorem estProtocolPowerFormula_strictAnti_err {N : ℕ} (hN : 1 ≤ N)
    {P ρ_r ρ_d σ_r1 σ_r2 σ_d1 σ_d2 : ℝ} (hP : 0 < P) (hρ_r : 0 < ρ_r)
    (hσ_r1 : 0 ≤ σ_r1) (hσ_r12 : σ_r1 ≤ σ_r2) (hσ_d1 : 0 ≤ σ_d1) (hσ_d12 : σ_d1 ≤ σ_d2)
    (hstrict : (2 ≤ N ∧ σ_r1 < σ_r2) ∨ (0 < ρ_d ∧ (σ_r1 < σ_r2 ∨ σ_d1 < σ_d2))) :
    estProtocolPowerFormula P N ρ_r ρ_d σ_r2 σ_d2 <
      estProtocolPowerFormula P N ρ_r ρ_d σ_r1 σ_d1 := by
  rw [estProtocolPowerFormula_def, estProtocolPowerFormula_def]; refine mul_lt_mul_of_pos_left ?_ hP
  have hmid := estPower_mid_le (N := N) (ρ_r := ρ_r) (ρ_d := ρ_d) hσ_r1 hσ_r12 hσ_d1 hσ_d12
  have htail := estPower_tail_le N (ρ_r := ρ_r) hσ_r1 hσ_r12
  rcases hstrict with ⟨hN2, hsr⟩ | ⟨hdpos, hinc⟩
  · have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
    have hlt := div_lt_div_of_pos_left
      (mul_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hN)) hN1) (pow_pos hρ_r 4))
      (mul_pos (by norm_num) (by positivity : 0 < ρ_r ^ 2 + σ_r1 ^ 2))
      (show 4 * (ρ_r ^ 2 + σ_r1 ^ 2) < 4 * (ρ_r ^ 2 + σ_r2 ^ 2) by
        have := pow_lt_pow_left₀ hsr hσ_r1 two_ne_zero; gcongr)
    linarith
  · have hprod_lt : (ρ_r ^ 2 + σ_r1 ^ 2) * (ρ_d ^ 2 + σ_d1 ^ 2) <
        (ρ_r ^ 2 + σ_r2 ^ 2) * (ρ_d ^ 2 + σ_d2 ^ 2) := by
      rcases hinc with hsr | hsd
      · exact (mul_lt_mul_of_pos_right (by nlinarith : ρ_r ^ 2 + σ_r1 ^ 2 < ρ_r ^ 2 + σ_r2 ^ 2)
          (by positivity)).trans_le (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      · exact (mul_le_mul_of_nonneg_right (by nlinarith : ρ_r ^ 2 + σ_r1 ^ 2 ≤ ρ_r ^ 2 + σ_r2 ^ 2)
          (by positivity)).trans_lt (mul_lt_mul_of_pos_left (by nlinarith) (by positivity))
    have hlt := div_lt_div_of_pos_left
      (mul_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hN)) (sq_pos_of_pos hρ_r))
        (sq_pos_of_pos hdpos))
      (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hprod_lt) two_pos)
    linarith

private lemma estProtocolPowerFormula_one_nonneg (N : ℕ) {ρ_r ρ_d σ_r σ_d : ℝ} :
    0 ≤ estProtocolPowerFormula 1 N ρ_r ρ_d σ_r σ_d := by
  rw [estProtocolPowerFormula_def, one_mul]
  refine add_nonneg (add_nonneg (by positivity) (div_nonneg (by positivity) (by positivity))) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have : (0 : ℝ) ≤ (N : ℝ) - 1 := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  exact div_nonneg (by positivity) (by positivity)
private lemma ergodicAchievableRate_dft_gt_of_mse {N : ℕ} (hN : 1 ≤ N)
    {τ_co P ρ_r ρ_d σ_z2 α σ_r2 σ_d2 : ℝ} (hτ : (N : ℝ) + 1 < τ_co) (hP : 0 < P)
    (hρ_r : 0 < ρ_r) (hNd : 2 ≤ N ∨ 0 < ρ_d) (hσ : 0 < σ_z2) (hα : 0 < α)
    (hr_lt : σ_z2 / α / ((N + 1 : ℕ) : ℝ) < σ_r2) (hd_eq : σ_d2 = σ_z2 / α) :
    let σ2 := σ_z2 / α
    let γ := properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1)
    ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2) (Real.sqrt σ_d2)) <
      ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2 (estProtocolPowerFormula 1 N ρ_r ρ_d
        (Real.sqrt (∫ z, ‖dftEstErr N α z (Fin.succ ⟨0, hN⟩)‖ ^ 2 ∂γ))
        (Real.sqrt (∫ z, ‖dftEstErr N α z 0‖ ^ 2 ∂γ))) := by
  intro σ2 γ; have hσ2 : 0 < σ2 := div_pos hσ hα
  have hN1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hN
  have hsr : Real.sqrt (∫ z, ‖dftEstErr N α z (Fin.succ ⟨0, hN⟩)‖ ^ 2 ∂γ) < Real.sqrt σ_r2 := by
    rw [mse_dft_all N hα hσ.le (Fin.succ ⟨0, hN⟩)]
    exact Real.sqrt_lt_sqrt (div_nonneg hσ2.le (by positivity)) hr_lt
  have hsd : Real.sqrt (∫ z, ‖dftEstErr N α z 0‖ ^ 2 ∂γ) < Real.sqrt σ_d2 := by
    rw [mse_dft_all N hα hσ.le 0, hd_eq]
    exact Real.sqrt_lt_sqrt (div_nonneg hσ2.le (by positivity)) (div_lt_self hσ2 hN1)
  have hpow := estProtocolPowerFormula_strictAnti_err hN one_pos hρ_r (Real.sqrt_nonneg _)
    hsr.le (Real.sqrt_nonneg _) hsd.le
    (hNd.elim (fun h2 ↦ Or.inl ⟨h2, hsr⟩) (fun hd ↦ Or.inr ⟨hd, Or.inl hsr⟩))
  rw [ergodicAchievableRate_def, ergodicAchievableRate_def]
  refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) ?_ (by gcongr))
    (div_pos (sub_pos.mpr hτ) (by linarith))
  exact add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg hP.le (estProtocolPowerFormula_one_nonneg N)) hσ2.le)

/-- Under equal pilot overhead, the DFT estimator achieves rate at least the ON/OFF estimator. -/
theorem ergodicAchievableRate_dft_ge_onOff {N : ℕ} (hN : 1 ≤ N) {τ_co P ρ_r ρ_d σ_z2 α : ℝ}
    (hτ : (N : ℝ) + 1 < τ_co) (hP : 0 < P) (hσ : 0 < σ_z2) (hα : 0 < α) :
    let σ2 := σ_z2 / α
    let γ := properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1)
    let σ_d2_dft := ∫ z, ‖dftEstErr N α z 0‖ ^ 2 ∂γ
    let σ_r2_dft := ∫ z, ‖dftEstErr N α z (Fin.succ ⟨0, hN⟩)‖ ^ 2 ∂γ
    let σ_d2_onOff := ∫ z, ‖onOffDirectEstErr α z‖ ^ 2 ∂γ
    let σ_r2_onOff := ∫ z, ‖onOffReflectedEstErr α z ⟨0, hN⟩‖ ^ 2 ∂γ
    ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_onOff) (Real.sqrt σ_d2_onOff)) ≤
      ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_dft) (Real.sqrt σ_d2_dft)) := by
  intro σ2 γ σ_d2_dft σ_r2_dft σ_d2_onOff σ_r2_onOff; have hσ2 : 0 < σ2 := div_pos hσ hα
  have hN1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hN
  have hsr : Real.sqrt σ_r2_dft ≤ Real.sqrt σ_r2_onOff := by
    rw [show σ_r2_dft = σ2 / ((N + 1 : ℕ) : ℝ) from mse_dft_all N hα hσ.le (Fin.succ ⟨0, hN⟩),
      show σ_r2_onOff = 2 * σ2 by
        dsimp only [σ_r2_onOff]; rw [mse_onOff_reflected hα hσ.le ⟨0, hN⟩]; ring]
    exact Real.sqrt_le_sqrt (by nlinarith [div_le_self hσ2.le hN1.le])
  have hsd : Real.sqrt σ_d2_dft ≤ Real.sqrt σ_d2_onOff := by
    rw [show σ_d2_dft = σ2 / ((N + 1 : ℕ) : ℝ) from mse_dft_all N hα hσ.le 0,
      show σ_d2_onOff = σ2 from mse_onOff_direct hα hσ.le]
    exact Real.sqrt_le_sqrt (div_le_self hσ2.le hN1.le)
  have hpow := estProtocolPowerFormula_antitone_err (N := N) (P := 1) (ρ_r := ρ_r) (ρ_d := ρ_d)
    zero_le_one (Real.sqrt_nonneg _) hsr (Real.sqrt_nonneg _) hsd
  rw [ergodicAchievableRate_def, ergodicAchievableRate_def]
  refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ (by gcongr))
    (div_nonneg (sub_nonneg.mpr hτ.le) (by linarith))
  exact add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg hP.le (estProtocolPowerFormula_one_nonneg N)) hσ2.le)

/-- Under `2 ≤ N` or `0 < ρ_d`, the DFT estimator strictly beats ON/OFF in achievable rate. -/
theorem ergodicAchievableRate_dft_gt_onOff {N : ℕ} (hN : 1 ≤ N) {τ_co P ρ_r ρ_d σ_z2 α : ℝ}
    (hτ : (N : ℝ) + 1 < τ_co) (hP : 0 < P) (hρ_r : 0 < ρ_r)
    (hNd : 2 ≤ N ∨ 0 < ρ_d) (hσ : 0 < σ_z2) (hα : 0 < α) :
    let σ2 := σ_z2 / α
    let γ := properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1)
    let σ_d2_dft := ∫ z, ‖dftEstErr N α z 0‖ ^ 2 ∂γ
    let σ_r2_dft := ∫ z, ‖dftEstErr N α z (Fin.succ ⟨0, hN⟩)‖ ^ 2 ∂γ
    let σ_d2_onOff := ∫ z, ‖onOffDirectEstErr α z‖ ^ 2 ∂γ
    let σ_r2_onOff := ∫ z, ‖onOffReflectedEstErr α z ⟨0, hN⟩‖ ^ 2 ∂γ
    ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_onOff) (Real.sqrt σ_d2_onOff)) <
      ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_dft) (Real.sqrt σ_d2_dft)) := by
  intro σ2 γ σ_d2_dft σ_r2_dft σ_d2_onOff σ_r2_onOff; have hσ2 : 0 < σ2 := div_pos hσ hα
  have hN1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hN
  refine ergodicAchievableRate_dft_gt_of_mse hN hτ hP hρ_r hNd hσ hα ?_
    (mse_onOff_direct hα hσ.le)
  rw [show σ_r2_onOff = 2 * σ2 by
    dsimp only [σ_r2_onOff]; rw [mse_onOff_reflected hα hσ.le ⟨0, hN⟩]; ring]
  exact lt_of_le_of_lt (div_le_self hσ2.le hN1.le) (by linarith)

/-- Under `2 ≤ N` or `0 < ρ_d`, the DFT estimator strictly beats unitary three-phase estimation. -/
theorem ergodicAchievableRate_dft_gt_threePhase {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hUU : U * Uᴴ = (N : ℂ) • 1)
    (hrow : ∀ n : Fin N, ‖∑ t : Fin N, Uᴴ n t‖ ^ 2 = (N : ℝ))
    {τ_co P ρ_r ρ_d σ_z2 α : ℝ} (hτ : (N : ℝ) + 1 < τ_co) (hP : 0 < P)
    (hρ_r : 0 < ρ_r) (hNd : 2 ≤ N ∨ 0 < ρ_d)
    (hσ : 0 < σ_z2) (hα : 0 < α) :
    let σ2 := σ_z2 / α
    let γ := properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1)
    let σ_d2_dft := ∫ z, ‖dftEstErr N α z 0‖ ^ 2 ∂γ
    let σ_r2_dft := ∫ z, ‖dftEstErr N α z (Fin.succ ⟨0, hN⟩)‖ ^ 2 ∂γ
    let σ_d2_three := ∫ z, ‖onOffDirectEstErr α z‖ ^ 2 ∂γ
    let σ_r2_three := ∫ z, ‖unitaryThreePhaseReflectedEstErr U α z ⟨0, hN⟩‖ ^ 2 ∂γ
    ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_three) (Real.sqrt σ_d2_three)) <
      ergodicAchievableRate τ_co ((N : ℝ) + 1) P σ2
        (estProtocolPowerFormula 1 N ρ_r ρ_d (Real.sqrt σ_r2_dft) (Real.sqrt σ_d2_dft)) := by
  intro σ2 γ σ_d2_dft σ_r2_dft σ_d2_three σ_r2_three
  have hσ2 : 0 < σ2 := div_pos hσ hα; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ergodicAchievableRate_dft_gt_of_mse hN hτ hP hρ_r hNd hσ hα ?_
    (mse_onOff_direct hα hσ.le)
  rw [show σ_r2_three = 2 * σ2 / (N : ℝ) from
    mse_threePhase_unitary_constRowSum hN U hUU hrow hα hσ.le ⟨0, hN⟩,
    div_lt_div_iff₀ (by positivity) hN0]
  push_cast; dsimp only [σ2]; nlinarith [hσ2, hN0]

/-! ### 3. Noisy Random Training Model, Linear Bound, and Proposition 5 Disproof -/

/-- Canonical deterministic training slot index maximizing the noisy estimated channel power. -/
def noisySelectedIndex {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) (ε : Fin Q → ℂ) : Fin Q :=
  argMaxRe hQ (fun q ↦ (‖(∑ n : Fin N, φ q n * h_r n) + h_d + ε q‖ ^ 2 : ℝ))
/-- Unfolding formula for `noisySelectedIndex`. -/
theorem noisySelectedIndex_def {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) (ε : Fin Q → ℂ) : noisySelectedIndex hQ h_r h_d φ ε =
      argMaxRe hQ (fun q ↦ (‖(∑ n : Fin N, φ q n * h_r n) + h_d + ε q‖ ^ 2 : ℝ)) := by rfl
/-- Maximality of `noisySelectedIndex` for the estimated squared modulus. -/
theorem le_norm_sq_noisySelectedIndex {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) (ε : Fin Q → ℂ) (q : Fin Q) :
    ‖(∑ n : Fin N, φ q n * h_r n) + h_d + ε q‖ ^ 2 ≤
      ‖(∑ n : Fin N, φ (noisySelectedIndex hQ h_r h_d φ ε) n * h_r n) + h_d +
        ε (noisySelectedIndex hQ h_r h_d φ ε)‖ ^ 2 := by
  simpa only [noisySelectedIndex_def, Complex.ofReal_re] using
    le_re_argMaxRe hQ (fun r ↦ (‖(∑ n : Fin N, φ r n * h_r n) + h_d + ε r‖ ^ 2 : ℝ)) q
/-- Maximality of `noisySelectedIndex` for the estimated modulus. -/
theorem le_norm_noisySelectedIndex {N Q : ℕ} (hQ : 1 ≤ Q) (h_r : Fin N → ℂ) (h_d : ℂ)
    (φ : Fin Q → Fin N → ℂ) (ε : Fin Q → ℂ) (q : Fin Q) :
    ‖(∑ n : Fin N, φ q n * h_r n) + h_d + ε q‖ ≤
      ‖(∑ n : Fin N, φ (noisySelectedIndex hQ h_r h_d φ ε) n * h_r n) + h_d +
        ε (noisySelectedIndex hQ h_r h_d φ ε)‖ :=
  (abs_le_of_sq_le_sq' (le_norm_sq_noisySelectedIndex hQ h_r h_d φ ε q) (norm_nonneg _)).2
/-- Joint Borel measurability of `noisySelectedIndex`. -/
@[fun_prop] theorem measurable_noisySelectedIndex {N Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun p : (Fin N → ℂ) × ℂ × (Fin Q → Fin N → ℂ) × (Fin Q → ℂ) ↦
      noisySelectedIndex hQ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [noisySelectedIndex_def]
  exact (measurable_argMaxRe hQ).comp (measurable_pi_iff.mpr fun q ↦ by fun_prop)

/-- Average received power of the noisy random-configuration channel training protocol. -/
def noisySisoTrainingPower {Ω : Type*} [MeasurableSpace Ω] {N Q : ℕ} (hQ : 1 ≤ Q)
    (P : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ)
    (ε : Fin Q → Ω → ℂ) (μ : Measure Ω) : ℝ :=
  P * ∫ ω, ‖(∑ n : Fin N, φ (noisySelectedIndex hQ (fun n ↦ h_r n ω) (h_d ω)
    (fun q n ↦ φ q n ω) (fun q ↦ ε q ω)) n ω * h_r n ω) + h_d ω‖ ^ 2 ∂μ
/-- Unfolding formula for `noisySisoTrainingPower`. -/
theorem noisySisoTrainingPower_def {Ω : Type*} [MeasurableSpace Ω] {N Q : ℕ} (hQ : 1 ≤ Q)
    (P : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ)
    (ε : Fin Q → Ω → ℂ) (μ : Measure Ω) : noisySisoTrainingPower hQ P h_r h_d φ ε μ =
      P * ∫ ω, ‖(∑ n : Fin N, φ (noisySelectedIndex hQ (fun n ↦ h_r n ω) (h_d ω)
        (fun q n ↦ φ q n ω) (fun q ↦ ε q ω)) n ω * h_r n ω) + h_d ω‖ ^ 2 ∂μ := by rfl

/-- Standing probabilistic model for noisy SISO random channel training. -/
def IsStandingNoisyTrainingModel {Ω : Type*} [MeasurableSpace Ω] {N Q : ℕ} (ρ_r ρ_d σ_Q : ℝ)
    (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ) (ε : Fin Q → Ω → ℂ)
    (μ : Measure Ω) : Prop :=
  iIndepFun (Sum.elim h_r (Sum.elim (fun _ : Unit ↦ h_d)
    (Sum.elim (fun p : Fin Q × Fin N ↦ φ p.1 p.2) ε))) μ ∧
    (∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ) ∧
    HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ ∧
    (∀ q : Fin Q, ∀ n : Fin N, HasLaw (φ q n) unitPhaseMeasure μ) ∧
    (∀ q : Fin Q, HasLaw (ε q) (scaledComplexGaussianMeasure σ_Q) μ)
/-- Unfolding formula for `IsStandingNoisyTrainingModel`. -/
theorem isStandingNoisyTrainingModel_def {Ω : Type*} [MeasurableSpace Ω] {N Q : ℕ}
    (ρ_r ρ_d σ_Q : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ)
    (ε : Fin Q → Ω → ℂ) (μ : Measure Ω) :
    IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ = (iIndepFun (Sum.elim h_r (Sum.elim
      (fun _ : Unit ↦ h_d) (Sum.elim (fun p : Fin Q × Fin N ↦ φ p.1 p.2) ε))) μ ∧
      (∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ) ∧
      HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ ∧
      (∀ q : Fin Q, ∀ n : Fin N, HasLaw (φ q n) unitPhaseMeasure μ) ∧
      (∀ q : Fin Q, HasLaw (ε q) (scaledComplexGaussianMeasure σ_Q) μ)) := by rfl
/-- Characterization of `IsStandingNoisyTrainingModel`. -/
@[simp, grind =] theorem isStandingNoisyTrainingModel_iff {Ω : Type*} [MeasurableSpace Ω] {N Q : ℕ}
    (ρ_r ρ_d σ_Q : ℝ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ)
    (ε : Fin Q → Ω → ℂ) (μ : Measure Ω) :
    IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ ↔ (iIndepFun (Sum.elim h_r (Sum.elim
      (fun _ : Unit ↦ h_d) (Sum.elim (fun p : Fin Q × Fin N ↦ φ p.1 p.2) ε))) μ ∧
      (∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ) ∧
      HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ ∧
      (∀ q : Fin Q, ∀ n : Fin N, HasLaw (φ q n) unitPhaseMeasure μ) ∧
      (∀ q : Fin Q, HasLaw (ε q) (scaledComplexGaussianMeasure σ_Q) μ)) := by rfl

/-- Non-vacuity witness: concrete probability space realizing `IsStandingNoisyTrainingModel`
with almost-surely nonzero channels, nonzero estimation noise, and unit-modulus phases. -/
theorem standingNoisyTrainingModel_nonempty (N Q : ℕ)
    {ρ_r ρ_d σ_Q : ℝ} (hρ_r : 0 < ρ_r) (hρ_d : 0 < ρ_d) (hσ_Q : 0 < σ_Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) (φ : Fin Q → Fin N → Ω → ℂ) (ε : Fin Q → Ω → ℂ),
      IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ ∧
      (∀ᵐ ω ∂μ, (∀ n : Fin N, h_r n ω ≠ 0) ∧ h_d ω ≠ 0 ∧
        (∀ q : Fin Q, ∀ n : Fin N, ‖φ q n ω‖ = 1) ∧ (∀ q : Fin Q, ε q ω ≠ 0)) := by
  let ι := Fin N ⊕ Unit ⊕ (Fin Q × Fin N) ⊕ Fin Q
  let laws : ι → Measure ℂ := Sum.elim (fun _ ↦ scaledComplexGaussianMeasure ρ_r)
    (Sum.elim (fun _ ↦ scaledComplexGaussianMeasure ρ_d)
      (Sum.elim (fun _ ↦ unitPhaseMeasure) (fun _ ↦ scaledComplexGaussianMeasure σ_Q)))
  have _ : ∀ i : ι, IsProbabilityMeasure (laws i) := by
    rintro (n | ⟨_⟩ | ⟨q, n⟩ | q) <;> dsimp [laws] <;> infer_instance
  let hev (i : ι) : HasLaw (fun ω : ι → ℂ ↦ ω i) (laws i) (Measure.pi laws) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval laws i).map_eq⟩
  refine ⟨ι → ℂ, inferInstance, Measure.pi laws, inferInstance, fun n ω ↦ ω (Sum.inl n),
    fun ω ↦ ω (Sum.inr (Sum.inl ())), fun q n ω ↦ ω (Sum.inr (Sum.inr (Sum.inl (q, n)))),
    fun q ω ↦ ω (Sum.inr (Sum.inr (Sum.inr q))), ?_, ?_⟩
  · rw [isStandingNoisyTrainingModel_iff, show Sum.elim _ _ = fun i (ω : ι → ℂ) ↦ ω i from
      funext fun i ↦ funext fun ω ↦ by rcases i with n | ⟨_⟩ | ⟨q, n⟩ | q <;> rfl]
    exact ⟨iIndepFun_pi (fun _ ↦ aemeasurable_id), fun n ↦ hev _, hev _, fun q n ↦ hev _,
      fun q ↦ hev _⟩
  · have hm0 : MeasurableSet {z : ℂ | z ≠ 0} := (measurableSet_singleton (0 : ℂ)).compl
    have h1 : ∀ᵐ ω ∂Measure.pi laws, ∀ n : Fin N, ω (Sum.inl n) ≠ 0 := ae_all_iff.mpr fun n ↦
      ae_of_hasLaw_ae (hev (Sum.inl n)) hm0 (ae_ne_zero_scaledComplexGaussianMeasure hρ_r.ne')
    have h2 : ∀ᵐ ω ∂Measure.pi laws, ω (Sum.inr (Sum.inl ())) ≠ 0 :=
      ae_of_hasLaw_ae (hev (Sum.inr (Sum.inl ()))) hm0
        (ae_ne_zero_scaledComplexGaussianMeasure hρ_d.ne')
    have h3 : ∀ᵐ ω ∂Measure.pi laws, ∀ q : Fin Q, ∀ n : Fin N,
        ‖ω (Sum.inr (Sum.inr (Sum.inl (q, n))))‖ = 1 :=
      ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun n ↦
        ae_norm_one_of_hasLaw (hev (Sum.inr (Sum.inr (Sum.inl (q, n)))))
    have h4 : ∀ᵐ ω ∂Measure.pi laws, ∀ q : Fin Q, ω (Sum.inr (Sum.inr (Sum.inr q))) ≠ 0 :=
      ae_all_iff.mpr fun q ↦ ae_of_hasLaw_ae (hev (Sum.inr (Sum.inr (Sum.inr q)))) hm0
        (ae_ne_zero_scaledComplexGaussianMeasure hσ_Q.ne')
    filter_upwards [h1, h2, h3, h4] with ω a b c d using ⟨a, b, c, d⟩

private lemma noisyModel_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N Q : ℕ}
    {ρ_r ρ_d σ_Q : ℝ} {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    {ε : Fin Q → Ω → ℂ} (hm : IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ) :
    ∀ i : Fin N ⊕ Unit ⊕ (Fin Q × Fin N) ⊕ Fin Q, AEMeasurable (Sum.elim h_r
      (Sum.elim (fun _ : Unit ↦ h_d) (Sum.elim (fun p : Fin Q × Fin N ↦ φ p.1 p.2) ε)) i) μ :=
  fun i ↦ by rcases i with n | ⟨_⟩ | ⟨q, n⟩ | q; exacts [(hm.2.1 n).aemeasurable,
    hm.2.2.1.aemeasurable, (hm.2.2.2.1 q n).aemeasurable, (hm.2.2.2.2 q).aemeasurable]
private lemma aemeasurable_noisySelectedIndex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {ρ_r ρ_d σ_Q : ℝ} {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ}
    {φ : Fin Q → Fin N → Ω → ℂ} {ε : Fin Q → Ω → ℂ}
    (hm : IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ) :
    AEMeasurable (fun ω ↦ noisySelectedIndex hQ (fun n ↦ h_r n ω) (h_d ω)
      (fun q n ↦ φ q n ω) (fun q ↦ ε q ω)) μ := by
  simp only [noisySelectedIndex_def]
  exact (measurable_argMaxRe hQ).comp_aemeasurable (aemeasurable_pi_iff.mpr fun q ↦
    (by fun_prop : Measurable fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)).comp_aemeasurable
      (((Finset.aemeasurable_fun_sum Finset.univ fun n _ ↦ (hm.2.2.2.1 q n).aemeasurable.mul
        (hm.2.1 n).aemeasurable).add hm.2.2.1.aemeasurable).add (hm.2.2.2.2 q).aemeasurable))
private lemma aestronglyMeasurable_apply_fin {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {Q : ℕ} {q : Ω → Fin Q} (hq : AEMeasurable q μ)
    {S : Fin Q → Ω → E} (hS : ∀ r, AEStronglyMeasurable (S r) μ) :
    AEStronglyMeasurable (fun ω ↦ S (q ω) ω) μ := by
  rw [show (fun ω ↦ S (q ω) ω) = fun ω ↦ ∑ r : Fin Q, (q ⁻¹' {r}).indicator (S r) ω from
    funext fun ω ↦ by rw [Finset.sum_eq_single (q ω) (fun r _ hr ↦ Set.indicator_of_notMem
      (by simp [hr.symm]) _) (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem rfl]]
  refine Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦
    ((hS r).indicator (hq.measurable_mk (measurableSet_singleton r))).congr ?_
  filter_upwards [hq.ae_eq_mk] with ω hω; by_cases hr : q ω = r <;> simp [Set.indicator, ← hω, hr]
private lemma memLp_two_unitPhase_mul_scaledComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {φ h : Ω → ℂ} {ρ : ℝ} (hφ : HasLaw φ unitPhaseMeasure μ)
    (hh : HasLaw h (scaledComplexGaussianMeasure ρ) μ) : MemLp (fun ω ↦ φ ω * h ω) 2 μ := by
  refine (memLp_two_scaledComplexGaussian hh).mono
    (hφ.aemeasurable.aestronglyMeasurable.mul hh.aemeasurable.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_one_of_hasLaw hφ] with ω hω; rw [norm_mul, hω, one_mul]

/-- True `O(N)` linear-in-`N` upper bound for `noisySisoTrainingPower`. -/
theorem noisySisoTrainingPower_le_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {P ρ_r ρ_d σ_Q : ℝ} (hP : 0 ≤ P)
    {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ} {ε : Fin Q → Ω → ℂ}
    (hmodel : IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ) :
    noisySisoTrainingPower hQ P h_r h_d φ ε μ ≤ P * (Q : ℝ) * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2) := by
  let S : Fin Q → Ω → ℝ := fun q ω ↦ ‖(∑ n : Fin N, φ q n ω * h_r n ω) + h_d ω‖ ^ 2
  let Z : Ω → ℝ := fun ω ↦ S (noisySelectedIndex hQ (fun n ↦ h_r n ω) (h_d ω)
    (fun q n ↦ φ q n ω) (fun q ↦ ε q ω)) ω
  have hF := noisyModel_aemeasurable hmodel; have hq_ae := aemeasurable_noisySelectedIndex hQ hmodel
  rcases hmodel with ⟨hind, hh_r, hh_d, hφ, _⟩
  have hS_slot (q : Fin Q) : Integrable (S q) μ ∧ ∫ ω, S q ω ∂μ = (N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 := by
    let iPhi (n : Fin N) : Fin N ⊕ Unit ⊕ (Fin Q × Fin N) ⊕ Fin Q :=
      Sum.inr (Sum.inr (Sum.inl (q, n)))
    have hm : Measurable (fun p : ℂ × ℂ ↦ p.1 * p.2) := by fun_prop
    have hTm (n : Fin N) : ∫ ω, φ q n ω * h_r n ω ∂μ = ((0 : ℝ) : ℂ) := by
      have hi : φ q n ⟂ᵢ[μ] h_r n := hind.indepFun (i := iPhi n) (j := Sum.inl n) (by simp [iPhi])
      rw [hi.integral_fun_mul_eq_mul_integral (hφ q n).aemeasurable.aestronglyMeasurable
        (hh_r n).aemeasurable.aestronglyMeasurable, (hφ q n).integral_eq,
        integral_id_unitPhaseMeasure, zero_mul, Complex.ofReal_zero]
    have hTsq (n : Fin N) : ∫ ω, ‖φ q n ω * h_r n ω‖ ^ 2 ∂μ = ρ_r ^ 2 := by
      have hae : (fun ω ↦ ‖φ q n ω * h_r n ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖h_r n ω‖ ^ 2 := by
        filter_upwards [ae_norm_one_of_hasLaw (hφ q n)] with ω hω; simp [hω]
      rw [integral_congr_ae hae, integral_norm_sq_of_hasLaw (hh_r n)]
    simpa [S] using integral_norm_sq_sum_add_of_indep
      (fun n ↦ memLp_two_unitPhase_mul_scaledComplexGaussian (hφ q n) (hh_r n))
      (memLp_two_scaledComplexGaussian hh_d)
      (fun {n m} hnm ↦ (hind.indepFun_prodMk_prodMk₀ hF (iPhi n) (Sum.inl n) (iPhi m) (Sum.inl m)
        (by simp [iPhi, hnm]) (by simp [iPhi]) (by simp [iPhi]) (by simp [hnm])).comp hm hm)
      (fun n ↦ (hind.indepFun_prodMk₀ hF (iPhi n) (Sum.inl n) (Sum.inr (Sum.inl ()))
        (by simp [iPhi]) (by simp)).comp hm measurable_id)
      hTsq (integral_norm_sq_of_hasLaw hh_d) hTm
      (by rw [hh_d.integral_eq, integral_id_scaledComplexGaussianMeasure, Complex.ofReal_zero])
  have hZ_le (ω : Ω) : Z ω ≤ ∑ q : Fin Q, S q ω :=
    Finset.single_le_sum (f := fun q ↦ S q ω) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hZ : Integrable Z μ := (integrable_finsetSum Finset.univ fun q _ ↦ (hS_slot q).1).mono
    (aestronglyMeasurable_apply_fin hq_ae fun q ↦ (hS_slot q).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hZ_le ω)
  rw [noisySisoTrainingPower_def, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hP
  calc ∫ ω, Z ω ∂μ ≤ ∫ ω, ∑ q : Fin Q, S q ω ∂μ :=
        integral_mono hZ (integrable_finsetSum Finset.univ fun q _ ↦ (hS_slot q).1) hZ_le
    _ = (Q : ℝ) * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2) := by
        rw [integral_finsetSum Finset.univ fun q _ ↦ (hS_slot q).1,
          Finset.sum_congr rfl fun q _ ↦ (hS_slot q).2, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]

/-- Separable upper-bound expression for noisy random-configuration training power. -/
def prop5UpperBound (P : ℝ) (N Q : ℕ) (ρ_r ρ_d σ_Q : ℝ) : ℝ :=
  P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 + (Real.pi / 2) * (N : ℝ) *
    (ρ_r ^ 2 / Real.sqrt (ρ_r ^ 2 + σ_Q ^ 2)) * ρ_d * randomTrainingGainCoeff Q +
    (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * (ρ_r ^ 4 / (ρ_r ^ 2 + σ_Q ^ 2)) *
      randomTrainingGainCoeff Q ^ 2)
/-- Unfolding formula for `prop5UpperBound`. -/
theorem prop5UpperBound_def (P : ℝ) (N Q : ℕ) (ρ_r ρ_d σ_Q : ℝ) :
    prop5UpperBound P N Q ρ_r ρ_d σ_Q = P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 + (Real.pi / 2) *
      (N : ℝ) * (ρ_r ^ 2 / Real.sqrt (ρ_r ^ 2 + σ_Q ^ 2)) * ρ_d * randomTrainingGainCoeff Q +
      (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * (ρ_r ^ 4 / (ρ_r ^ 2 + σ_Q ^ 2)) *
        randomTrainingGainCoeff Q ^ 2) := by rfl

private lemma hasLaw_star_mul_unitPhase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ} (hind : X ⟂ᵢ[μ] Y) (hX : HasLaw X unitPhaseMeasure μ)
    (hY : HasLaw Y unitPhaseMeasure μ) : HasLaw (fun ω ↦ star (X ω) * Y ω) unitPhaseMeasure μ := by
  have _ := hX.isProbabilityMeasure; have hm : Measurable (fun p : ℂ × ℂ ↦ star p.1 * p.2) := by
    fun_prop
  refine (HasLaw.mk hm.aemeasurable ?_).comp (hind.hasLaw_prod hX hY)
  ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have hae : ∀ᵐ x ∂unitPhaseMeasure, unitPhaseMeasure (Prod.mk x ⁻¹'
      ((fun p : ℂ × ℂ ↦ star p.1 * p.2) ⁻¹' s)) = unitPhaseMeasure s := by
    filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with x hx
    nth_rw 2 [← map_mul_unitPhaseMeasure (by simpa using hx : ‖star x‖ = 1)]
    rw [Measure.map_apply (measurable_const_mul (star x)) hs]; rfl
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

private lemma integral_max_two_phase_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h_r : Fin 2 → Ω → ℂ} {φ : Fin 2 → Fin 2 → Ω → ℂ}
    (hh_r : ∀ n : Fin 2, HasLaw (h_r n) (scaledComplexGaussianMeasure 1) μ)
    (hφ : ∀ q n : Fin 2, HasLaw (φ q n) unitPhaseMeasure μ) (hH_ind : h_r 0 ⟂ᵢ[μ] h_r 1)
    (hψ_ind : (fun ω ↦ star (φ 0 0 ω) * φ 0 1 ω) ⟂ᵢ[μ] fun ω ↦ star (φ 1 0 ω) * φ 1 1 ω)
    (hφ_ind : ∀ q : Fin 2, φ q 0 ⟂ᵢ[μ] φ q 1)
    (hHΨ_ind : (fun ω ↦ (h_r 0 ω, h_r 1 ω)) ⟂ᵢ[μ]
      fun ω ↦ ![star (φ 0 0 ω) * φ 0 1 ω, star (φ 1 0 ω) * φ 1 1 ω]) :
    let M : Ω → ℝ := fun ω ↦
      max ‖φ 0 0 ω * h_r 0 ω + φ 0 1 ω * h_r 1 ω‖ ‖φ 1 0 ω * h_r 0 ω + φ 1 1 ω * h_r 1 ω‖
    Integrable (fun ω ↦ M ω ^ 2) μ ∧ Integrable M μ ∧
      ∫ ω, M ω ^ 2 ∂μ = 2 + 2 / Real.pi ∧ ∫ ω, M ω ∂μ < 2 := by
  intro M; let S : Fin 2 → Ω → ℂ := fun q ω ↦ φ q 0 ω * h_r 0 ω + φ q 1 ω * h_r 1 ω
  have hS_lp (q : Fin 2) : MemLp (S q) 2 μ :=
    (memLp_two_unitPhase_mul_scaledComplexGaussian (hφ q 0) (hh_r 0)).add
      (memLp_two_unitPhase_mul_scaledComplexGaussian (hφ q 1) (hh_r 1))
  have hSsq (q : Fin 2) : Integrable (fun ω ↦ ‖S q ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hS_lp q).aestronglyMeasurable).mp (hS_lp q)
  have hM_meas : AEStronglyMeasurable M μ :=
    (hS_lp 0).aestronglyMeasurable.norm.sup (hS_lp 1).aestronglyMeasurable.norm
  have hMsq (ω : Ω) : M ω ^ 2 = max (‖S 0 ω‖ ^ 2) (‖S 1 ω‖ ^ 2) := by
    rcases le_total ‖S 0 ω‖ ‖S 1 ω‖ with h | h
    · rw [show M ω = ‖S 1 ω‖ from max_eq_right h,
        max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [show M ω = ‖S 0 ω‖ from max_eq_left h,
        max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  have hM_sq_int : Integrable (fun ω ↦ M ω ^ 2) μ := ((hSsq 0).fun_add (hSsq 1)).mono
    (hM_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), hMsq ω]
      exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _)))
  have hM_int : Integrable M μ := ((memLp_two_iff_integrable_sq_norm hM_meas).mpr
    (by simpa only [Real.norm_eq_abs, sq_abs] using hM_sq_int)).integrable one_le_two
  let ψ : Fin 2 → Ω → ℂ := fun q ω ↦ star (φ q 0 ω) * φ q 1 ω
  have hψ_law (q : Fin 2) := hasLaw_star_mul_unitPhase (hφ_ind q) (hφ q 0) (hφ q 1)
  let P2 : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 ↦ unitPhaseMeasure)
  have _ : IsProbabilityMeasure P2 := Measure.pi.instIsProbabilityMeasure _
  have hΨ_law : HasLaw (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) P2 μ := by
    have hm : AEMeasurable (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) μ := (by fun_prop : Measurable fun
      p : ℂ × ℂ ↦ ![p.1, p.2]).comp_aemeasurable
        ((hψ_law 0).aemeasurable.prodMk (hψ_law 1).aemeasurable)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply_of_aemeasurable hm (.univ_pi hs), show (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) ⁻¹'
      (Set.univ.pi s) = (ψ 0 ⁻¹' s 0) ∩ (ψ 1 ⁻¹' s 1) by ext ω; simp [Fin.forall_fin_two],
      hψ_ind.measure_inter_preimage_eq_mul (s 0) (s 1) (hs 0) (hs 1), Fin.prod_univ_two]
    congr 1 <;> rw [← (hψ_law _).map_eq,
      Measure.map_apply_of_aemeasurable (hψ_law _).aemeasurable (hs _)]
  let G2 : Measure (ℂ × ℂ) := stdComplexGaussianMeasure.prod stdComplexGaussianMeasure
  have hjoint := hHΨ_ind.hasLaw_prod (hH_ind.hasLaw_prod
    (by simpa only [scaledComplexGaussianMeasure_one] using hh_r 0)
    (by simpa only [scaledComplexGaussianMeasure_one] using hh_r 1)) hΨ_law
  have hae_hr (n : Fin 2) : ∀ᵐ ω ∂μ, h_r n ω ≠ 0 := ae_of_hasLaw_ae (hh_r n)
    (measurableSet_singleton (0 : ℂ)).compl (ae_ne_zero_scaledComplexGaussianMeasure one_ne_zero)
  let g : (ℂ × ℂ) × (Fin 2 → ℂ) → ℝ := fun ⟨h, p⟩ ↦ ‖h.1‖ * ‖h.2‖ *
    max ((p 0 * unitNormalize (star h.1 * h.2)).re) ((p 1 * unitNormalize (star h.1 * h.2)).re)
  have hM2_ae : (fun ω ↦ M ω ^ 2) =ᵐ[μ] fun ω ↦
      ‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2 + 2 * g ((h_r 0 ω, h_r 1 ω), ![ψ 0 ω, ψ 1 ω]) := by
    have hre (a b : ℂ) : (a * starRingEnd ℂ b).re = (star a * b).re := by simp [Complex.mul_re]
    filter_upwards [ae_norm_one_of_hasLaw (hφ 0 0), ae_norm_one_of_hasLaw (hφ 0 1),
      ae_norm_one_of_hasLaw (hφ 1 0), ae_norm_one_of_hasLaw (hφ 1 1), hae_hr 0, hae_hr 1]
      with ω hp00 hp01 hp10 hp11 hr0 hr1
    have hSq (q : Fin 2) : ‖S q ω‖ ^ 2 = ‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2 + 2 * (‖h_r 0 ω‖ *
        ‖h_r 1 ω‖ * (ψ q ω * unitNormalize (star (h_r 0 ω) * h_r 1 ω)).re) := by
      have hq (i : Fin 2) : ‖φ q i ω‖ = 1 := by fin_cases q <;> fin_cases i <;> assumption
      have hz : star (φ q 0 ω * h_r 0 ω) * (φ q 1 ω * h_r 1 ω) =
          ((‖h_r 0 ω‖ * ‖h_r 1 ω‖ : ℝ) : ℂ) *
            (ψ q ω * unitNormalize (star (h_r 0 ω) * h_r 1 ω)) := by
        rw [unitNormalize_def, norm_mul, norm_star]; push_cast; dsimp only [ψ]
        field_simp [Complex.ofReal_ne_zero.mpr (mul_pos (norm_pos_iff.mpr hr0)
          (norm_pos_iff.mpr hr1)).ne']; rw [star_mul]; ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, norm_mul, hq 0, hq 1, one_mul, one_mul, hre, hz,
        Complex.re_ofReal_mul]
    rw [hMsq ω, hSq 0, hSq 1, max_add_add_left, ← mul_max_of_nonneg _ _ two_pos.le,
      ← mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; simp [g]
  have hg_meas : Measurable g := by
    change Measurable (fun x : (ℂ × ℂ) × (Fin 2 → ℂ) ↦ ‖x.1.1‖ * ‖x.1.2‖ * max
      ((x.2 0 * unitNormalize (star x.1.1 * x.1.2)).re)
      ((x.2 1 * unitNormalize (star x.1.1 * x.1.2)).re)); fun_prop
  have hg_int : Integrable g (G2.prod P2) := by
    have hae_P2 (q : Fin 2) : ∀ᵐ p : Fin 2 → ℂ ∂P2, ‖p q‖ = 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitPhaseMeasure) q).quasiMeasurePreserving.ae
        ae_norm_eq_one_unitPhaseMeasure
    refine ((integrable_norm_stdComplexGaussianMeasure.mul_prod
      integrable_norm_stdComplexGaussianMeasure).comp_fst P2).mono hg_meas.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd.ae (hae_P2 0)).and
      (Measure.quasiMeasurePreserving_snd.ae (hae_P2 1))] with x ⟨hx0, hx1⟩
    have hbd (q : Fin 2) (hq : ‖x.2 q‖ = 1) :
        |(x.2 q * unitNormalize (star x.1.1 * x.1.2)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_mul, hq, one_mul]; exact norm_unitNormalize_le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨le_max_of_le_left
      (abs_le.mp (hbd 0 hx0)).1, max_le (abs_le.mp (hbd 0 hx0)).2 (abs_le.mp (hbd 1 hx1)).2⟩)
  have hg_val : ∫ x, g x ∂(G2.prod P2) = 1 / Real.pi := by
    rw [integral_prod g hg_int]
    have hae_G2 : ∀ᵐ h : ℂ × ℂ ∂G2, h.1 ≠ 0 ∧ h.2 ≠ 0 := by
      dsimp only [G2]; rw [← scaledComplexGaussianMeasure_one]
      exact (Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero_scaledComplexGaussianMeasure
        one_ne_zero)).and (Measure.quasiMeasurePreserving_snd.ae
        (ae_ne_zero_scaledComplexGaussianMeasure one_ne_zero))
    have hinner : (fun h : ℂ × ℂ ↦ ∫ p : Fin 2 → ℂ, g (h, p) ∂P2) =ᵐ[G2]
        fun h ↦ (‖h.1‖ * ‖h.2‖) * (4 / Real.pi ^ 2) := by
      filter_upwards [hae_G2] with h ⟨hh1, hh2⟩
      let u := unitNormalize (star h.1 * h.2)
      have hP2_rot : P2.map (fun p q ↦ p q * u) = P2 := by
        rw [Measure.pi_map_pi (f := fun _ (z : ℂ) ↦ z * u) (fun _ ↦ by fun_prop)]; congr 1
        funext q; rw [show (fun z : ℂ ↦ z * u) = fun z ↦ u * z from funext fun z ↦ mul_comm z u]
        exact map_mul_unitPhaseMeasure
          (norm_unitNormalize_of_ne_zero (mul_ne_zero (star_ne_zero.mpr hh1) hh2))
      have hsup (p : Fin 2 → ℂ) : max ((p 0).re) ((p 1).re) =
          Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩ (fun q ↦ (p q).re) := le_antisymm
        (max_le (Finset.le_sup' (fun q ↦ (p q).re) (Finset.mem_univ 0)) (Finset.le_sup'
          (fun q ↦ (p q).re) (Finset.mem_univ 1)))
        (Finset.sup'_le _ _ fun q _ ↦ by fin_cases q <;> simp)
      dsimp only [g]; rw [integral_const_mul]; congr 1
      have hmap : ∫ p : Fin 2 → ℂ, (fun p : Fin 2 → ℂ ↦ max ((p 0).re) ((p 1).re)) p ∂
          (P2.map (fun (p : Fin 2 → ℂ) q ↦ p q * u)) =
          ∫ p : Fin 2 → ℂ, max ((p 0 * u).re) ((p 1 * u).re) ∂P2 :=
        integral_map (measurable_pi_iff.mpr fun q ↦
          (measurable_pi_apply q).mul measurable_const).aemeasurable
          (by fun_prop : Measurable fun p : Fin 2 → ℂ ↦
            max ((p 0).re) ((p 1).re)).aestronglyMeasurable
      rw [hP2_rot] at hmap; rw [← hmap]
      simp_rw [hsup]
      rw [integral_max_re_pi_unitPhaseMeasure 2 (by decide), randomTrainingGainCoeff_two]
    rw [integral_congr_ae hinner, integral_mul_const, integral_prod_mul (fun z : ℂ ↦ ‖z‖)
      (fun z : ℂ ↦ ‖z‖), integral_norm_stdComplexGaussianMeasure]
    field_simp [Real.pi_ne_zero]; rw [Real.sq_sqrt Real.pi_nonneg]; ring
  have hr_sq (n : Fin 2) : Integrable (fun ω ↦ ‖h_r n ω‖ ^ 2) μ :=
    (hh_r n).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure 1)
  have hM2_val : ∫ ω, M ω ^ 2 ∂μ = 2 + 2 / Real.pi := by
    rw [integral_congr_ae hM2_ae, integral_add ((hr_sq 0).fun_add (hr_sq 1))
      ((hjoint.integrable_fun_comp hg_int).const_mul 2), integral_add (hr_sq 0) (hr_sq 1),
      integral_const_mul, integral_norm_sq_of_hasLaw (hh_r 0), integral_norm_sq_of_hasLaw (hh_r 1),
      show ∫ ω, g ((h_r 0 ω, h_r 1 ω), ![ψ 0 ω, ψ 1 ω]) ∂μ = 1 / Real.pi by
        rw [← hg_val, ← hjoint.integral_comp hg_meas.aestronglyMeasurable]; rfl]; norm_num; ring
  refine ⟨hM_sq_int, hM_int, hM2_val, ?_⟩; let m := ∫ ω, M ω ∂μ
  have hsub : Integrable (fun ω ↦ M ω ^ 2 - 2 * m * M ω) μ := hM_sq_int.sub (hM_int.const_mul _)
  have hdiff : 0 ≤ ∫ ω, (M ω ^ 2 - 2 * m * M ω) + m ^ 2 ∂μ := integral_nonneg fun ω ↦ by
    rw [show (M ω ^ 2 - 2 * m * M ω) + m ^ 2 = (M ω - m) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add hsub (integrable_const (m ^ 2)), integral_sub hM_sq_int (hM_int.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hdiff
  have hpi : 2 + 2 / Real.pi < 4 := by
    have := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)
    linarith
  nlinarith [lt_of_le_of_lt (by linarith [hM2_val, hdiff] : m ^ 2 ≤ 2 + 2 / Real.pi) hpi]

/-- Counterexample refuting `prop5UpperBound` for `noisySisoTrainingPower`. -/
theorem disproof_proposition_5 :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {N Q : ℕ}, 2 ≤ N → ∀ (hQ : 2 ≤ Q), ∀ {P ρ_r ρ_d σ_Q : ℝ},
        0 < P → 0 < ρ_r → 0 < ρ_d → 0 < σ_Q →
        ∀ {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ}
          {φ : Fin Q → Fin N → Ω → ℂ} {ε : Fin Q → Ω → ℂ},
        IsStandingNoisyTrainingModel ρ_r ρ_d σ_Q h_r h_d φ ε μ →
        noisySisoTrainingPower (le_trans (by decide) hQ) P h_r h_d φ ε μ ≤
          prop5UpperBound P N Q ρ_r ρ_d σ_Q) := by
  intro hall; have hc : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨Ω, _, μ, hprob, h_r, h_d, φ, ε, hmodel, _⟩ :=
    standingNoisyTrainingModel_nonempty 2 2 one_pos hc hc
  have hbad := hall (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) one_pos one_pos hc hc hmodel
  have hq_ae := aemeasurable_noisySelectedIndex (by decide : 1 ≤ 2) hmodel
  have hF_meas := noisyModel_aemeasurable hmodel; rcases hmodel with ⟨hindep, hh_r, hh_d, hφ, hε⟩
  let ι := Fin 2 ⊕ Unit ⊕ (Fin 2 × Fin 2) ⊕ Fin 2
  let iPhi (q n : Fin 2) : ι := Sum.inr (Sum.inr (Sum.inl (q, n)))
  let S : Fin 2 → Ω → ℂ := fun q ω ↦ φ q 0 ω * h_r 0 ω + φ q 1 ω * h_r 1 ω
  let M : Ω → ℝ := fun ω ↦ max ‖S 0 ω‖ ‖S 1 ω‖
  let E : Ω → ℝ := fun ω ↦ ‖h_d ω‖ + 2 * (‖ε 0 ω‖ + ‖ε 1 ω‖)
  let q_hat : Ω → Fin 2 := fun ω ↦ noisySelectedIndex (by decide : 1 ≤ 2)
    (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω) (fun q ↦ ε q ω)
  let Z : Ω → ℝ := fun ω ↦ ‖S (q_hat ω) ω + h_d ω‖ ^ 2
  have hZ_eq : noisySisoTrainingPower (by decide : 1 ≤ 2) 1 h_r h_d φ ε μ = ∫ ω, Z ω ∂μ := by
    rw [noisySisoTrainingPower_def, one_mul]; congr 1; funext ω
    simp [Z, S, q_hat, Fin.sum_univ_two]
  have hpt (ω : Ω) : M ω ^ 2 - 2 * M ω * E ω ≤ Z ω := by
    have hq (q : Fin 2) : ‖S q ω‖ - E ω ≤ ‖S (q_hat ω) ω + h_d ω‖ := by
      have hmax := le_norm_noisySelectedIndex (by decide : 1 ≤ 2) (fun n ↦ h_r n ω) (h_d ω)
        (fun r n ↦ φ r n ω) (fun r ↦ ε r ω) q
      simp only [Fin.sum_univ_two] at hmax
      have h1 := norm_sub_le_norm_add (S q ω) (h_d ω + ε q ω); rw [← add_assoc] at h1
      have h2 := norm_sub_le_norm_add (S (q_hat ω) ω + h_d ω + ε (q_hat ω) ω) (-ε (q_hat ω) ω)
      simp only [add_neg_cancel_right, norm_neg] at h2
      have hε_le (r : Fin 2) : ‖ε r ω‖ ≤ ‖ε 0 ω‖ + ‖ε 1 ω‖ := by
        fin_cases r <;> dsimp <;> linarith [norm_nonneg (ε 0 ω), norm_nonneg (ε 1 ω)]
      change ‖S q ω‖ - (‖h_d ω‖ + 2 * (‖ε 0 ω‖ + ‖ε 1 ω‖)) ≤ _
      linarith only [hmax, h1, norm_add_le (h_d ω) (ε q ω), h2, hε_le q, hε_le (q_hat ω)]
    have hle : M ω - E ω ≤ ‖S (q_hat ω) ω + h_d ω‖ :=
      sub_le_iff_le_add.mpr (max_le (sub_le_iff_le_add.mp (hq 0)) (sub_le_iff_le_add.mp (hq 1)))
    by_cases hbc : 0 ≤ M ω - E ω
    · nlinarith only [pow_le_pow_left₀ hbc hle 2, sq_nonneg (E ω)]
    · have hEn : 0 ≤ E ω := by dsimp [E]; positivity
      have hMn : 0 ≤ M ω := le_trans (norm_nonneg (S 0 ω)) (le_max_left (‖S 0 ω‖) (‖S 1 ω‖))
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hMn (by linarith only [hbc, hEn] :
        M ω - 2 * E ω ≤ 0), sq_nonneg ‖S (q_hat ω) ω + h_d ω‖]
  have hS_meas (q : Fin 2) : AEStronglyMeasurable (S q) μ :=
    ((hφ q 0).aemeasurable.aestronglyMeasurable.mul (hh_r 0).aemeasurable.aestronglyMeasurable).add
      ((hφ q 1).aemeasurable.aestronglyMeasurable.mul (hh_r 1).aemeasurable.aestronglyMeasurable)
  have hM_meas : AEStronglyMeasurable M μ := (hS_meas 0).norm.sup (hS_meas 1).norm
  have hψ_ind : (fun ω ↦ star (φ 0 0 ω) * φ 0 1 ω) ⟂ᵢ[μ] fun ω ↦ star (φ 1 0 ω) * φ 1 1 ω :=
    (hindep.indepFun_prodMk_prodMk₀ hF_meas (iPhi 0 0) (iPhi 0 1) (iPhi 1 0) (iPhi 1 1)
      (by decide) (by decide) (by decide) (by decide)).comp
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ star p.1 * p.2)
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ star p.1 * p.2)
  let T1 : Finset ι := {Sum.inl 0, Sum.inl 1}
  let T2 : Finset ι := {iPhi 0 0, iPhi 0 1, iPhi 1 0, iPhi 1 1}
  obtain ⟨hM_sq_int, hM_int, hM2_val, hM_int_lt⟩ := integral_max_two_phase_pair hh_r hφ
    (hindep.indepFun (by decide : (Sum.inl 0 : ι) ≠ Sum.inl 1)) hψ_ind
    (fun q ↦ hindep.indepFun (i := iPhi q 0) (j := iPhi q 1) (by intro h; simp [iPhi] at h))
    ((hindep.indepFun_finset₀ T1 T2 (by decide) hF_meas).comp
      (by fun_prop :
        Measurable fun v : T1 → ℂ ↦ (v ⟨Sum.inl 0, by decide⟩, v ⟨Sum.inl 1, by decide⟩))
      (by fun_prop : Measurable fun v : T2 → ℂ ↦ ![star (v ⟨iPhi 0 0, by decide⟩) *
        v ⟨iPhi 0 1, by decide⟩, star (v ⟨iPhi 1 0, by decide⟩) * v ⟨iPhi 1 1, by decide⟩]))
  have hd_norm := hh_d.integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure (1 / 100))
  have hε_norm (q : Fin 2) :=
    (hε q).integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure (1 / 100))
  have hE_int : Integrable E μ := hd_norm.fun_add (((hε_norm 0).fun_add (hε_norm 1)).const_mul 2)
  have hME_ind : M ⟂ᵢ[μ] E := by
    let S1 : Finset ι := {Sum.inl 0, Sum.inl 1, iPhi 0 0, iPhi 0 1, iPhi 1 0, iPhi 1 1}
    let S2 : Finset ι :=
      {Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inr 0)), Sum.inr (Sum.inr (Sum.inr 1))}
    exact (hindep.indepFun_finset₀ S1 S2 (by decide) hF_meas).comp
      (by fun_prop : Measurable fun v : S1 → ℂ ↦ max ‖v ⟨iPhi 0 0, by decide⟩ *
        v ⟨Sum.inl 0, by decide⟩ + v ⟨iPhi 0 1, by decide⟩ * v ⟨Sum.inl 1, by decide⟩‖
        ‖v ⟨iPhi 1 0, by decide⟩ * v ⟨Sum.inl 0, by decide⟩ + v ⟨iPhi 1 1, by decide⟩ *
        v ⟨Sum.inl 1, by decide⟩‖)
      (by fun_prop : Measurable fun v : S2 → ℂ ↦ ‖v ⟨Sum.inr (Sum.inl ()), by decide⟩‖ + 2 *
        (‖v ⟨Sum.inr (Sum.inr (Sum.inr 0)), by decide⟩‖ +
         ‖v ⟨Sum.inr (Sum.inr (Sum.inr 1)), by decide⟩‖))
  have hME_int : Integrable (fun ω ↦ 2 * M ω * E ω) μ := by
    simpa [Pi.mul_def, mul_assoc] using (hME_ind.integrable_mul hM_int hE_int).const_mul 2
  have hZ_int : Integrable Z μ := by
    refine ((hM_sq_int.fun_add (hh_d.integrable_fun_comp
      (integrable_norm_sq_scaledComplexGaussianMeasure (1 / 100)))).const_mul 2).mono
      (((aestronglyMeasurable_apply_fin hq_ae hS_meas).add
        hh_d.aemeasurable.aestronglyMeasurable).norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have htri : ‖S (q_hat ω) ω + h_d ω‖ ≤ M ω + ‖h_d ω‖ := (norm_add_le _ _).trans (add_le_add (by
      by_cases h0 : q_hat ω = 0; · rw [h0]; exact le_max_left _ _
      · rw [show q_hat ω = 1 by omega]; exact le_max_right _ _) le_rfl)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (M ω - ‖h_d ω‖)]
  have hZ_lower : (∫ ω, M ω ^ 2 ∂μ) - 2 * (∫ ω, M ω ∂μ) * (∫ ω, E ω ∂μ) ≤ ∫ ω, Z ω ∂μ := by
    have hsub : Integrable (fun ω ↦ M ω ^ 2 - 2 * M ω * E ω) μ := hM_sq_int.sub hME_int
    have hm := integral_mono hsub hZ_int hpt; rw [integral_sub hM_sq_int hME_int] at hm
    have heq : ∫ ω, 2 * M ω * E ω ∂μ = 2 * (∫ ω, M ω ∂μ) * (∫ ω, E ω ∂μ) := by
      simp_rw [mul_assoc, integral_const_mul,
        hME_ind.integral_fun_mul_eq_mul_integral hM_meas hE_int.aestronglyMeasurable]
    linarith only [hm, heq]
  have hE_lt : ∫ ω, E ω ∂μ < 1 / 20 := by
    have hne (X : Ω → ℂ) (hX : HasLaw X (scaledComplexGaussianMeasure (1 / 100)) μ) :
        ∫ ω, ‖X ω‖ ∂μ = Real.sqrt Real.pi / 2 / 100 := by
      rw [show (fun ω ↦ ‖X ω‖) = norm ∘ X from rfl, hX.integral_comp
        continuous_norm.aestronglyMeasurable, integral_norm_scaledComplexGaussianMeasure,
        abs_of_pos (by norm_num)]; ring
    have hE_val : ∫ ω, E ω ∂μ = 5 * (Real.sqrt Real.pi / 2) / 100 := by
      dsimp only [E]; rw [integral_add hd_norm (((hε_norm 0).fun_add (hε_norm 1)).const_mul 2),
        integral_const_mul, integral_add (hε_norm 0) (hε_norm 1), hne _ hh_d, hne _ (hε 0),
        hne _ (hε 1)]; ring
    linarith only [hE_val, (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2] :
      Real.pi < 2 ^ 2)]
  have hM2 : ∫ ω, M ω ^ 2 ∂μ = 2 + 2 / Real.pi := hM2_val
  have hM1 : ∫ ω, M ω ∂μ < 2 := hM_int_lt
  have hE_nn : 0 ≤ ∫ ω, E ω ∂μ := integral_nonneg fun ω ↦ by dsimp [E]; positivity
  have hME_prod : 2 * (∫ ω, M ω ∂μ) * (∫ ω, E ω ∂μ) < 2 * 2 * (1 / 20) := by
    nlinarith only [hM1, hE_lt, hE_nn]
  have hZ_gt : 9 / 5 + 2 / Real.pi < ∫ ω, Z ω ∂μ := by
    linarith only [hZ_lower, hM2, hME_prod]
  have hRHS_le : prop5UpperBound 1 2 2 1 (1 / 100) (1 / 100) ≤
      2 + 1 / 10000 + 4 / (100 * Real.pi) + 8 / Real.pi ^ 3 := by
    have h1 : 1 ^ 2 / Real.sqrt (1 ^ 2 + (1 / 100 : ℝ) ^ 2) ≤ 1 := (div_le_one
      (Real.sqrt_pos.mpr (by positivity))).mpr (by
        rw [show (1 : ℝ) ^ 2 = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num))
    have h2 : 1 ^ 4 / (1 ^ 2 + (1 / 100 : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by norm_num)
    calc prop5UpperBound 1 2 2 1 (1 / 100) (1 / 100)
        ≤ 1 * ((2 : ℝ) * 1 ^ 2 + (1 / 100) ^ 2 +
            (Real.pi / 2) * (2 : ℝ) * 1 * (1 / 100) * (4 / Real.pi ^ 2) +
            (Real.pi / 4) * (2 : ℝ) * ((2 : ℝ) - 1) * 1 * (4 / Real.pi ^ 2) ^ 2) := by
          rw [prop5UpperBound_def, randomTrainingGainCoeff_two]; push_cast; gcongr
      _ = 2 + 1 / 10000 + 4 / (100 * Real.pi) + 8 / Real.pi ^ 3 := by
          field_simp [Real.pi_ne_zero]; ring
  have hmul := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le hZ_gt ((hZ_eq ▸ hbad).trans hRHS_le)) (pow_pos Real.pi_pos 3)
  have hl : (9 / 5 + 2 / Real.pi) * Real.pi ^ 3 = (9 / 5 : ℝ) * Real.pi ^ 3 + 2 * Real.pi ^ 2 := by
    field_simp [Real.pi_ne_zero]
  have hr : (2 + 1 / 10000 + 4 / (100 * Real.pi) + 8 / Real.pi ^ 3) * Real.pi ^ 3 =
      (20001 / 10000 : ℝ) * Real.pi ^ 3 + (1 / 25 : ℝ) * Real.pi ^ 2 + 8 := by
    field_simp [Real.pi_ne_zero]; ring
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi3 : Real.pi ^ 3 < (315 / 100 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by linarith only [Real.pi_lt_d2]) Real.pi_pos.le (by decide : 3 ≠ 0)
  linarith only [hmul, hl, hr, hpi2, hpi3]

end Papers.arxiv_2105_14484

end
