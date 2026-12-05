module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.SelfRepellingMeasure

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Partition Function Lower Bound via Tilted Drift Measure

This module formalizes Section 2.4 (`\eqref{hat-P-meas}`--`\eqref{log-z}`),
`Proposition \ref{prop-bnd-I}(iii)`, and Section 4 (`\eqref{l2-dec}`--`\eqref{i2-fin}`) of Mueller
and Neuman (*The Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Shifted Gaussian law and Cameron--Martin / Radon--Nikodym tilt**:
   `shiftedModeMean`, `shiftedModeLaw`, `shiftedDgffMeasure`, `tiltLogLikelihood`,
   `partitionFunction_eq_shifted_integral`, and Jensen's lower bound
   `-(driftCollisionEnergy + driftTiltEntropy) ≤ Real.log (partitionFunction d d N β γ)`
   (`\eqref{log-z}`).
2. **Exact formula and upper bound on $I_2$ (`Proposition \ref{prop-bnd-I}(iii)`)**:
   `driftTiltEntropy_eq` (`\eqref{i2-fin}`) and `driftTiltEntropy_le` (`d ≥ 2`).

## Main declarations

* `Papers.arxiv_2112_13007.shiftedModeLaw`, `Papers.arxiv_2112_13007.shiftedDgffMeasure`,
  `Papers.arxiv_2112_13007.driftCollisionEnergy`, `Papers.arxiv_2112_13007.driftTiltEntropy`,
  `Papers.arxiv_2112_13007.neg_add_le_log_partitionFunction`: tilted measure $\hat P^{(a)}$ and
  Jensen lower bound `\eqref{log-z}`.
* `Papers.arxiv_2112_13007.driftTiltEntropy_eq`, `Papers.arxiv_2112_13007.driftTiltEntropy_le`:
  exact representation `\eqref{i2-fin}` and `Proposition \ref{prop-bnd-I}(iii)`.

## Source correspondence

* Section 2.4 (`\eqref{hat-P-meas}`--`\eqref{log-z}`, `main.tex` lines 572--610):
  `shiftedModeLaw`, `shiftedDgffMeasure`, `tiltLogLikelihood`,
  `partitionFunction_eq_shifted_integral`, `neg_add_le_log_partitionFunction`.
* Section 2.4 & Section 4 (`Proposition \ref{prop-bnd-I}(iii)`, `main.tex` lines 626--630,
  809--910): `driftTiltEntropy_eq`, `driftTiltEntropy_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Shifted Gaussian Law and Cameron--Martin Tilt -/

section TiltedMeasure

/-- Mode-space mean shift `μ_{i, k} = (driftModeShift d N a k)_i` corresponding to adding the
linear drift `a x` (`\eqref{u-drift}`). -/
def shiftedModeMean (d N : ℕ) (a : ℝ) (idx : ModeIdx d d N) : ℝ :=
  (driftModeShift d N a idx.2).ofLp idx.1

/-- Definitional unfolding of `shiftedModeMean`. -/
theorem shiftedModeMean_def (d N : ℕ) (a : ℝ) (idx : ModeIdx d d N) :
    shiftedModeMean d N a idx = (driftModeShift d N a idx.2).ofLp idx.1 :=
  rfl

/-- Adding `shiftedModeMean d N a` in mode space adds `linearDriftField d N a` in physical space
(`1 ≤ d`). -/
theorem modeCoordsToField_add_shiftedModeMean {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (a : ℝ)
    (x : ModeIdx d d N → ℝ) :
    modeCoordsToField (x + shiftedModeMean d N a) =
      modeCoordsToField x + linearDriftField d N a := by
  have hlin :
      modeCoordsToField (x + shiftedModeMean d N a) =
        modeCoordsToField x + modeCoordsToField (shiftedModeMean d N a) :=
    (modeCoordsToFieldLinearMap d d N).map_add x (shiftedModeMean d N a)
  have hshift : modeCoordsToField (shiftedModeMean d N a) = linearDriftField d N a := by
    rw [modeCoordsToField_eq_modeSynthesisField]
    have hvec :
        (fun k : NonzeroMode d N ↦
          WithLp.toLp 2 (fun i : Fin d ↦ shiftedModeMean d N a (i, k))) =
          driftModeShift d N a := by
      funext k
      ext i
      rfl
    rw [hvec]
    exact modeSynthesisField_driftModeShift hd N a
  rw [hlin, hshift]

/-- Shifted product Gaussian law `\hat P^{(a)}` on mode coordinates (`\eqref{u-drift}`). -/
def shiftedModeLaw (d N : ℕ) (β a : ℝ) : Measure (ModeIdx d d N → ℝ) :=
  Measure.pi fun idx : ModeIdx d d N ↦
    gaussianReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2)

/-- Definitional unfolding of `shiftedModeLaw`. -/
theorem shiftedModeLaw_def (d N : ℕ) (β a : ℝ) :
    shiftedModeLaw d N β a =
      Measure.pi fun idx : ModeIdx d d N ↦
        gaussianReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) :=
  rfl

instance isProbabilityMeasure_shiftedModeLaw (d N : ℕ) (β a : ℝ) :
    IsProbabilityMeasure (shiftedModeLaw d N β a) := by
  rw [shiftedModeLaw_def]
  infer_instance

/-- Law of the drifted field `u_a` on `FieldSpace d d N` under `\hat P^{(a)}`. -/
def shiftedDgffMeasure (d N : ℕ) (β a : ℝ) : Measure (FieldSpace d d N) :=
  (shiftedModeLaw d N β a).map modeCoordsToField

/-- Definitional unfolding of `shiftedDgffMeasure`. -/
theorem shiftedDgffMeasure_def (d N : ℕ) (β a : ℝ) :
    shiftedDgffMeasure d N β a = (shiftedModeLaw d N β a).map modeCoordsToField :=
  rfl

instance isProbabilityMeasure_shiftedDgffMeasure (d N : ℕ) (β a : ℝ) :
    IsProbabilityMeasure (shiftedDgffMeasure d N β a) where
  measure_univ := by
    rw [shiftedDgffMeasure_def,
      Measure.map_apply (measurable_modeCoordsToField d d N) MeasurableSet.univ]
    simp

/-- `shiftedDgffMeasure d N β a` is the pushforward of `dgffMeasure d d N β` under translation by
`linearDriftField d N a` (`1 ≤ d`). -/
theorem shiftedDgffMeasure_eq_map_add {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (β a : ℝ) :
    shiftedDgffMeasure d N β a =
      (dgffMeasure d d N β).map (fun u : FieldSpace d d N ↦ u + linearDriftField d N a) := by
  have hshift_pi :
      shiftedModeLaw d N β a =
        (modeLaw d d N β).map (fun x : ModeIdx d d N → ℝ ↦ x + shiftedModeMean d N a) := by
    rw [shiftedModeLaw_def, modeLaw_def]
    have hcomp :
        (fun x : ModeIdx d d N → ℝ ↦ x + shiftedModeMean d N a) =
          fun x idx ↦ (fun t : ℝ ↦ t + shiftedModeMean d N a idx) (x idx) := rfl
    rw [hcomp, Measure.pi_map_pi fun idx ↦ (measurable_add_const _).aemeasurable]
    congr 1
    funext idx
    rw [gaussianReal_map_add_const, zero_add]
  have hmeas_add :
      Measurable (fun u : FieldSpace d d N ↦ u + linearDriftField d N a) :=
    (continuous_id.add continuous_const).measurable
  have hmeas_shift :
      Measurable (fun x : ModeIdx d d N → ℝ ↦ x + shiftedModeMean d N a) :=
    (continuous_id.add continuous_const).measurable
  rw [shiftedDgffMeasure_def, hshift_pi, dgffMeasure_def,
    Measure.map_map (measurable_modeCoordsToField d d N) hmeas_shift,
    Measure.map_map hmeas_add (measurable_modeCoordsToField d d N)]
  congr 1
  funext x
  exact modeCoordsToField_add_shiftedModeMean hd N a x

/-- Log Radon--Nikodym tilt
`\log(d\hat P^{(a)} / dP) = ∑_{i, k} β λ_k (2 μ_{i,k} x_{i,k} - μ_{i,k}^2)`
(`\eqref{hat-P-meas}`, `\eqref{y-rv}`). -/
def tiltLogLikelihood (d N : ℕ) (β a : ℝ) (x : ModeIdx d d N → ℝ) : ℝ :=
  ∑ idx : ModeIdx d d N,
    β * eigVal idx.2.1 *
      (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2)

/-- Definitional unfolding of `tiltLogLikelihood`. -/
theorem tiltLogLikelihood_def (d N : ℕ) (β a : ℝ) (x : ModeIdx d d N → ℝ) :
    tiltLogLikelihood d N β a x =
      ∑ idx : ModeIdx d d N,
        β * eigVal idx.2.1 *
          (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2) :=
  rfl

/-- Continuity of `tiltLogLikelihood d N β a`. -/
theorem continuous_tiltLogLikelihood (d N : ℕ) (β a : ℝ) :
    Continuous (fun x ↦ tiltLogLikelihood d N β a x) := by
  simp_rw [tiltLogLikelihood_def]
  exact Finset.induction_on Finset.univ (by simp [continuous_const]) fun idx s hi ih ↦ by
    simp only [Finset.sum_insert hi]
    exact (continuous_const.mul
      ((continuous_const.mul (continuous_apply idx)).sub continuous_const)).add ih

/-- Measurability of `tiltLogLikelihood d N β a`. -/
theorem measurable_tiltLogLikelihood (d N : ℕ) (β a : ℝ) :
    Measurable (fun x ↦ tiltLogLikelihood d N β a x) :=
  (continuous_tiltLogLikelihood d N β a).measurable

/-- Pointwise Gaussian PDF ratio identity for each mode coordinate. -/
private lemma gaussianPDFReal_zero_eq_mul_exp (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    gaussianPDFReal 0 v t =
      gaussianPDFReal μ v t * Real.exp (-(2 * μ * t - μ ^ 2) / (2 * (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [gaussianPDFReal_def, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hv_pos.ne']
  ring

/-- Exact tilted expectation formula for `partitionFunction` (`\eqref{z-hat-mod}`--`\eqref{y-rv}`):
`Z_N = \hat E^{(a)}[ℰ_N(u) \exp(-\log(d\hat P^{(a)} / dP))]`. -/
theorem partitionFunction_eq_shifted_integral (d N : ℕ) {β : ℝ} (hβ : 0 < β) (γ a : ℝ) :
    partitionFunction d d N β γ =
      ∫ x : ModeIdx d d N → ℝ,
        selfRepellingWeight d d N γ (modeCoordsToField x) *
          Real.exp (-tiltLogLikelihood d N β a x) ∂(shiftedModeLaw d N β a) := by
  have hshift_dens :
      shiftedModeLaw d N β a =
        (MeasureTheory.volume : Measure (ModeIdx d d N → ℝ)).withDensity (fun x ↦
          ∏ idx : ModeIdx d d N,
            gaussianPDF (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx)) := by
    let f : ModeIdx d d N → ℝ → ℝ≥0∞ :=
      fun idx ↦ gaussianPDF (shiftedModeMean d N a idx) (modeVariance d N β idx.2)
    have hf_meas : ∀ idx : ModeIdx d d N, Measurable (f idx) :=
      fun idx ↦ measurable_gaussianPDF _ _
    have hpi :
        shiftedModeLaw d N β a =
          Measure.pi fun idx : ModeIdx d d N ↦ MeasureTheory.volume.withDensity (f idx) := by
      rw [shiftedModeLaw_def]
      congr 1
      funext idx
      exact gaussianReal_of_var_ne_zero _ (modeVariance_ne_zero hβ idx.2)
    have hsf : ∀ idx : ModeIdx d d N, SigmaFinite (MeasureTheory.volume.withDensity (f idx)) :=
      fun idx ↦ by
        rw [← gaussianReal_of_var_ne_zero _ (modeVariance_ne_zero hβ idx.2)]
        infer_instance
    rw [hpi, MeasureTheory.volume_pi,
      TauCeti.pi_withDensity (fun _ ↦ (MeasureTheory.volume : Measure ℝ)) hf_meas]
  have hmeas_lhs :
      AEMeasurable
        (fun x : ModeIdx d d N → ℝ ↦
          (dgffNormConst d d N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x)))
        MeasureTheory.volume := by
    have h1 :
        Continuous (fun x : ModeIdx d d N → ℝ ↦
          (dgffNormConst d d N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (by
          have heq :
              (fun x : ModeIdx d d N → ℝ ↦ dirichletEnergy (modeCoordsToField x)) =
                fun x ↦ ∑ idx : ModeIdx d d N, eigVal idx.2.1 * x idx ^ 2 := by
            ext x; exact dirichletEnergy_modeCoordsToField x
          rw [heq]
          exact Finset.induction_on Finset.univ (by simp [continuous_const]) fun idx s hi ih ↦ by
            simp only [Finset.sum_insert hi]
            exact (continuous_const.mul ((continuous_apply idx).pow 2)).add ih)))
    exact h1.measurable.aemeasurable
  have hnn_lhs :
      0 ≤ᵐ[MeasureTheory.volume]
        fun x : ModeIdx d d N → ℝ ↦
          (dgffNormConst d d N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x)) :=
    Filter.Eventually.of_forall fun x ↦
      mul_nonneg (inv_nonneg.mpr (dgffNormConst_pos hβ).le) (Real.exp_pos _).le
  have hmeas_rhs :
      AEMeasurable
        (fun x : ModeIdx d d N → ℝ ↦
          ∏ idx : ModeIdx d d N,
            gaussianPDFReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx))
        MeasureTheory.volume :=
    (Finset.measurable_prod Finset.univ fun idx _ ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply idx)).aemeasurable
  have hnn_rhs :
      0 ≤ᵐ[MeasureTheory.volume]
        fun x : ModeIdx d d N → ℝ ↦
          ∏ idx : ModeIdx d d N,
            gaussianPDFReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx) :=
    Filter.Eventually.of_forall fun x ↦
      Finset.prod_nonneg fun idx _ ↦ gaussianPDFReal_nonneg _ _ _
  have hprod_ofReal :
      (fun x : ModeIdx d d N → ℝ ↦
        ∏ idx : ModeIdx d d N,
          gaussianPDF (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx)) =
      fun x ↦ ENNReal.ofReal (∏ idx : ModeIdx d d N,
        gaussianPDFReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx)) := by
    funext x
    simp_rw [gaussianPDF_def]
    exact (ENNReal.ofReal_prod_of_nonneg fun idx _ ↦ gaussianPDFReal_nonneg _ _ _).symm
  rw [partitionFunction_def, dgffMeasure_def,
    integral_map (measurable_modeCoordsToField d d N).aemeasurable
      (measurable_selfRepellingWeight d d N γ).aestronglyMeasurable,
    modeLaw_eq_withDensity hβ, TauCeti.Probability.integral_withDensity_ofReal hmeas_lhs hnn_lhs,
    hshift_dens, hprod_ofReal, TauCeti.Probability.integral_withDensity_ofReal hmeas_rhs hnn_rhs]
  congr 1
  funext x
  have hgauss_eq :
      (dgffNormConst d d N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x)) =
        ∏ idx : ModeIdx d d N,
          gaussianPDFReal 0 (modeVariance d N β idx.2) (x idx) := by
    simp_rw [gaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      ← Real.exp_sum, dgffNormConst_def]
    congr 2
    rw [dirichletEnergy_modeCoordsToField,
      Finset.mul_sum (s := (Finset.univ : Finset (ModeIdx d d N)))]
    congr 2
    funext idx
    rw [coe_modeVariance_of_pos hβ idx.2]
    have hk_ne : eigVal idx.2.1 ≠ 0 := (eigVal_nonzeroMode_pos idx.2).ne'
    field_simp [hβ.ne', hk_ne]
  have hratio :
      (∏ idx : ModeIdx d d N, gaussianPDFReal 0 (modeVariance d N β idx.2) (x idx)) =
        (∏ idx : ModeIdx d d N,
          gaussianPDFReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx)) *
        Real.exp (-tiltLogLikelihood d N β a x) := by
    have hprod_eq :
        (∏ idx : ModeIdx d d N, gaussianPDFReal 0 (modeVariance d N β idx.2) (x idx)) =
          ∏ idx : ModeIdx d d N,
            gaussianPDFReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2) (x idx) *
              Real.exp (-(2 * shiftedModeMean d N a idx * x idx -
                shiftedModeMean d N a idx ^ 2) / (2 * (modeVariance d N β idx.2 : ℝ))) :=
      Finset.prod_congr rfl fun idx _ ↦
        gaussianPDFReal_zero_eq_mul_exp (shiftedModeMean d N a idx)
          (modeVariance_ne_zero hβ idx.2) (x idx)
    rw [hprod_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    dsimp [tiltLogLikelihood]
    rw [← Finset.sum_neg_distrib]
    congr 2
    funext idx
    rw [coe_modeVariance_of_pos hβ idx.2]
    have hk_ne : eigVal idx.2.1 ≠ 0 := (eigVal_nonzeroMode_pos idx.2).ne'
    field_simp [hβ.ne', hk_ne]
  rw [hgauss_eq, hratio]
  ring

/-- Elementary Jensen inequality for `Real.exp` on a probability space:
`∫ Y dμ ≤ log (∫ exp(Y) dμ)`. -/
theorem integral_le_log_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hexp : Integrable (fun ω ↦ Real.exp (Y ω)) μ) :
    ∫ ω, Y ω ∂μ ≤ Real.log (∫ ω, Real.exp (Y ω) ∂μ) := by
  let m : ℝ := ∫ ω, Y ω ∂μ
  have h1 :
      1 ≤ Real.exp (-m) * ∫ ω, Real.exp (Y ω) ∂μ := by
    have hpt : ∀ ω : Ω, 1 + (Y ω - m) ≤ Real.exp (-m) * Real.exp (Y ω) := fun ω ↦ by
      rw [← Real.exp_add, add_comm (-m) (Y ω), ← sub_eq_add_neg]
      linarith [Real.add_one_le_exp (Y ω - m)]
    have hint_lhs : Integrable (fun ω : Ω ↦ 1 + (Y ω - m)) μ :=
      (integrable_const 1).add (hY.sub (integrable_const m))
    have hint_rhs : Integrable (fun ω : Ω ↦ Real.exp (-m) * Real.exp (Y ω)) μ :=
      hexp.const_mul _
    have hint_split :
        (∫ ω : Ω, (1 + (Y ω - m)) ∂μ) =
          (∫ _ω : Ω, (1 : ℝ) ∂μ) + ∫ ω : Ω, (Y ω - m) ∂μ :=
      integral_add (integrable_const 1) (hY.sub (integrable_const m))
    calc
      (1 : ℝ) = ∫ ω : Ω, (1 + (Y ω - m)) ∂μ := by
        rw [hint_split, integral_sub hY (integrable_const m)]
        simp [m]
      _ ≤ ∫ ω : Ω, Real.exp (-m) * Real.exp (Y ω) ∂μ := integral_mono hint_lhs hint_rhs hpt
      _ = Real.exp (-m) * ∫ ω : Ω, Real.exp (Y ω) ∂μ := integral_const_mul _ _
  have hm_le : Real.exp m ≤ ∫ ω, Real.exp (Y ω) ∂μ := by
    have hpos := Real.exp_pos m
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  change m ≤ Real.log (∫ ω, Real.exp (Y ω) ∂μ)
  rw [← Real.log_exp m]
  exact Real.log_le_log (Real.exp_pos m) hm_le

/-- Collision penalty expectation `I_1 = γ \hat E^{(a)}[∫ ℓ_N(y, u)^2 dy]` (`\eqref{log-z}`). -/
def driftCollisionEnergy (d N : ℕ) (β γ a : ℝ) : ℝ :=
  γ * ∫ u : FieldSpace d d N,
    (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a)

/-- Definitional unfolding of `driftCollisionEnergy`. -/
theorem driftCollisionEnergy_def (d N : ℕ) (β γ a : ℝ) :
    driftCollisionEnergy d N β γ a =
      γ * ∫ u : FieldSpace d d N,
        (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a) :=
  rfl

/-- Relative entropy / Cameron--Martin drift cost
`I_2 = \hat E^{(a)}[\log(d\hat P^{(a)} / dP)] = d β a^2 ∑_{j ≠ 0} α_j^2 λ_{j e_1}`
(`\eqref{log-z}`, `\eqref{i2-fin}`). -/
def driftTiltEntropy (d N : ℕ) (β a : ℝ) : ℝ :=
  ∫ x : ModeIdx d d N → ℝ, tiltLogLikelihood d N β a x ∂(shiftedModeLaw d N β a)

/-- Definitional unfolding of `driftTiltEntropy`. -/
theorem driftTiltEntropy_def (d N : ℕ) (β a : ℝ) :
    driftTiltEntropy d N β a =
      ∫ x : ModeIdx d d N → ℝ, tiltLogLikelihood d N β a x ∂(shiftedModeLaw d N β a) :=
  rfl

/-- Integrability of `u ↦ ∫ z, localTime d d N z u ^ 2` under any probability measure. -/
theorem integrable_integral_localTime_sq {d D N : ℕ} {μ : Measure (FieldSpace d D N)}
    [IsProbabilityMeasure μ] :
    Integrable (fun u : FieldSpace d D N ↦ ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2)
      μ := by
  refine Integrable.of_bound (measurable_integral_localTime_sq d D N).aestronglyMeasurable
    (((2 * N + 1) ^ d : ℝ) + ((2 * N + 1) ^ d : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (integral_localTime_sq_nonneg d D N u)]
  have hle := integral_localTime_sq_le d D N u
  have hsum :
      (∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
        if ∀ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1 then (1 : ℝ) else 0) ≤
      ((2 * N + 1) ^ d : ℝ) ^ 2 := by
    calc
      (∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
        if ∀ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1 then (1 : ℝ) else 0)
        ≤ ∑ _p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
            (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs <;> norm_num
      _ ≤ ∑ _p : CubePoint d N × CubePoint d N, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = ((2 * N + 1) ^ d : ℝ) ^ 2 := by
          simp [sq]
  linarith

/-- Integrability of coordinate projections `x ↦ x idx` under `shiftedModeLaw`. -/
private lemma integrable_eval_shiftedModeLaw (d N : ℕ) (β a : ℝ) (idx : ModeIdx d d N) :
    Integrable (fun x : ModeIdx d d N → ℝ ↦ x idx) (shiftedModeLaw d N β a) := by
  have hmp :
      MeasurePreserving (fun x : ModeIdx d d N → ℝ ↦ x idx) (shiftedModeLaw d N β a)
        (gaussianReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2)) := by
    rw [shiftedModeLaw_def]
    exact measurePreserving_eval _ idx
  have hint :
      Integrable (id : ℝ → ℝ)
        ((shiftedModeLaw d N β a).map (fun x : ModeIdx d d N → ℝ ↦ x idx)) := by
    rw [hmp.map_eq]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_map_measure hint.aestronglyMeasurable (measurable_pi_apply idx).aemeasurable).mp
    hint

/-- Exact expectation of `x ↦ x idx` under `shiftedModeLaw`: `\hat E^{(a)}[X_{i, k}] = μ_{i, k}`. -/
private lemma integral_eval_shiftedModeLaw (d N : ℕ) (β a : ℝ) (idx : ModeIdx d d N) :
    (∫ x : ModeIdx d d N → ℝ, x idx ∂(shiftedModeLaw d N β a)) = shiftedModeMean d N a idx := by
  have hmp :
      MeasurePreserving (fun x : ModeIdx d d N → ℝ ↦ x idx) (shiftedModeLaw d N β a)
        (gaussianReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2)) := by
    rw [shiftedModeLaw_def]
    exact measurePreserving_eval _ idx
  have hmap_int :
      (∫ y : ℝ, y ∂((shiftedModeLaw d N β a).map (fun x : ModeIdx d d N → ℝ ↦ x idx))) =
        ∫ x : ModeIdx d d N → ℝ, x idx ∂(shiftedModeLaw d N β a) :=
    integral_map (measurable_pi_apply idx).aemeasurable aestronglyMeasurable_id
  rw [← hmap_int, hmp.map_eq]
  exact integral_id_gaussianReal

/-- Integrability of `tiltLogLikelihood d N β a` under `shiftedModeLaw`. -/
private lemma integrable_tiltLogLikelihood (d N : ℕ) (β a : ℝ) :
    Integrable (fun x ↦ tiltLogLikelihood d N β a x) (shiftedModeLaw d N β a) := by
  simp_rw [tiltLogLikelihood_def]
  refine Finset.induction_on Finset.univ (integrable_zero _ _ _) fun idx s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  have hterm :
      Integrable (fun x : ModeIdx d d N → ℝ ↦
        β * eigVal idx.2.1 *
          (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2))
        (shiftedModeLaw d N β a) :=
    (((integrable_eval_shiftedModeLaw d N β a idx).const_mul _).sub
      (integrable_const _)).const_mul _
  exact hterm.add ih

/-- Jensen lower bound on `\log Z_N` (`\eqref{log-z}`):
`-(I_1 + I_2) ≤ \log Z_{N, d, d, β, γ}`. -/
theorem neg_add_le_log_partitionFunction (d N : ℕ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (a : ℝ) :
    -(driftCollisionEnergy d N β γ a + driftTiltEntropy d N β a) ≤
      Real.log (partitionFunction d d N β γ) := by
  let Y : (ModeIdx d d N → ℝ) → ℝ := fun x ↦
    -γ * (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z (modeCoordsToField x) ^ 2) -
      tiltLogLikelihood d N β a x
  have hlocal_int :
      Integrable
        (fun x : ModeIdx d d N → ℝ ↦
          ∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z (modeCoordsToField x) ^ 2)
        (shiftedModeLaw d N β a) := by
    have hcomp :
        (fun x : ModeIdx d d N → ℝ ↦
          ∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z (modeCoordsToField x) ^ 2) =
        (fun u : FieldSpace d d N ↦
          ∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∘ modeCoordsToField := rfl
    rw [hcomp]
    exact integrable_integral_localTime_sq.comp_measurable (measurable_modeCoordsToField d d N)
  have hY_int : Integrable Y (shiftedModeLaw d N β a) :=
    (hlocal_int.const_mul (-γ)).sub (integrable_tiltLogLikelihood d N β a)
  have hexp_eq :
      (fun x : ModeIdx d d N → ℝ ↦ Real.exp (Y x)) =
        fun x ↦ selfRepellingWeight d d N γ (modeCoordsToField x) *
          Real.exp (-tiltLogLikelihood d N β a x) := by
    funext x
    dsimp [Y]
    rw [sub_eq_add_neg, Real.exp_add, selfRepellingWeight_def]
  have hexp_int : Integrable (fun x ↦ Real.exp (Y x)) (shiftedModeLaw d N β a) := by
    rw [hexp_eq]
    have hmeas :
        AEStronglyMeasurable
          (fun x : ModeIdx d d N → ℝ ↦
            selfRepellingWeight d d N γ (modeCoordsToField x) *
              Real.exp (-tiltLogLikelihood d N β a x))
          (shiftedModeLaw d N β a) :=
      (((measurable_selfRepellingWeight d d N γ).comp (measurable_modeCoordsToField d d N)).mul
        (Real.continuous_exp.measurable.comp
          (measurable_tiltLogLikelihood d N β a).neg)).aestronglyMeasurable
    have hdom :
        Integrable
          (fun x : ModeIdx d d N → ℝ ↦ Real.exp (-tiltLogLikelihood d N β a x))
          (shiftedModeLaw d N β a) := by
      let X : ModeIdx d d N → (ModeIdx d d N → ℝ) → ℝ := fun idx x ↦
        (-2 * β * eigVal idx.2.1 * shiftedModeMean d N a idx) * x idx
      have hindep_coord :
          iIndepFun (fun idx (x : ModeIdx d d N → ℝ) ↦ x idx) (shiftedModeLaw d N β a) := by
        rw [shiftedModeLaw_def]
        exact iIndepFun_pi fun _ ↦ aemeasurable_id
      have hindep_X : iIndepFun X (shiftedModeLaw d N β a) :=
        hindep_coord.comp
          (fun idx t ↦ (-2 * β * eigVal idx.2.1 * shiftedModeMean d N a idx) * t)
          (fun _ ↦ measurable_const_mul _)
      have hmeas_X : ∀ idx, Measurable (X idx) :=
        fun idx ↦ measurable_const_mul _ |>.comp (measurable_pi_apply idx)
      have hint_X : ∀ idx ∈ (Finset.univ : Finset (ModeIdx d d N)),
          Integrable (fun x : ModeIdx d d N → ℝ ↦ Real.exp (1 * X idx x))
            (shiftedModeLaw d N β a) := by
        intro idx _
        have hmp :
            MeasurePreserving (fun x : ModeIdx d d N → ℝ ↦ x idx) (shiftedModeLaw d N β a)
              (gaussianReal (shiftedModeMean d N a idx) (modeVariance d N β idx.2)) := by
          rw [shiftedModeLaw_def]
          exact measurePreserving_eval _ idx
        have hcomp :
            (fun x : ModeIdx d d N → ℝ ↦ Real.exp (1 * X idx x)) =
              (fun t : ℝ ↦
                Real.exp ((-2 * β * eigVal idx.2.1 * shiftedModeMean d N a idx) * t)) ∘
              (fun x : ModeIdx d d N → ℝ ↦ x idx) := by
          funext x
          dsimp [X]
          ring_nf
        rw [hcomp]
        have hint_g :
            Integrable
              (fun t : ℝ ↦
                Real.exp ((-2 * β * eigVal idx.2.1 * shiftedModeMean d N a idx) * t))
              ((shiftedModeLaw d N β a).map (fun x : ModeIdx d d N → ℝ ↦ x idx)) := by
          rw [hmp.map_eq]
          exact integrable_exp_mul_gaussianReal _
        exact (integrable_map_measure hint_g.aestronglyMeasurable
          (measurable_pi_apply idx).aemeasurable).mp hint_g
      have hsum_int := hindep_X.integrable_exp_mul_sum hmeas_X hint_X
      have hexp_split :
          (fun x : ModeIdx d d N → ℝ ↦ Real.exp (-tiltLogLikelihood d N β a x)) =
            fun x ↦
              Real.exp (∑ idx : ModeIdx d d N,
                β * eigVal idx.2.1 * shiftedModeMean d N a idx ^ 2) *
              Real.exp (1 * (∑ idx : ModeIdx d d N, X idx) x) := by
        funext x
        rw [← Real.exp_add]
        congr 1
        rw [tiltLogLikelihood_def, ← Finset.sum_neg_distrib, one_mul, Finset.sum_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp [X]
        ring
      rw [hexp_split]
      exact hsum_int.const_mul _
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (selfRepellingWeight_pos d d N γ _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (selfRepellingWeight_le_one hγ _)
  have hint_z : (∫ x, Real.exp (Y x) ∂(shiftedModeLaw d N β a)) = partitionFunction d d N β γ := by
    rw [hexp_eq, ← partitionFunction_eq_shifted_integral d N hβ γ a]
  have hjensen := integral_le_log_integral_exp hY_int hexp_int
  rw [hint_z] at hjensen
  have hint_Y :
      (∫ x, Y x ∂(shiftedModeLaw d N β a)) =
        -(driftCollisionEnergy d N β γ a + driftTiltEntropy d N β a) := by
    dsimp [Y]
    rw [integral_sub (hlocal_int.const_mul (-γ)) (integrable_tiltLogLikelihood d N β a),
      integral_const_mul, driftCollisionEnergy_def, shiftedDgffMeasure_def,
      integral_map (measurable_modeCoordsToField d d N).aemeasurable
        integrable_integral_localTime_sq.aestronglyMeasurable,
      driftTiltEntropy_def]
    ring
  rwa [hint_Y] at hjensen

end TiltedMeasure

/-! ### 2. Bound on $I_2$ (`Proposition \ref{prop-bnd-I}(iii)`) -/

section TiltEntropyBound

/-- Exact formula for `driftTiltEntropy` (`\eqref{i2-fin}`):
`I_2 = d β a^2 ∑_{j ∈ S_N^1 \ {0}} α_j^2 λ_{j e_0}`. -/
theorem driftTiltEntropy_eq {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (β a : ℝ) :
    driftTiltEntropy d N β a =
      (d : ℝ) * β * a ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          driftCoeff1D d N j ^ 2 * eigVal (axisMode d N ⟨0, hd⟩ j) := by
  rw [driftTiltEntropy_def]
  simp_rw [tiltLogLikelihood_def]
  have hsum :
      (∫ x : ModeIdx d d N → ℝ,
        ∑ idx : ModeIdx d d N,
          β * eigVal idx.2.1 *
            (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2)
        ∂(shiftedModeLaw d N β a)) =
      ∑ idx : ModeIdx d d N,
        ∫ x : ModeIdx d d N → ℝ,
          β * eigVal idx.2.1 *
            (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2)
          ∂(shiftedModeLaw d N β a) := by
    refine Finset.induction_on Finset.univ (by simp) fun idx s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    have hterm :
        Integrable (fun x : ModeIdx d d N → ℝ ↦
          β * eigVal idx.2.1 *
            (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2))
          (shiftedModeLaw d N β a) :=
      (((integrable_eval_shiftedModeLaw d N β a idx).const_mul _).sub
        (integrable_const _)).const_mul _
    have hints :
        Integrable (fun x : ModeIdx d d N → ℝ ↦
          ∑ idx' ∈ s,
            β * eigVal idx'.2.1 *
              (2 * shiftedModeMean d N a idx' * x idx' - shiftedModeMean d N a idx' ^ 2))
          (shiftedModeLaw d N β a) :=
      Finset.induction_on s (integrable_zero _ _ _) fun idx' t hi' iht ↦ by
        simp only [Finset.sum_insert hi']
        exact ((((integrable_eval_shiftedModeLaw d N β a idx').const_mul _).sub
          (integrable_const _)).const_mul _).add iht
    rw [integral_add hterm hints, ih]
  rw [hsum]
  have hterm_eq : ∀ idx : ModeIdx d d N,
      (∫ x : ModeIdx d d N → ℝ,
        β * eigVal idx.2.1 *
          (2 * shiftedModeMean d N a idx * x idx - shiftedModeMean d N a idx ^ 2)
        ∂(shiftedModeLaw d N β a)) =
      β * eigVal idx.2.1 * shiftedModeMean d N a idx ^ 2 := fun idx ↦ by
    rw [integral_const_mul,
      integral_sub ((integrable_eval_shiftedModeLaw d N β a idx).const_mul _) (integrable_const _),
      integral_const_mul, integral_eval_shiftedModeLaw]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  simp_rw [hterm_eq]
  rw [Fintype.sum_prod_type (f := fun idx : ModeIdx d d N ↦
    β * eigVal idx.2.1 * shiftedModeMean d N a idx ^ 2)]
  have hcoord : ∀ i : Fin d,
      (∑ k : NonzeroMode d N, β * eigVal k.1 * shiftedModeMean d N a (i, k) ^ 2) =
      β * a ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          driftCoeff1D d N j ^ 2 * eigVal (axisMode d N ⟨0, hd⟩ j) := by
    intro i
    have hsplit :
        (∑ k : NonzeroMode d N, β * eigVal k.1 * shiftedModeMean d N a (i, k) ^ 2) =
        ∑ k ∈ Finset.univ.filter
            (fun k : NonzeroMode d N ↦ k.1 = axisMode d N i (k.1.coord i)),
          β * eigVal k.1 * shiftedModeMean d N a (i, k) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : NonzeroMode d N ↦ k.1 = axisMode d N i (k.1.coord i))]
      have hzero :
          (∑ k ∈ Finset.univ.filter
              (fun k : NonzeroMode d N ↦ ¬ k.1 = axisMode d N i (k.1.coord i)),
            β * eigVal k.1 * shiftedModeMean d N a (i, k) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : k.1 ≠ axisMode d N i (k.1.coord i) := (Finset.mem_filter.mp hk).2
        simp only [shiftedModeMean_def, driftModeShift_apply, ite_eq_right hne, mul_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [hzero, add_zero]
    rw [hsplit]
    have hbij :
        (∑ k ∈ Finset.univ.filter
            (fun k : NonzeroMode d N ↦ k.1 = axisMode d N i (k.1.coord i)),
          β * eigVal k.1 * shiftedModeMean d N a (i, k) ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          β * a ^ 2 * (driftCoeff1D d N j ^ 2 * eigVal (axisMode d N ⟨0, hd⟩ j)) := by
      refine Finset.sum_bij (fun k _ ↦ k.1.coord i) ?_ ?_ ?_ ?_
      · intro k hk
        have hk_ax := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj0 ↦ k.2 ?_⟩
        rw [hk_ax]
        ext r
        by_cases hri : r = i
        · subst hri; simp only [axisMode_def, Function.update_self]; exact hj0
        · simp only [axisMode_def, Function.update_of_ne hri]
          rfl
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        ext r
        have hval : k₁.1 = k₂.1 := by rw [h1, h2, heq]
        exact congrFun (congrArg Subtype.val hval) r
      · intro j hj
        have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
        refine ⟨⟨axisMode d N i j, axisMode_ne_zero i hj0⟩, ?_, axisMode_coord_self d N i j⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [axisMode_coord_self]
      · intro k hk
        have hk_ax := (Finset.mem_filter.mp hk).2
        have hmean :
            shiftedModeMean d N a (i, k) = a * driftCoeff1D d N (k.1.coord i) := by
          simp only [shiftedModeMean_def, driftModeShift_apply, ite_eq_left hk_ax]
        have heig : eigVal k.1 = eigVal (axisMode d N ⟨0, hd⟩ (k.1.coord i)) := by
          conv_lhs => rw [hk_ax]
          rw [eigVal_axisMode, eigVal_axisMode]
        rw [hmean, heig]
        ring
    rw [hbij, ← Finset.mul_sum]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Upper bound on $I_2$ (`Proposition \ref{prop-bnd-I}(iii)`):
`I_2 ≤ (d π^2 3^d) β a^2 N^d` for `d ≥ 2` and `0 ≤ β`. -/
theorem driftTiltEntropy_le {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    driftTiltEntropy d N β a ≤
      ((d : ℝ) * Real.pi ^ 2 * (3 : ℝ) ^ d) * β * a ^ 2 * (N : ℝ) ^ d := by
  rw [driftTiltEntropy_eq (by omega : 1 ≤ d) N β a]
  have hcoef := sum_driftCoeff1D_sq_mul_eigVal_le (d := d) N ⟨0, by omega⟩
  calc
    (d : ℝ) * β * a ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          driftCoeff1D d N j ^ 2 * eigVal (axisMode d N ⟨0, by omega⟩ j)
      ≤ (d : ℝ) * β * a ^ 2 * (Real.pi ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = ((d : ℝ) * Real.pi ^ 2 * (3 : ℝ) ^ d) * β * a ^ 2 * (N : ℝ) ^ d := by ring

end TiltEntropyBound

end Papers.arxiv_2112_13007
