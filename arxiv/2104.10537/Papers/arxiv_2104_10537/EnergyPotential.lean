module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Papers.arxiv_2104_10537.GeneralizedCharacteristicRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Papers.arxiv_2104_10537.EntropyCondition

/-!
# Kinetic Energy Potential, Stieltjes Decomposition, and $dE = \frac{1}{2} u^2 \, dm$

This module defines the generalized kinetic energy potential $E(x, t)$ (`\eqref{e3.2}`), proves
spatial trapping of generalized characteristic curves, joint Borel measurability on
$\mathbb{R} \times (0, \infty)$, the mass-variation Lipschitz bound, universal one-sided spatial
limits, the Rankine--Hugoniot energy jump identity, and the Stieltjes monotone variation
decomposition (`arXiv:2104.10537v1`, Definition `` and part of Lemma
`` part (ii)) under standard Lean axioms.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Definition ``, `\eqref{e3.2}` (lines 919--925): `energyPotential`.
  - Lemma `` part (ii) (lines 928--1014):
    `abs_energyPotential_sub_le_mul_massPotential_sub`,
    `rightLim_energyPotential_sub_leftLim`, `energyPosStieltjes`, `energyNegStieltjes`,
    `energyPosMeasure`, `energyNegMeasure`, `energyPosMeasure_add_energyNegMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Generalized Kinetic Energy Potential `energyPotential` and Integrability -/

/-- Generalized kinetic energy potential $E(x, t)$ (`\eqref{e3.2}`), clamped on `(-∞, 0]` to
`-(1/2) ∫ ξ in 0..(tauMin ρ_b u_b 0 t), ρ_b ξ * u_b ξ ^ 2 * velocity (bdryCharCurve ξ t) t`. -/
noncomputable def energyPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
    (1 / 2) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t
  else
    -(1 / 2) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t,
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t

/-- Unfolding equation for `energyPotential`. -/
theorem energyPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    energyPotential ρ₀ u₀ ρ_b u_b x t =
      if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
        (1 / 2) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t
      else
        -(1 / 2) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by rfl

section EnergyPotentialBranches

theorem energyPotential_of_pos_of_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 < x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    energyPotential ρ₀ u₀ ρ_b u_b x t =
      (1 / 2) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t := by
  rw [energyPotential_def, ite_eq_left ⟨hx, hle⟩]

theorem energyPotential_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    energyPotential ρ₀ u₀ ρ_b u_b x t =
      -(1 / 2) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by
  rw [energyPotential_def, ite_eq_right (fun h ↦ (not_le_of_gt hlt) h.2), max_eq_right hx]

@[simp, grind =]
theorem energyPotential_of_nonpos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    energyPotential ρ₀ u₀ ρ_b u_b x t =
      -(1 / 2) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b 0 t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by
  rw [energyPotential_def, ite_eq_right (fun h ↦ (not_lt_of_ge hx) h.1), max_eq_left hx]

@[grind =]
theorem energyPotential_zero (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    energyPotential ρ₀ u₀ ρ_b u_b 0 t =
      -(1 / 2) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b 0 t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t :=
  energyPotential_of_nonpos le_rfl t

end EnergyPotentialBranches

section EnergyIntegrability

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
/-- Exact boundary evaluation `E(0, t)` for `t ≥ 0`. -/
theorem energyPotential_zero_eq {t : ℝ} (ht : 0 ≤ t) :
    energyPotential ρ₀ u₀ ρ_b u_b 0 t =
      -(1 / 2) * ∫ ξ in (0 : ℝ)..t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by
  rw [energyPotential_zero,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]

private lemma measurable_velocity_initCharCurve {t : ℝ} (ht : 0 < t) :
    Measurable fun η ↦ velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t := by
  have hm := (measurable_ite_velocity_comp_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  convert hm using 1
  ext η
  simp [Function.comp_apply, ht]

private lemma measurable_ite_velocity_bdryCharCurve {t : ℝ} (ht : 0 < t) :
    Measurable fun ξ ↦
      if 0 ≤ ξ then velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0 := by
  have hm_b := measurable_ite_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm_u := (measurable_ite_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    (hm_b.prodMk (measurable_const (a := t)))
  have heq : (fun ξ ↦
      if 0 ≤ ξ then velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0) =
      fun ξ ↦ if 0 ≤ ξ then
        ((fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ 0 < q.2 then velocity ρ₀ u₀ ρ_b u_b q.1 q.2 else 0) ∘
          fun a ↦ (if 0 ≤ a then bdryCharCurve ρ₀ u₀ ρ_b u_b a t else 0, t)) ξ
      else 0 := by
    ext ξ
    by_cases hξ : 0 ≤ ξ
    · have hnn : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := bdryCharCurve_nonneg ξ t
      simp [hξ, ht, hnn]
    · simp [hξ]
  rw [heq]
  exact Measurable.ite measurableSet_Ici hm_u measurable_const

private lemma abs_velocity_initCharCurve_le {t : ℝ} (ht : 0 < t) (η : ℝ) :
    |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t| ≤ velocitySupBound u₀ u_b := by
  obtain ⟨hV1, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b := zero_lt_one.trans_le hV1
  have hb := abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hV_pos.le hV_pos hu₀_le hub_le
    (initCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) η t) ht
  rwa [max_self] at hb

private lemma abs_velocity_bdryCharCurve_le {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| ≤ velocitySupBound u₀ u_b := by
  obtain ⟨hV1, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b := zero_lt_one.trans_le hV1
  have hb := abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hV_pos.le hV_pos hu₀_le hub_le
    (bdryCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t) ht
  rwa [max_self] at hb

private lemma intervalIntegrable_initEnergyIntegrand_of_nonneg {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun η ↦
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
      volume a b := by
  have hm : Measurable fun η ↦
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t :=
    (hρ₀_meas.mul hu₀_meas).mul (measurable_velocity_initCharCurve hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht)
  have hint := (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd ha hb).norm.const_mul
    (velocitySupBound u₀ u_b)
  refine hint.mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards with η
  rw [Real.norm_eq_abs, abs_mul, Pi.mul_apply, Real.norm_eq_abs, mul_comm (ρ₀ η) (u₀ η)]
  calc
    |u₀ η * ρ₀ η| * |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t|
      ≤ |u₀ η * ρ₀ η| * velocitySupBound u₀ u_b :=
        mul_le_mul_of_nonneg_left (abs_velocity_initCharCurve_le hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht η) (abs_nonneg _)
    _ = velocitySupBound u₀ u_b * |u₀ η * ρ₀ η| := mul_comm _ _

/-- Interval integrability of the initial kinetic-energy integrand on `0..R` for `t > 0`,
`R ≥ 0`. -/
theorem intervalIntegrable_initEnergyIntegrand {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    IntervalIntegrable (fun η ↦
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
      volume 0 R :=
  intervalIntegrable_initEnergyIntegrand_of_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl hR

private lemma intervalIntegrable_bdryEnergyIntegrand_of_nonneg {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      volume a b := by
  have hm : Measurable fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 *
        if 0 ≤ ξ then velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0 :=
    (hρb_meas.mul (hub_meas.pow_const 2)).mul (measurable_ite_velocity_bdryCharCurve hρ₀_meas
      hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht)
  have haes : AEStronglyMeasurable (fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      (volume.restrict (Set.uIoc a b)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    have hξ0 : 0 ≤ ξ := (le_min ha hb).trans (Set.uIoc_subset_uIcc hξ).1
    simp [hξ0]
  have hint := (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ha
    hb).norm.const_mul (velocitySupBound u₀ u_b)
  refine hint.mono_fun' haes ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc
    |ρ_b ξ * u_b ξ ^ 2| * |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t|
      ≤ |ρ_b ξ * u_b ξ ^ 2| * velocitySupBound u₀ u_b :=
        mul_le_mul_of_nonneg_left (abs_velocity_bdryCharCurve_le hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ξ) (abs_nonneg _)
    _ = velocitySupBound u₀ u_b * |ρ_b ξ * u_b ξ ^ 2| := mul_comm _ _

/-- Interval integrability of the boundary kinetic-energy integrand on `0..R` for `t > 0`,
`R ≥ 0`. -/
theorem intervalIntegrable_bdryEnergyIntegrand {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    IntervalIntegrable (fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      volume 0 R :=
  intervalIntegrable_bdryEnergyIntegrand_of_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl hR

end EnergyIntegrability

/-! ### 2. Spatial Trapping of Generalized Characteristic Curves (`t > 0`) -/

section SpatialTrapping

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

private lemma initCharCurve_le_of_init_le_lt_yMax {t z₂ η : ℝ} (ht : 0 < t) (hz₂ : 0 < z₂)
    (hF₂ : initPotential ρ₀ u₀ z₂ t ≤ bdryPotential ρ_b u_b z₂ t) (hη : η < yMax ρ₀ u₀ z₂ t) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t ≤ z₂ := by
  rw [initCharCurve_of_pos η ht, initCharRight_def]
  refine le_of_forall_gt_imp_ge_of_dense fun w hw ↦ ?_
  have hw_pos : 0 < w := hz₂.trans hw
  have hFG : initPotential ρ₀ u₀ w t ≤ bdryPotential ρ_b u_b w t :=
    ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hw.le).trans
      hF₂).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd t hz₂.le hw_pos.le hw.le)
  have hy : η < yMin ρ₀ u₀ w t :=
    hη.trans_le (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hw t)
  exact csInf_le (bddBelow_initUpperSet η t) (mem_initUpperSet_iff.mpr ⟨hw_pos, hFG, hy⟩)

/-- Spatial trapping of `initCharCurve` in `[z₁, z₂]` when `F(z₁, t) < G(z₁, t)` and
`F(z₂, t) ≤ G(z₂, t)`. -/
theorem initCharCurve_mem_Icc_of_init_lt {t z₁ z₂ η : ℝ} (ht : 0 < t) (hz₁ : 0 < z₁)
    (hz : z₁ ≤ z₂) (_hF₁ : initPotential ρ₀ u₀ z₁ t < bdryPotential ρ_b u_b z₁ t)
    (hF₂ : initPotential ρ₀ u₀ z₂ t ≤ bdryPotential ρ_b u_b z₂ t)
    (hη : η ∈ Set.Ioo (yMin ρ₀ u₀ z₁ t) (yMax ρ₀ u₀ z₂ t)) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t ∈ Set.Icc z₁ z₂ := by
  refine ⟨?_, initCharCurve_le_of_init_le_lt_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (hz₁.trans_le hz) hF₂ hη.2⟩
  rw [initCharCurve_of_pos η ht, initCharRight_def]
  refine le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht.le) fun w hw ↦ ?_
  rw [mem_initUpperSet_iff] at hw
  by_contra! hw_lt
  have hy_le := monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hw_lt.le
  linarith [hη.1, hw.2.2]

/-- Spatial trapping of `initCharCurve` in `[z₁, z₂]` when `G(z₁, t) ≤ F(z₁, t)` and
`F(z₂, t) ≤ G(z₂, t)`. -/
theorem initCharCurve_mem_Icc_of_bdry_le_init_le {t z₁ z₂ η : ℝ} (ht : 0 < t) (hz₁ : 0 < z₁)
    (hz : z₁ ≤ z₂) (hG₁ : bdryPotential ρ_b u_b z₁ t ≤ initPotential ρ₀ u₀ z₁ t)
    (hF₂ : initPotential ρ₀ u₀ z₂ t ≤ bdryPotential ρ_b u_b z₂ t)
    (hη : η ∈ Set.Ioo 0 (yMax ρ₀ u₀ z₂ t)) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t ∈ Set.Icc z₁ z₂ := by
  refine ⟨?_, initCharCurve_le_of_init_le_lt_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (hz₁.trans_le hz) hF₂ hη.2⟩
  rw [initCharCurve_of_pos η ht, initCharRight_def]
  refine le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht.le) fun w hw ↦ ?_
  rw [mem_initUpperSet_iff] at hw
  by_contra! hw_lt
  have hF_mono := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hw_lt.le
  have hG_mono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    hw.1.le hz₁.le hw_lt.le
  have hw_eq : initPotential ρ₀ u₀ w t = bdryPotential ρ_b u_b w t := by linarith [hw.2.1]
  have hz₁_eq : initPotential ρ₀ u₀ z₁ t = bdryPotential ρ_b u_b z₁ t := by linarith [hw.2.1]
  have hw_set : w ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
    mem_equalPotentialSet_iff.mpr ⟨hw.1.le, hw_eq⟩
  have hz₁_set : z₁ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
    mem_equalPotentialSet_iff.mpr ⟨hz₁.le, hz₁_eq⟩
  have hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨w, hw_set⟩
  have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
  have hw_mem : w ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
    hIcc ▸ hw_set
  have hz₁_mem : z₁ ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
    hIcc ▸ hz₁_set
  have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
    (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
      ⟨hne, hw_mem.1.trans_lt (hw_lt.trans_le hz₁_mem.2)⟩
  have hy0 := (yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint w
    ⟨hw_mem.1, hw_lt.trans_le hz₁_mem.2⟩).1
  linarith [hη.1, hw.2.2]

/-- Exact characterization `X(η, t) = x` on `Ioo (yMin x t) (yMax x t)` when `x > 0`, `t > 0`, and
`F(x, t) ≤ G(x, t)`. -/
theorem initCharCurve_eq_of_init_le_mem_Ioo {x t η : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t)
    (hη : η ∈ Set.Ioo (yMin ρ₀ u₀ x t) (yMax ρ₀ u₀ x t)) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t = x := by
  have hmem : initCharCurve ρ₀ u₀ ρ_b u_b η t ∈ Set.Icc x x := by
    rcases hle.eq_or_lt with heq | hlt
    · have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
      exact initCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx le_rfl heq.symm.le hle
        ⟨hy0.trans_lt hη.1, hη.2⟩
    · exact initCharCurve_mem_Icc_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx le_rfl hlt hle hη
  exact le_antisymm hmem.2 hmem.1

/-- Exact characterization `X(η, t) = x` on `Ioo 0 (yMax x t)` when `x > 0`, `t > 0`, and
`F(x, t) = G(x, t)`. -/
theorem initCharCurve_eq_of_eq_mem_Ioo {x t η : ℝ} (hx : 0 < x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hη : η ∈ Set.Ioo 0 (yMax ρ₀ u₀ x t)) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t = x := by
  have hmem := initCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx le_rfl heq.symm.le heq.le hη
  exact le_antisymm hmem.2 hmem.1

private lemma z₁_le_bdryCharCurve_of_bdry_le_lt_tauMax {t z₁ ξ : ℝ} (ht : 0 < t) (hz₁ : 0 ≤ z₁)
    (hG₁ : bdryPotential ρ_b u_b z₁ t ≤ initPotential ρ₀ u₀ z₁ t)
    (hξ_lt_t : ξ < t) (hξ : ξ < tauMax ρ_b u_b z₁ t) :
    z₁ ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
  rw [bdryCharCurve_of_lt hξ_lt_t]
  rcases hz₁.eq_or_lt with rfl | hz₁_pos
  · exact bdryCharLeft_nonneg ξ t
  · rw [bdryCharLeft_def]
    refine le_of_forall_lt_imp_le_of_dense fun w hw ↦ ?_
    by_cases hw0 : 0 ≤ w
    · have hGF : bdryPotential ρ_b u_b w t ≤ initPotential ρ₀ u₀ w t :=
        ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
          hw0 hz₁ hw.le).trans hG₁).trans
          (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hw.le)
      have hτ : ξ < tauMin ρ_b u_b w t :=
        hξ.trans_le (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd hw0 hw t)
      exact le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht.le)
        (mem_bdryLowerSet_iff.mpr ⟨hw0, hGF, hτ⟩)
    · rw [← bdryCharLeft_def]
      exact (not_le.mp hw0).le.trans (bdryCharLeft_nonneg ξ t)

/-- Spatial trapping of `bdryCharCurve` in `[z₁, z₂]` when `G(z₁, t) ≤ F(z₁, t)` and
`G(z₂, t) < F(z₂, t)`. -/
theorem bdryCharCurve_mem_Icc_of_bdry_lt {t z₁ z₂ ξ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (ht : 0 < t) (hG₁ : bdryPotential ρ_b u_b z₁ t ≤ initPotential ρ₀ u₀ z₁ t)
    (_hG₂ : bdryPotential ρ_b u_b z₂ t < initPotential ρ₀ u₀ z₂ t)
    (hξ : ξ ∈ Set.Ioo (tauMin ρ_b u_b z₂ t) (tauMax ρ_b u_b z₁ t)) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ∈ Set.Icc z₁ z₂ := by
  have hξ_lt_t : ξ < t :=
    hξ.2.trans_le (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz₁ ht.le)
  refine ⟨z₁_le_bdryCharCurve_of_bdry_le_lt_tauMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz₁ hG₁ hξ_lt_t hξ.2, ?_⟩
  rw [bdryCharCurve_of_lt hξ_lt_t, bdryCharLeft_def]
  rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact hz₁.trans hz
  · refine csSup_le hne fun w hw ↦ ?_
    rw [mem_bdryLowerSet_iff] at hw
    by_contra! hw_gt
    have hτ_le := antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      (hz₁.trans hz) hw.1 hw_gt.le
    linarith [hξ.1, hw.2.2]

/-- Spatial trapping of `bdryCharCurve` in `[z₁, z₂]` when `G(z₁, t) ≤ F(z₁, t)` and
`F(z₂, t) ≤ G(z₂, t)`. -/
theorem bdryCharCurve_mem_Icc_of_bdry_le_init_le {t z₁ z₂ ξ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (ht : 0 < t) (hG₁ : bdryPotential ρ_b u_b z₁ t ≤ initPotential ρ₀ u₀ z₁ t)
    (hF₂ : initPotential ρ₀ u₀ z₂ t ≤ bdryPotential ρ_b u_b z₂ t)
    (hξ : ξ ∈ Set.Ioo 0 (tauMax ρ_b u_b z₁ t)) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ∈ Set.Icc z₁ z₂ := by
  have hξ_lt_t : ξ < t :=
    hξ.2.trans_le (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz₁ ht.le)
  refine ⟨z₁_le_bdryCharCurve_of_bdry_le_lt_tauMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz₁ hG₁ hξ_lt_t hξ.2, ?_⟩
  rw [bdryCharCurve_of_lt hξ_lt_t, bdryCharLeft_def]
  rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact hz₁.trans hz
  · refine csSup_le hne fun w hw ↦ ?_
    rw [mem_bdryLowerSet_iff] at hw
    by_contra! hw_gt
    have hz₂ : 0 ≤ z₂ := hz₁.trans hz
    have hF_mono := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
      hw_gt.le
    have hG_mono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd t hz₂ hw.1 hw_gt.le
    have hz₂_eq : initPotential ρ₀ u₀ z₂ t = bdryPotential ρ_b u_b z₂ t := by linarith [hw.2.1]
    have hw_eq : initPotential ρ₀ u₀ w t = bdryPotential ρ_b u_b w t := by linarith [hw.2.1]
    have hz₂_set : z₂ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
      mem_equalPotentialSet_iff.mpr ⟨hz₂, hz₂_eq⟩
    have hw_set : w ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
      mem_equalPotentialSet_iff.mpr ⟨hw.1, hw_eq⟩
    have hne_eq : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨z₂, hz₂_set⟩
    have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne_eq
    have hz₂_mem : z₂ ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
      hIcc ▸ hz₂_set
    have hw_mem : w ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
      hIcc ▸ hw_set
    have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
      (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
        ⟨hne_eq, hz₂_mem.1.trans_lt (hw_gt.trans_le hw_mem.2)⟩
    have hτ0 := (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint w
      ⟨hz₂_mem.1.trans_lt hw_gt, hw_mem.2⟩).1
    linarith [hξ.1, hw.2.2]

/-- Exact characterization `Y(ξ, t) = x` on `Ioo (tauMin x t) (tauMax x t)` when `x > 0`,
`t > 0`, and `G(x, t) ≤ F(x, t)`. -/
theorem bdryCharCurve_eq_of_bdry_le_mem_Ioo {x t ξ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t)
    (hξ : ξ ∈ Set.Ioo (tauMin ρ_b u_b x t) (tauMax ρ_b u_b x t)) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t = x := by
  have hmem : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ∈ Set.Icc x x := by
    rcases hle.eq_or_lt with heq | hlt
    · have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
      exact bdryCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le le_rfl ht hle heq.symm.le
        ⟨hτ0.trans_lt hξ.1, hξ.2⟩
    · exact bdryCharCurve_mem_Icc_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le le_rfl ht hle hlt hξ
  exact le_antisymm hmem.2 hmem.1

/-- Exact characterization `Y(ξ, t) = x` on `Ioo 0 (tauMax x t)` when `x > 0`, `t > 0`, and
`F(x, t) = G(x, t)`. -/
theorem bdryCharCurve_eq_of_eq_mem_Ioo {x t ξ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hξ : ξ ∈ Set.Ioo 0 (tauMax ρ_b u_b x t)) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t = x := by
  have hmem := bdryCharCurve_mem_Icc_of_bdry_le_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le le_rfl ht heq.symm.le heq.le hξ
  exact le_antisymm hmem.2 hmem.1

end SpatialTrapping

/-! ### 3. Joint Borel Measurability of `energyPotential` on `ℝ × (0, ∞)` -/

private lemma measurable_intervalIntegral_prod_Ioc
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : Measurable f)
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ p : ℝ × ℝ, 0 ≤ b p) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then ∫ η in (0 : ℝ)..b p, f (η, p) else 0) := by
  let FN : ℕ → ℝ × ℝ → ℝ := fun N p ↦
    ∫ η in Set.Ioc (0 : ℝ) (N : ℝ), (if η ≤ b p ∧ 0 < p.2 then f (η, p) else 0)
  have hFN : ∀ N : ℕ, Measurable (FN N) := fun N ↦
    (Measurable.ite ((measurableSet_le measurable_fst (hb.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)))
      hf measurable_const).stronglyMeasurable.integral_prod_left'.measurable
  refine measurable_of_tendsto_metrizable hFN (tendsto_pi_nhds.mpr fun p ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈b p⌉₊) fun N hN ↦ ?_
  have hbN : b p ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  by_cases ht : 0 < p.2
  · dsimp only [FN]
    rw [ite_eq_left ht, intervalIntegral.integral_of_le (hb0 p)]
    have hind : ∀ η ∈ Set.Ioc (0 : ℝ) (N : ℝ),
        (if η ≤ b p ∧ 0 < p.2 then f (η, p) else 0) =
          (Set.Ioc 0 (b p)).indicator (fun η ↦ f (η, p)) η := fun η hη ↦ by
      by_cases hηb : η ≤ b p <;> simp [ht, hη.1, hηb]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc le_rfl hbN)]
  · simp [FN, ht]

section EnergyMeasurability

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Joint Borel measurability of `energyPotential` extended by `0` on `t ≤ 0`. -/
theorem measurable_energyPotential_prod_Ioi :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2 else 0) := by
  have hm_ym : Measurable fun p : ℝ × ℝ ↦ yMin ρ₀ u₀ p.1 p.2 :=
    (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable
  have hm_τm : Measurable fun p : ℝ × ℝ ↦ tauMin ρ_b u_b (max 0 p.1) (max 0 p.2) :=
    measurable_tauMin_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_F : Measurable fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2 :=
    (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable
  have hm_G : Measurable fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) :=
    measurable_bdryPotential_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  let fInit : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    ρ₀ q.1 * u₀ q.1 *
      (if 0 < q.2.2 then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b q.1 q.2.2) q.2.2
       else 0)
  have hfInit_meas : Measurable fInit :=
    ((hρ₀_meas.mul hu₀_meas).comp measurable_fst).mul
      ((measurable_ite_velocity_comp_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hA_meas := measurable_intervalIntegral_prod_Ioc hfInit_meas
    (b := fun p : ℝ × ℝ ↦ yMin ρ₀ u₀ p.1 p.2) hm_ym fun (p : ℝ × ℝ) ↦
    yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
  let vBdry : ℝ × ℝ → ℝ := fun r ↦
    if 0 < r.2 then
      velocity ρ₀ u₀ ρ_b u_b
        (if 0 ≤ r.1 then bdryCharCurve ρ₀ u₀ ρ_b u_b r.1 r.2 else 0) r.2
    else 0
  have hvBdry_meas : Measurable vBdry := by
    have hm := (measurable_ite_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      ((measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).prodMk measurable_snd)
    convert hm using 1
    ext r
    by_cases h2 : 0 < r.2
    · by_cases h1 : 0 ≤ r.1
      · simp [vBdry, h1, h2, bdryCharCurve_nonneg r.1 r.2]
      · simp [vBdry, h1, h2]
    · simp [vBdry, h2]
  let fBdry : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ ρ_b q.1 * u_b q.1 ^ 2 * vBdry (q.1, q.2.2)
  have hfBdry_meas : Measurable fBdry :=
    ((hρb_meas.mul (hub_meas.pow_const 2)).comp measurable_fst).mul
      (hvBdry_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hB_meas := measurable_intervalIntegral_prod_Ioc hfBdry_meas
    (b := fun p : ℝ × ℝ ↦ tauMin ρ_b u_b (max 0 p.1) (max 0 p.2)) hm_τm fun (p : ℝ × ℝ) ↦
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (le_max_left 0 p.1) (max 0 p.2)
  have hs : MeasurableSet {p : ℝ × ℝ |
      0 < p.2 ∧ 0 < p.1 ∧
        initPotential ρ₀ u₀ p.1 p.2 ≤ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le hm_F hm_G))
  have hm_comb : Measurable (fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ 0 < p.1 ∧
          initPotential ρ₀ u₀ p.1 p.2 ≤ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) then
        (1 / 2 : ℝ) * (if 0 < p.2 then ∫ η in (0 : ℝ)..yMin ρ₀ u₀ p.1 p.2, fInit (η, p) else 0)
      else
        -(1 / 2 : ℝ) * (if 0 < p.2 then
          ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 p.1) (max 0 p.2), fBdry (ξ, p) else 0)) :=
    Measurable.ite hs (measurable_const.mul hA_meas) (measurable_const.mul hB_meas)
  convert hm_comb using 1
  ext p
  by_cases ht : 0 < p.2
  · by_cases hcond : 0 < p.1 ∧ initPotential ρ₀ u₀ p.1 p.2 ≤ bdryPotential ρ_b u_b p.1 p.2
    · have hcond' : 0 < p.2 ∧ 0 < p.1 ∧
          initPotential ρ₀ u₀ p.1 p.2 ≤ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) :=
        ⟨ht, hcond.1, by simpa [max_eq_right hcond.1.le, max_eq_right ht.le] using hcond.2⟩
      rw [ite_eq_left ht, energyPotential_of_pos_of_le hcond.1 hcond.2, ite_eq_left hcond',
        ite_eq_left ht]
      congr 1
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      simp [fInit, ht]
    · have hnot : ¬ (0 < p.2 ∧ 0 < p.1 ∧
          initPotential ρ₀ u₀ p.1 p.2 ≤ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2)) :=
        fun h ↦ hcond ⟨h.2.1, by simpa [max_eq_right h.2.1.le, max_eq_right ht.le] using h.2.2⟩
      rw [ite_eq_left ht, energyPotential_def, ite_eq_right hcond, ite_eq_right hnot,
        ite_eq_left ht, max_eq_right ht.le]
      congr 1
      have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        (le_max_left 0 p.1) p.2
      rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
      simp [fBdry, vBdry, ht, hξ.1.le]
  · simp [ht]

/-- Joint Borel measurability of `energyPotential` on `ℝ × (0, ∞)`. -/
theorem measurable_energyPotential_univ_prod_Ioi :
    Measurable (fun p : ↥((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
      energyPotential ρ₀ u₀ ρ_b u_b p.1.1 p.1.2) := by
  have hm := (measurable_energyPotential_prod_Ioi hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)))
  convert hm using 1
  ext p
  have hp2 : 0 < (p : ℝ × ℝ).2 := p.2.2
  simp [Function.comp_apply, hp2]

end EnergyMeasurability

/-! ### 4. Mass-Variation Bound, One-Sided Limits, Energy Jump, and Stieltjes Decomposition -/

section EnergyVariationAndLimits

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Mass-variation Lipschitz bound for `energyPotential` at any `t > 0`:
`|E(x₂, t) - E(x₁, t)| ≤ (V² / 2) * (m(x₂, t) - m(x₁, t))` for `x₁ ≤ x₂`. -/
theorem abs_energyPotential_sub_le_mul_massPotential_sub {t x₁ x₂ : ℝ} (ht : 0 < t)
    (hx : x₁ ≤ x₂) :
    |energyPotential ρ₀ u₀ ρ_b u_b x₂ t - energyPotential ρ₀ u₀ ρ_b u_b x₁ t| ≤
      (velocitySupBound u₀ u_b ^ 2 / 2) *
        (massPotential ρ₀ u₀ ρ_b u_b x₂ t - massPotential ρ₀ u₀ ρ_b u_b x₁ t) := by
  set V := velocitySupBound u₀ u_b
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hinit_branch : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(1 / 2 : ℝ) * ∫ η in a..b,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t| ≤
        (V ^ 2 / 2) * ∫ η in a..b, ρ₀ η := fun a b ha hab ↦ by
    have hb : 0 ≤ b := ha.trans hab
    have hint_ρ := intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd ha hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    have hnorm : ‖∫ η in Set.Ioc a b,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t‖ ≤
        ∫ η in Set.Ioc a b, V ^ 2 * ρ₀ η := by
      refine MeasureTheory.norm_integral_le_of_norm_le ((hint_ρ.1).const_mul (V ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have hη0 : 0 ≤ η := ha.trans hη.1.le
      have hρ_pos := hρ₀_pos η hη0
      have hvel := abs_velocity_initCharCurve_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht η
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ_pos]
      calc
        ρ₀ η * |u₀ η| * |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t|
          ≤ ρ₀ η * V * V :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hu₀_le η hη0) hρ_pos.le) hvel
              (abs_nonneg _) (by positivity)
        _ = V ^ 2 * ρ₀ η := by ring
    rw [MeasureTheory.integral_const_mul] at hnorm
    linarith
  have hbdry_branch : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(1 / 2 : ℝ) * ∫ ξ in a..b,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| ≤
        (V ^ 2 / 2) * ∫ ξ in a..b, ρ_b ξ * u_b ξ := fun a b ha hab ↦ by
    have hb : 0 ≤ b := ha.trans hab
    have hint_b := intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ha hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    have hnorm : ‖∫ ξ in Set.Ioc a b,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t‖ ≤
        ∫ ξ in Set.Ioc a b, V ^ 2 * (ρ_b ξ * u_b ξ) := by
      refine MeasureTheory.norm_integral_le_of_norm_le ((hint_b.1).const_mul (V ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      have hξ0 : 0 ≤ ξ := ha.trans hξ.1.le
      have hρ_pos := hρb_pos ξ hξ0
      have hu_pos := hub_pos ξ hξ0
      have hvel := abs_velocity_bdryCharCurve_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht ξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ_pos,
        abs_of_nonneg (sq_nonneg (u_b ξ))]
      calc
        ρ_b ξ * u_b ξ ^ 2 * |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t|
          = (ρ_b ξ * u_b ξ) * u_b ξ *
              |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| := by ring
        _ ≤ (ρ_b ξ * u_b ξ) * V * V :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hub_le ξ hξ0) (mul_pos hρ_pos hu_pos).le)
              hvel (abs_nonneg _) (by positivity)
        _ = V ^ 2 * (ρ_b ξ * u_b ξ) := by ring
    rw [MeasureTheory.integral_const_mul] at hnorm
    linarith
  rcases le_or_gt x₂ 0 with hx₂0 | hx₂_pos
  · rw [energyPotential_of_nonpos (hx.trans hx₂0), energyPotential_of_nonpos hx₂0,
      massPotential_of_nonpos (hx.trans hx₂0), massPotential_of_nonpos hx₂0,
      sub_self, sub_self, abs_zero, mul_zero]
  · by_cases h1 : 0 < x₁ ∧ initPotential ρ₀ u₀ x₁ t ≤ bdryPotential ρ_b u_b x₁ t
    · have h2 : initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t :=
        ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx).trans h1.2
          ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd t h1.1.le hx₂_pos.le hx)
      rw [energyPotential_of_pos_of_le h1.1 h1.2, energyPotential_of_pos_of_le hx₂_pos h2,
        massPotential_of_pos_of_le h1.1 h1.2, massPotential_of_pos_of_le hx₂_pos h2]
      have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
      have hy12 := monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx
      have hy2 : 0 ≤ yMin ρ₀ u₀ x₂ t := hy1.trans hy12
      rw [← mul_sub,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy2)
          (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy1),
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy2)
          (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy1)]
      exact hinit_branch _ _ hy1 hy12
    · by_cases h2 : 0 < x₂ ∧ initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t
      · rw [energyPotential_of_pos_of_le h2.1 h2.2, massPotential_of_pos_of_le h2.1 h2.2,
          energyPotential_def, ite_eq_right h1, massPotential_def, ite_eq_right h1]
        have hy2 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
        have hτ1 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (le_max_left 0 x₁) t
        have hb_init := hinit_branch 0 (yMin ρ₀ u₀ x₂ t) le_rfl hy2
        have hb_bdry := hbdry_branch 0 (tauMin ρ_b u_b (max 0 x₁) t) le_rfl hτ1
        have heq_sub :
            (1 / 2 : ℝ) * (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t,
              ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) -
            -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t,
              ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
            ((1 / 2 : ℝ) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t,
              ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) +
            ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t,
              ρ_b ξ * u_b ξ ^ 2 *
                velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) := by ring
        rw [heq_sub, sub_neg_eq_add]
        calc
          |_ + _| ≤ _ + _ := abs_add_le _ _
          _ ≤ (V ^ 2 / 2) * (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η) +
                (V ^ 2 / 2) * (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b ξ * u_b ξ) :=
              add_le_add hb_init hb_bdry
          _ = (V ^ 2 / 2) * ((∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η) +
                ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b ξ * u_b ξ) := by ring
      · rw [energyPotential_def ρ₀ u₀ ρ_b u_b x₁ t, ite_eq_right h1,
          energyPotential_def ρ₀ u₀ ρ_b u_b x₂ t, ite_eq_right h2,
          massPotential_def ρ₀ u₀ ρ_b u_b x₁ t, ite_eq_right h1,
          massPotential_def ρ₀ u₀ ρ_b u_b x₂ t, ite_eq_right h2]
        have hτ2 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (le_max_left 0 x₂) t
        have hτ_le := antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
          (le_max_left 0 x₁) (le_max_left 0 x₂) (max_le_max_left 0 hx)
        have hτ1 : 0 ≤ tauMin ρ_b u_b (max 0 x₁) t := hτ2.trans hτ_le
        have heq_sub :
            -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₂) t,
              ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
            -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t,
              ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
            (1 / 2 : ℝ) *
              ((∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t,
                ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
               (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₂) t,
                ρ_b ξ * u_b ξ ^ 2 *
                  velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) := by ring
        rw [heq_sub, neg_sub_neg,
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ1)
            (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ2),
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ1)
            (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ2)]
        exact hbdry_branch _ _ hτ2 hτ_le

/-- Spatial right limit of `energyPotential` when `x ≥ 0`, `t > 0`, and `F(x, t) ≤ G(x, t)`. -/
theorem tendsto_energyPotential_nhdsGT_of_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 ((1 / 2) * ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)) := by
  have hc := continuousOn_primitive_Ici fun _ hy ↦
    intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy
  have hy_lim := tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t,
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) (𝓝[>] x)
      (𝓝 ((1 / 2 : ℝ) * ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)) :=
    ((hc (yMax ρ₀ u₀ x t) (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
      ).const_mul (1 / 2)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pos : 0 < z := hx.trans_lt hz
  have hz_le : initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t :=
    ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.le).trans hle
      ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx hz_pos.le hz.le)
  exact (energyPotential_of_pos_of_le hz_pos hz_le).symm

/-- Spatial right limit of `energyPotential` when `x ≥ 0`, `t > 0`, and `G(x, t) < F(x, t)`. -/
theorem tendsto_energyPotential_nhdsGT_of_bdry_lt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (energyPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [energyPotential_of_bdry_lt hx hlt]
  have hc := continuousOn_primitive_Ici fun _ hτ ↦
    intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ
  have hτ_lim := tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  have hcomp : Tendsto (fun z ↦ -(1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b z t,
      ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) (𝓝[>] x)
      (𝓝 (-(1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) := by
    have hmem : ∀ᶠ z in 𝓝[>] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx.trans hz.le) t
    exact ((hc (tauMin ρ_b u_b x t) (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hmem)).const_mul (-(1 / 2))
  have hcont_FG : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) x :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, ht.le⟩) x hx)
  have hev_pos : ∀ᶠ z in 𝓝[≥] x, 0 < initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t :=
    (hcont_FG.mono (Set.Ici_subset_Ici.mpr hx)).eventually (lt_mem_nhds (sub_pos.mpr hlt))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x Set.Ioi_subset_Ici_self hev_pos] with z hz
    hdiff
  exact (energyPotential_of_bdry_lt (hx.trans hz.le) (sub_pos.mp hdiff)).symm

/-- Universal spatial right-limit convergence of `energyPotential` for every `x : ℝ` and
`t > 0`. -/
theorem tendsto_energyPotential_nhdsGT {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
  rcases lt_or_ge x 0 with hx_neg | hx_nn
  · have hlim : Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
        (𝓝 (energyPotential ρ₀ u₀ ρ_b u_b 0 t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx_neg] with z hz
      rw [energyPotential_of_nonpos hz.2.le, energyPotential_zero]
    rwa [rightLim_eq_of_tendsto hlim]
  · rcases le_or_gt (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hle | hgt
    · have hlim := tendsto_energyPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_nn ht hle
      rwa [rightLim_eq_of_tendsto hlim]
    · have hlim := tendsto_energyPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_nn ht hgt
      rwa [rightLim_eq_of_tendsto hlim]

/-- Spatial left limit of `energyPotential` when `x > 0`, `t > 0`, and `F(x, t) < G(x, t)`. -/
theorem tendsto_energyPotential_nhdsLT_of_init_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (energyPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [energyPotential_of_pos_of_le hx hlt.le]
  have hc := continuousOn_primitive_Ici fun _ hy ↦
    intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy
  have hy_lim := tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t,
      ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) (𝓝[<] x)
      (𝓝 ((1 / 2 : ℝ) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)) :=
    ((hc (yMin ρ₀ u₀ x t) (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
      ).const_mul (1 / 2)
  have hcont_GF : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  have hev : ∀ᶠ z in 𝓝[<] x, 0 < z ∧ initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t := by
    have hcontAt : ContinuousAt (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
      hcont_GF.continuousAt (Ici_mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsLT hx, nhdsWithin_le_nhds (hcontAt.eventually
      (lt_mem_nhds (sub_pos.mpr hlt)))] with z hz hdiff
    exact ⟨hz.1, sub_pos.mp hdiff⟩
  refine hcomp.congr' ?_
  filter_upwards [hev] with z hz using (energyPotential_of_pos_of_le hz.1 hz.2.le).symm

/-- Spatial left limit of `energyPotential` when `x > 0`, `t > 0`, and `G(x, t) ≤ F(x, t)`. -/
theorem tendsto_energyPotential_nhdsLT_of_bdry_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (-(1 / 2) * ∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) := by
  have hbranch_gt : (∀ᶠ z in 𝓝[<] x, 0 < z ∧ bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t) →
      Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
        (𝓝 (-(1 / 2) * ∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) :=
    fun hev ↦ by
      have hc := continuousOn_primitive_Ici fun _ hτ ↦
        intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ
      have hτ_lim := tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx
        ht.le
      have hτ_nn : ∀ᶠ z in 𝓝[<] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
        filter_upwards [Ioo_mem_nhdsLT hx] with z hz
        exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz.1.le t
      have hcomp : Tendsto (fun z ↦ -(1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b z t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
          (𝓝[<] x) (𝓝 (-(1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
            ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) :=
        ((hc (tauMax ρ_b u_b x t) (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hx.le t)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hτ_nn)).const_mul
          (-(1 / 2))
      refine hcomp.congr' ?_
      filter_upwards [hev] with z hz using (energyPotential_of_bdry_lt hz.1.le hz.2).symm
  rcases hle.eq_or_lt with heq | hlt
  · rcases nhdsLT_dichotomy_of_initPotential_eq_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t heq.symm with
      ⟨hτ0, hev0⟩ | hev_gt
    · rw [hτ0, intervalIntegral.integral_same, mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev0] with z hz
      rw [energyPotential_of_pos_of_le hz.1 hz.2.1, hz.2.2, intervalIntegral.integral_same,
        mul_zero]
    · exact hbranch_gt hev_gt
  · refine hbranch_gt ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz
    refine ⟨hz.1, ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd t hz.1.le hx.le hz.2.le).trans_lt hlt).trans_le
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.2.le)⟩

/-- Universal spatial left-limit convergence of `energyPotential` for every `x > 0` and
`t > 0`. -/
theorem tendsto_energyPotential_nhdsLT {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
  rcases lt_or_ge (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hlt | hge
  · have hlim := tendsto_energyPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt
    rwa [leftLim_eq_of_tendsto hlim]
  · have hlim := tendsto_energyPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hge
    rwa [leftLim_eq_of_tendsto hlim]

private noncomputable def energyPosFun (t x : ℝ) : ℝ :=
  ((velocitySupBound u₀ u_b ^ 2 / 2) * massPotential ρ₀ u₀ ρ_b u_b x t +
    energyPotential ρ₀ u₀ ρ_b u_b x t) / 2

private noncomputable def energyNegFun (t x : ℝ) : ℝ :=
  ((velocitySupBound u₀ u_b ^ 2 / 2) * massPotential ρ₀ u₀ ρ_b u_b x t -
    energyPotential ρ₀ u₀ ρ_b u_b x t) / 2

private lemma monotone_energyPosFun {t : ℝ} (ht : 0 < t) :
    Monotone (energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) := by
  intro x₁ x₂ hx
  have hb := abs_energyPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx
  dsimp only [energyPosFun]
  linarith [(abs_le.mp hb).1]

private lemma monotone_energyNegFun {t : ℝ} (ht : 0 < t) :
    Monotone (energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) := by
  intro x₁ x₂ hx
  have hb := abs_energyPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx
  dsimp only [energyNegFun]
  linarith [(abs_le.mp hb).2]

/-- Positive monotone Stieltjes variation component `((V² / 2) * m + E)⁺ / 2` of
`energyPotential` at fixed time `t > 0`. -/
noncomputable def energyPosStieltjes (t : ℝ) (ht : 0 < t) : StieltjesFunction ℝ :=
  (monotone_energyPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
    hub_pos hρb_bdd hub_bdd ht).stieltjesFunction

/-- Negative monotone Stieltjes variation component `((V² / 2) * m - E)⁺ / 2` of
`energyPotential` at fixed time `t > 0`. -/
noncomputable def energyNegStieltjes (t : ℝ) (ht : 0 < t) : StieltjesFunction ℝ :=
  (monotone_energyNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
    hub_pos hρb_bdd hub_bdd ht).stieltjesFunction

/-- Pointwise evaluation of `energyPosStieltjes` for `t > 0` in terms of right limits of
`massPotential` and `energyPotential`. -/
theorem energyPosStieltjes_apply {t : ℝ} (ht : 0 < t) (x : ℝ) :
    energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x =
      ((velocitySupBound u₀ u_b ^ 2 / 2) *
          Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x +
        Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_rightLim x
  have hE := tendsto_energyPotential_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  exact rightLim_eq_of_tendsto (((hm.const_mul _).add hE).div_const 2)

/-- Pointwise evaluation of `energyNegStieltjes` for `t > 0` in terms of right limits of
`massPotential` and `energyPotential`. -/
theorem energyNegStieltjes_apply {t : ℝ} (ht : 0 < t) (x : ℝ) :
    energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x =
      ((velocitySupBound u₀ u_b ^ 2 / 2) *
          Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_rightLim x
  have hE := tendsto_energyPotential_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  exact rightLim_eq_of_tendsto (((hm.const_mul _).sub hE).div_const 2)

/-- Left spatial limit of `energyPosStieltjes` at `x > 0`, `t > 0`. -/
theorem leftLim_energyPosStieltjes_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Function.leftLim (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x =
      ((velocitySupBound u₀ u_b ^ 2 / 2) *
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x +
        Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hmono_p := monotone_energyPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  rw [show Function.leftLim (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x =
      Function.leftLim (energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) x from
    leftLim_rightLim (hmono_p.tendsto_leftLim x)]
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_leftLim x
  have hE := tendsto_energyPotential_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  exact leftLim_eq_of_tendsto (((hm.const_mul _).add hE).div_const 2)

/-- Left spatial limit of `energyNegStieltjes` at `x > 0`, `t > 0`. -/
theorem leftLim_energyNegStieltjes_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Function.leftLim (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x =
      ((velocitySupBound u₀ u_b ^ 2 / 2) *
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hmono_n := monotone_energyNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  rw [show Function.leftLim (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x =
      Function.leftLim (energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) x from
    leftLim_rightLim (hmono_n.tendsto_leftLim x)]
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_leftLim x
  have hE := tendsto_energyPotential_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  exact leftLim_eq_of_tendsto (((hm.const_mul _).sub hE).div_const 2)

/-- At fixed `t > 0`, `x ↦ rightLim (energyPotential · t) x` agrees with `energyPotential · t`
outside a countable set, hence almost everywhere with respect to Lebesgue measure. -/
theorem ae_eq_rightLim_energyPotential {t : ℝ} (ht : 0 < t) :
    (fun x ↦ Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x) =ᵐ[volume]
      fun x ↦ energyPotential ρ₀ u₀ ρ_b u_b x t := by
  have hmono_p := monotone_energyPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hmono_n := monotone_energyNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hp : (fun x ↦ hmono_p.stieltjesFunction x) =ᵐ[volume]
      energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t := by
    have hsub : {z | hmono_p.stieltjesFunction z ≠
        energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t z} ⊆
        {z | ¬ ContinuousAt
          (energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) z} :=
      fun z hneq hcont ↦ hneq (hmono_p.continuousWithinAt_Ioi_iff_rightLim_eq.mp
        hcont.continuousWithinAt)
    exact MeasureTheory.ae_iff.mpr ((hmono_p.countable_not_continuousAt.mono hsub).measure_zero _)
  have hn : (fun x ↦ hmono_n.stieltjesFunction x) =ᵐ[volume]
      energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t := by
    have hsub : {z | hmono_n.stieltjesFunction z ≠
        energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t z} ⊆
        {z | ¬ ContinuousAt
          (energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) z} :=
      fun z hneq hcont ↦ hneq (hmono_n.continuousWithinAt_Ioi_iff_rightLim_eq.mp
        hcont.continuousWithinAt)
    exact MeasureTheory.ae_iff.mpr ((hmono_n.countable_not_continuousAt.mono hsub).measure_zero _)
  filter_upwards [hp, hn] with x hxp hxn
  have hap_p := energyPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  have hap_n := energyNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  have hxp' : energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x =
      energyPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t x := hxp
  have hxn' : energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x =
      energyNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t x := hxn
  dsimp only [energyPosFun, energyNegFun] at hxp' hxn'
  linarith

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

/-- Rankine--Hugoniot energy jump identity at any interior point `x > 0` (`t > 0`):
`E(x⁺, t) - E(x⁻, t) = (1 / 2) * u(x, t) ^ 2 * (m(x⁺, t) - m(x⁻, t))`. -/
theorem rightLim_energyPotential_sub_leftLim {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.leftLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x =
      (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2 *
        (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x) := by
  have hrh := rightLim_momentumPotential_sub_leftLim hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hlt | heq | hgt
  · rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht hlt.le),
      leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt),
      energyPotential_of_pos_of_le hx hlt.le, ← mul_sub]
    rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hlt.le),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hlt),
      momentumPotential_of_pos_of_le hx hlt.le] at hrh
    have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hy2 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hy_le := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    rw [intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy2)
        (intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hy1)]
    rw [intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy2 |>.congr
          fun η _ ↦ mul_comm _ _)
        (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy1 |>.congr
          fun η _ ↦ mul_comm _ _)] at hrh
    have hcongr :
        (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) =
        (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b x t) :=
      intervalIntegral_congr_Ioo hy_le fun η hη ↦ by
        rw [initCharCurve_eq_of_init_le_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt.le hη]
    rw [hcongr, intervalIntegral.integral_mul_const, hrh]
    ring
  · rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht heq.le),
      leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq.symm.le)]
    rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le heq.le),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le heq.symm.le),
      sub_neg_eq_add] at hrh
    have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hcongr_y :
        (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) =
        (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b x t) :=
      intervalIntegral_congr_Ioo hy0 fun η hη ↦ by
        rw [initCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq hη]
    have hcongr_τ :
        (∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
        (∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b x t) :=
      intervalIntegral_congr_Ioo hτ0 fun ξ hξ ↦ by
        rw [bdryCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq hξ]
    rw [hcongr_y, hcongr_τ, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    calc
      (1 / 2 : ℝ) * ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η) *
          velocity ρ₀ u₀ ρ_b u_b x t) -
        -(1 / 2 : ℝ) * ((∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2) *
          velocity ρ₀ u₀ ρ_b u_b x t)
        = (1 / 2) * velocity ρ₀ u₀ ρ_b u_b x t *
            ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η) +
              ∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2) := by ring
      _ = (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2 * _ := by rw [hrh]; ring
  · rw [rightLim_eq_of_tendsto (tendsto_energyPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht hgt),
      leftLim_eq_of_tendsto (tendsto_energyPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hgt.le),
      energyPotential_of_bdry_lt hx.le hgt]
    rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le
        hgt),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hgt.le),
      momentumPotential_of_bdry_lt hx.le hgt, neg_sub_neg] at hrh
    have hτ1 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hτ2 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hτ_le := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have heq_neg :
        -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
        -(1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
        (1 / 2 : ℝ) *
          ((∫ ξ in (0 : ℝ)..tauMax ρ_b u_b x t,
            ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) -
           (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
            ρ_b ξ * u_b ξ ^ 2 *
              velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)) := by ring
    rw [heq_neg,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ2)
        (intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ1)]
    rw [intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ2)
        (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ1)] at hrh
    have hcongr :
        (∫ ξ in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) =
        (∫ ξ in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b x t) :=
      intervalIntegral_congr_Ioo hτ_le fun ξ hξ ↦ by
        rw [bdryCharCurve_eq_of_bdry_le_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hgt.le hξ]
    rw [hcongr, intervalIntegral.integral_mul_const, hrh]
    ring

/-- Sum identity for the positive and negative energy Stieltjes functions:
`energyPosStieltjes t ht + energyNegStieltjes t ht =
  (velocitySupBound u₀ u_b ^ 2 / 2).toNNReal • massStieltjes t`. -/
theorem energyPosStieltjes_add_energyNegStieltjes {t : ℝ} (ht : 0 < t) :
    energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht +
      energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht =
      Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) •
        massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  have hC0 : 0 ≤ velocitySupBound u₀ u_b ^ 2 / 2 := by positivity
  ext x
  change (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x +
      (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht) x =
      (Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) : ℝ) *
        (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x
  rw [Real.coe_toNNReal _ hC0, massStieltjes_apply,
    energyPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x,
    energyNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x]
  ring

/-- Difference identity for the positive and negative energy Stieltjes functions:
`energyPosStieltjes t ht x - energyNegStieltjes t ht x = rightLim (energyPotential · t) x`. -/
theorem energyPosStieltjes_sub_energyNegStieltjes {t : ℝ} (ht : 0 < t) (x : ℝ) :
    energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x -
      energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht x =
      Function.rightLim (fun z ↦ energyPotential ρ₀ u₀ ρ_b u_b z t) x := by
  rw [energyPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x,
    energyNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x]
  ring

/-- Positive Borel measure part of the Stieltjes energy variation restricted to `(0, ∞)`. -/
noncomputable def energyPosMeasure (t : ℝ) (ht : 0 < t) : Measure ℝ :=
  (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).measure.restrict (Set.Ioi 0)

/-- Negative Borel measure part of the Stieltjes energy variation restricted to `(0, ∞)`. -/
noncomputable def energyNegMeasure (t : ℝ) (ht : 0 < t) : Measure ℝ :=
  (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).measure.restrict (Set.Ioi 0)

/-- Unfolding equation for `energyPosMeasure`. -/
theorem energyPosMeasure_def (t : ℝ) (ht : 0 < t) :
    energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht =
      (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).measure.restrict
        (Set.Ioi 0) := by rfl

/-- Unfolding equation for `energyNegMeasure`. -/
theorem energyNegMeasure_def (t : ℝ) (ht : 0 < t) :
    energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht =
      (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht).measure.restrict
        (Set.Ioi 0) := by rfl

/-- Measure of `(a, b] ⊆ (0, ∞)` under `energyPosMeasure`. -/
theorem energyPosMeasure_Ioc {t : ℝ} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) :
    energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht (Set.Ioc a b) =
      ENNReal.ofReal
        (energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht b -
          energyPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun z hz ↦ ha.trans_lt hz.1
  rw [energyPosMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, StieltjesFunction.measure_Ioc]

/-- Measure of `(a, b] ⊆ (0, ∞)` under `energyNegMeasure`. -/
theorem energyNegMeasure_Ioc {t : ℝ} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) :
    energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht (Set.Ioc a b) =
      ENNReal.ofReal
        (energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht b -
          energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun z hz ↦ ha.trans_lt hz.1
  rw [energyNegMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, StieltjesFunction.measure_Ioc]

/-- Total variation domination on `(0, ∞)`:
`energyPosMeasure t ht + energyNegMeasure t ht =
  (velocitySupBound u₀ u_b ^ 2 / 2).toNNReal • interiorMassMeasure t`. -/
theorem energyPosMeasure_add_energyNegMeasure {t : ℝ} (ht : 0 < t) :
    energyPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht +
      energyNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht =
      Real.toNNReal (velocitySupBound u₀ u_b ^ 2 / 2) •
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  rw [energyPosMeasure_def, energyNegMeasure_def, ← Measure.restrict_add,
    ← StieltjesFunction.measure_add,
    energyPosStieltjes_add_energyNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    StieltjesFunction.measure_smul, Measure.restrict_smul, ← densityMeasure_def,
    ← interiorMassMeasure_def]

end EnergyVariationAndLimits

end Papers.arxiv_2104_10537

